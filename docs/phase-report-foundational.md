# The foundational phase: interaction, observation and the selection of logical structure

*27 November 2026. Part of #58 (C3). The self-contained report on the foundational phase that review 26 approved (issuecomment-7211902964 on #58). It follows the [multiplicative phase report](phase-report-multiplicative.md) and its [corrections note](phase-report-multiplicative-corrections.md), and assumes neither. The records on #58 remain the authoritative statements; Appendix B indexes them, and this report says where it departs from or adds to them.*

**Status.**
- Two results are in Lean: the linear-sector probe and M2.9. They were proved on the research branch `research/c3-linear-sector` at cc00813 (tree 0d0409a), and are now promoted to `main` (D.3):
  - the two-partition Euler lemmas, in the generic library (#445, merged as b57e927);
  - M2.9 and the probe's core, in the experimental library (#446, merged as 0525104).

  Labels in this report say where each result was proved; D.3 gives the names on `main`.
- Every other result is a hand proof, a computation or a reading. Each carries its own status, exactly as recorded (§0.2). No status is upgraded here.
- The computational evidence is on `research/c3-foundational-evidence`, with a manifest (Appendix C). The branch was first pushed at 90acfeb. At 3b58c28 one superseded row of the manifest was corrected; the scripts and outputs are unchanged.
- Library facts cited as [Lean main] are on `main` at 02af312 (Appendix D).
- Some arguments in Appendix A are written out here for the first time, from facts the records establish. They are labelled **[hand: this report; checked by the coordinator]**: the coordinator checked each of them before publication.

**Contents.**
0. Summary, labels and statuses
1. The foundational question
2. Regimes and mathematical assumptions
3. Observational equality and linear arrows
4. Polymorphic selection of logical cells
5. Exact covers and generalised calculi
6. Composition and closed interpretations
7. The interaction discipline H3
8. What is derived and what is presupposed
9. Limitations and open questions

Appendix A. Hand proofs and proof records. Appendix B. Source provenance. Appendix C. Computational evidence. Appendix D. Lean declarations. Appendix E. Correction history.

---

## 0. Summary, labels and statuses

### 0.1 Summary

**The question.** The phase asked which logical structures are determined by the conditions imposed on interaction and observation, rather than how to realise a logic specified in advance. Review 19 put it as: how much of logic belongs to the objects themselves, and how much to the conditions under which they interact?

**The method.** A *regime* fixes seven conditions: interaction, test generation, quantification over tests, pole, observation, equality and polymorphism. Two outcomes are then studied: composition and the structural rules. The phase varied two things, with comparable weight:
- **D1** varied the restrictions within one universe, the localised stellar model's reference regime R00;
- **D2** varied the construction of the universe: the polarity of interaction, the pole, the interaction substrate and polymorphism.

**The answers, in brief.** Each answer holds in the regime and domain stated in its section, not in general.

| Question | Answer | Where | Status |
|---|---|---|---|
| What can the model's own tests observe? | On the sign-tested sector of R00, `~E` is exactly observational equivalence under every test of the universe: the star partition and the class partition are observable, variable names and padding are not | §3.3 (M2.9) | [Lean research] |
| What does proof-net identity forget, in the linear sector? | The grouping of axiom links into generalised axioms. It exists only over linkings that need MIX, and each fibre is a Danos–Regnier orthogonal | §3.4 (the forgetful map) | [hand] |
| Is self-duality possible? | Among the four regimes investigated (R00, R10, R01, R11, with the controls R01° and R11°), only R11 and R11° have self-dual behaviours, and only at one site: the families of wires whose payloads are maximal pairwise unifiable. R00, R10 and R01 have none (R01 apart from a degenerate pair). No other regime was examined | §2.5 | [hand] |
| What selects binary dual cells? | In the instantiation regime PI⚓: uniform, negation-preserving instantiation of all atoms at once, under the strict anchored pole. A variable object passes every instantiation exactly when it is the net of a cut-free MLL proof (Theorem P) | §4.2 | [hand: verified by V] + classical |
| What does one instantiation select? | Exactly the designs whose stars carry one variable and have exactly one leaf that the instantiation makes a tensor (Proposition F) | §5.1 | [hand: checked] |
| What does a family of instantiations select? | The cells whose literal supports form exact covers. In matrix form, the admissible cell signatures are 𝒜_V = {s ∈ ℕ^{2k} : M_V s = 1}. With untyped atomic tests, MLL is the case where 𝒜_V consists exactly of the binary dual pairs; typed tests restrict `Des` further | §5.2 | [hand: checked] |
| Do other families give logics? | **Yes.** For every nonempty family V, the passing objects form a `∗`-polycategory of generalised nets whose cells are the exact covers of V | §5.4 | closure [hand: agent S's check of the coordinator's sketch]; the laws [hand: this report; checked by the coordinator] |
| Does the regime's own execution compose proofs? | Yes: it is MLL cut elimination | §6.1 | [hand: checked] + classical |
| Does the closure of the interpretation matter? | No: the closed interpretation I_cl passes exactly the same objects | §6.2 | [hand] |
| Can observation replace the linear interaction discipline H3? | Reported by agent S: in R11 the formula interpretation recovers H3, relative to a substrate that already forbids internal links; in R01 the pass sets are unchanged on polarised designs. For both, the proof record is incomplete: Lemmas D1 and D2 are recorded in outline, and for R01 neutrality at negative leaves is not treated (A.13). The R01 counterexamples (dead test stars, a design with internal links) are established. Whether a design with internal links can pass is Open, and so is I_cl | §7 | reported [hand: agent S], proof record incomplete; counterexamples [hand: checked; computed]; Open |

**What changed in the research.** The earlier phases showed that an independently specified logic, MLL, has a stellar representation. This phase identified which logical properties come from which conditions of interaction and observation (§8):
- **identity** of objects comes from observation (M2.9), relative to a sector and a test space;
- **the objects themselves** (binary dual cells, correctness) come from polymorphic interaction under the anchored pole (Theorem P, Proposition F), relative to formula negation, a substitution discipline, the pole and the payload language;
- **composition** comes from the regime's own execution, and agrees with cut elimination.

**Credit.** The mechanism of the pair-selection lemma is Girard's (TS I §4.1, pp. 11–12). The partition duality used for I_cl is the classical Danos–Regnier duality, reproved here because the source we cite presupposes it. The extremal problem behind the minimum number of instantiations is a variant of the Erdős–Kleitman partition-free problem, and is covered where it is covered by Kleitman's theorem (as stated by Frankl and Kupavskii) and by Frankl and Kupavskii's Theorem 2. No novelty is claimed for it.

### 0.2 Labels and statuses

**Evidence labels.**
- **[Lean main]:** a declaration on `main` at 02af312, elaborated with the standard axioms (`propext`, `Classical.choice`, `Quot.sound`) at most.
- **[Lean research]:** a declaration on `research/c3-linear-sector` at cc00813, elaborated there with the same axioms; never merged.
- **[hand: …]:** a written proof. The suffix says how it was checked, exactly as the records say:
  - **[hand: checked]:** the coordinator checked every step;
  - **[hand: argument checked]:** the coordinator checked it at the level of the argument, or of its stated parts;
  - **[hand: outline checked]:** the coordinator checked the outline only;
  - **[hand: verified by V]:** verified by verifier V, the independent adversarial verifier of Theorem P, in addition to any check by the coordinator;
  - **[hand: agent]:** the proving agent's argument, with no check by the coordinator recorded;
  - **[hand: this report; checked by the coordinator]:** written out for this report from recorded facts, and checked by the coordinator before publication. Where only the argument was checked, the label says so.
- **+ classical:** the proof also uses a classical theorem, named in place (Danos–Regnier, sequentialisation, cut elimination for MLL).
- **[computed]:** a finite check by script. It can refute a claim, not establish one.
- **[reading]:** a statement about a source, with its page. Appendix B says who read which source.
- **[hypothesis]**, **[analogy]:** what the words say.
- **[hand]** with no suffix, used only in summary tables, means that the parts of a result carry different checks; the section gives each part's label.

**Statuses.**
- **Established:** a proof at the stated level.
- **Refuted:** a counterexample, or an impossibility over a stated class (then "refuted relative to" the class).
- **Open:** no proof and no refutation.
- **Deferred:** a decision not to pursue it in this phase.

**Agents.** The records name the agents who did the work: A (reference rows, sub-sectors), B (survey), C (abstract regimes), D (self-duality, first D2 step), E (verifier of the candidate H-PI), L (the Lean probe), M (M2.9, the forgetful map), R (the four regimes), S (D2: saturation, Theorem P, its consequences, I_cl, H3) and V (verifier of Theorem P). "The coordinator" is the session that checked their results and kept the records. Agents' reports are model output; the records on #58 supersede them where they differ.

---

## 1. The foundational question

### 1.1 The question

The central question came from review 16: which logical structures are determined by the conditions imposed on interaction and observation, rather than how to realise a logic specified in advance? Review 19 restated it: how much of logic belongs to the objects themselves, and how much to the conditions under which they interact?

"Determined" means proved from the conditions, with each condition's role labelled. It does not mean that the result resembles some known logic.

### 1.2 Regimes: seven conditions and two outcomes

The amended plan (issuecomment-7194262616, reviews 17–18) fixed the dimensions. The conditions need not be independent: finding which constrain or imply others is part of the research.

| Kind | Dimension | What it fixes | First choices |
|---|---|---|---|
| condition | Interaction | how objects interact | the linear base: H3 (a ray has at most one partner) and H4 (rays link only at equal sites); later, star reuse |
| condition | Test generation | which experiments exist | the formula's tests (switchings, witness partitions), with a local test |
| condition | Quantification over tests | which experiments an object must pass | every generated test; later, every test of the universe |
| condition | Pole | what counts as success | tree, forest, unicyclic, total cycle rank one, cycle rank at most one; later, the anchored pole |
| condition | Observation | how a result is read | pass/fail; measured; order-sensitive |
| condition | Equality | which objects are identified | `~ps`, `~E`, observational |
| condition | Polymorphism | how atoms are interpreted | none; position-by-position instantiation (P_inst); exact bases (P_basis) |
| outcome | Composition | | well-definedness, closure, identities, associativity, operational agreement |
| outcome | Structural rules | classified on arrows and operations, not only on provability | exchange, MIX (by disconnection, by fusion), atomic weakening, copying, binarity |

Test generation and quantification over tests are separate conditions. The first says which tests exist; the second says which of them an object must pass. The distinction matters twice below: M2.9 quantifies over every test of the universe, not only the generated ones (§3.3), and the closed interpretation changes test generation without changing the pass set (§6.2).

**Three levels of result** (review 18). Each result is classified by the strongest level it reaches:
- **realisation:** a given logical structure is represented in a regime, by a construction;
- **characterisation:** a regime admits exactly that structure, with both directions proved over a stated domain;
- **emergence:** independently motivated conditions force that structure. The check used: the definitions of the conditions mention nothing of the target structure.

**Evidence rules** (plan §4). A counterexample to one candidate realisation leaves an existential hypothesis Open. An impossibility theorem refutes it only relative to the class of realisations it covers. Finite checks never activate a positive switch. Necessity and realisability of a grade profile are proved separately.

### 1.3 The switch rules and how they ended

The rules were fixed before the start (plan §5).

| Rule | Trigger | Final status |
|---|---|---|
| L1 | Within the regimes examined, every difference is one of provability only, in two settings | **Not triggered.** Arrows differ on sequents provable in both regimes, in the abstract partition setting and in the stellar model (§3.1) |
| L2 | A sub-sector is a behaviour cut out by tests, closed under cut, with a calculus that differs from G's on arrows | **Established** [hand: argument checked], for Lin, NoCopy and NoLone. Its consequence, the Lean probe, is done (§3.2) |
| P_inst | A stellar realisation of position-by-position instantiation that keeps one-class trees, with inhabited grades exactly {(0, 0)}, necessity and realisability both proved | **Established relative to H-PI⚓,** after an independent adversarial verification (§4). "Keeps one-class trees" is read on unfoldings, by review 21's ruling 1 |
| P_basis | A stellar realisation of an exact-basis observation that keeps one-class trees, with grades exactly {q = 0, δ even} | **Refuted relative to PB-H3** (§2.6): the historical scoped outcome, from agent D's reported proof, whose case (β) is not reconstructed (A.3). **Open** beyond it, and **Deferred** |

**The combination rule.** With exactly one of P_inst and P_basis Established, the plan says to follow its consequence and record the other's status. D2 therefore investigated instantiation as a mechanism that selects binary dual cells (§4–§7).

**P_basis beyond PB-H3.** Joins of leaves kill too much: a test star joining two leaves held by one member star makes a double link, which kills the lone-leaf star but also fused pairs and some MLL proofs [hand: agent; reading] (issuecomment-7201644126, §3). The current analysis of candidate mechanisms is that a working basis would need tests that depend on the member, a pole that tolerates cycles, or port splitting. This is the current analysis, not a proved exhaustive list.

### 1.4 The order of the work

1. **Milestone 1** (issuecomment-7197397598): reference rows for four domains of R00 (M3), abstract regimes over partitions (M1), stellar sub-sectors (M2), the first D2 step (M4) and a survey (M5).
2. **D1:** the Lean probe of the linear sector (L2's consequence), M2.9 by hand and in Lean, and the forgetful map.
3. **D2:** the four regimes R00–R11 (C-a4), saturation, reuse, the candidate H-PI⚓, Theorem P and its verification, the mechanism map and ablations, composition, Proposition F, exact covers, the closed interpretation and H3.

Reviews 19–26 decided each step. Appendix B lists the records.

---

## 2. Regimes and mathematical assumptions

This section defines everything the proofs use. §2.1–§2.3 describe the localised stellar model and its reference regime R00, at the level the proofs need; the full construction of R00 is in `Experiments/LocalisedStellar` on `main` and in the multiplicative phase report. §2.4–§2.8 define the other regimes and record what was found about them.

### 2.1 The localised stellar model

**Terms.** Payloads are first-order terms over a fixed signature. The *plain* terms are built from variables, the constants `l` and `r`, and a binary constructor written `s·t` (`dot` in Lean). Two families of ground plain terms are used:
- the **index numerals**: `r`, `l·r`, `l·(l·r)`, … (`indexTerm` [Lean main]). The atom `Xᵢ` is typed by payloads `i·Y`, meaning `dot(indexTerm i, Y)`;
- the **side markers** of §2.8: `m_l = r·l` and `m_r = r·r`. They are ground, plain and distinct, and unify with no index term.

**Rays and stars.** A *site ray* is `±ℓ(t)`: a sign, a *stable site* `ℓ` (here always a leaf address of a sequent) and a plain payload `t`. A *plain ray* is a plain term with no site; it serves as *padding*. A *star* is a finite list of rays. The variables of a star are local to it: different stars, and different copies of one star, are renamed apart. A *constellation* is a finite family of stars (bounded support). It is *located* at a set of sites `L` when every site ray sits at a site of `L`.

**Links (H4).** Two site rays are *dual*, and can be linked, when they have opposite signs, the same site, and payloads that unify with their variables kept apart (`dual_siteRay_iff` [Lean main]). Plain rays never link. A ray *has a partner* in a constellation when some ray of the constellation is dual to it.

**The dependency graph.** Its vertices are the stars and its edges the pairs of dual rays, one edge per pair. Parallel edges and loops are allowed.

**Diagrams.** A *diagram* is a finite connected multigraph with a homomorphism to the dependency graph: each vertex is labelled by a star (a copy of it), and each edge joins a ray port of one vertex to a dual ray port of another. A diagram is *ray-injective* when each ray port carries at most one edge. Cycles, parallel edges and repeated stars are allowed. All diagrams below are ray-injective.

**Correctness.** A diagram is *correct* when the equations of its edges (the two payloads of each edge equal, with each vertex's variables renamed apart) have a solution.

**Static saturation.** A diagram is *saturated* when no free port is linkable: every ray port of a vertex that carries no edge has no partner in the constellation (`rayInjectiveSaturated_iff_not_linkable` [Lean main]; it needs no H3). Saturation is maximality among all ray-injective extensions, correct or not; correctness is tested afterwards. §2.7 shows that this is the sources' own definition.

**Classes and residuals.** A *class* is an isomorphism class of correct, ray-injective, saturated diagrams. Its *residual* is the star of its free rays under a most general solution. Execution keeps the residuals of the classes.

**The universe 𝒰ᵒ_L (H3).** A constellation lies in the universe at `L` when it has bounded support, is located at `L`, satisfies **AtMostOnePartner** (every ray has at most one partner: H3), and has **finitely many classes**.

**Two facts used everywhere.**
- **Lemma A (components under H3).** Under H3, a diagram maps locally injectively into the dependency graph. So over an acyclic component `K` every diagram is a subtree of `K` embedded once, and the only saturated one is `K` itself. Hence `K` gives exactly one class if its equations are solvable, and none otherwise. [hand: verified by V] (agent R's lemma on components, with Lean main facts; proof in A.0.)
- **Cycles give infinitely many classes.** If a correct, ray-injective, saturated diagram has an edge on a cycle (a loop and a parallel edge count), its cyclic covers are infinitely many classes (`RawConstellation.not_finiteClasses_of_onCycle` [Lean main]; it needs no H3).

### 2.2 Sequents, switchings and grades

**Formulas and sequents.** MLL without units: atoms `Xᵢ`, their negations `Xᵢ^⊥`, `⊗` and `⅋`. Negation is De Morgan duality: `(C⊗D)^⊥ = C^⊥ ⅋ D^⊥`, `(C⅋D)^⊥ = C^⊥ ⊗ D^⊥` and `Xᵢ^⊥⊥ = Xᵢ`. A sequent `⊢ Γ` is a list of formulas. Its *leaves* are the occurrences of literals; `n` is their number and `k⊗` the number of `⊗` nodes. A leaf carrying `Xᵢ` is *positive*, one carrying `Xᵢ^⊥` *negative*.

**Partitions and the incidence graph.** For two partitions `P` and `Q` of a finite set, the incidence multigraph `G(P, Q)` has one vertex per block of each and one edge per element, joining its two blocks. Write `c` for its number of components and `β₁ = n − |P| − |Q| + c` for its cycle rank. **Danos–Regnier orthogonality:** `P ⊥ Q` when `G(P, Q)` is a tree. For a set `S` of partitions, `S^⊥ = {P : P ⊥ Q for every Q ∈ S}`. As for any orthogonality, `S ⊆ S^⊥⊥` and `S^⊥⊥⊥ = S^⊥`.

**Switching partitions** `Sw(C)` of a formula, each with a *root block*, by recursion:
- a literal at leaf `ℓ` gives `{{ℓ}}`, with root `{ℓ}`;
- `C ⊗ D`: take `Q_C ∈ Sw(C)` and `Q_D ∈ Sw(D)` and fuse their root blocks, which is the new root;
- `C ⅋ D`: take `Q_C ∪ Q_D`, with the root of either side (the switch).

Those of a sequent are the unions over its formulas. A switching partition has `n − k⊗` blocks. Its blocks are the components of a switching graph of the formula forest without axioms.

**Witness partitions** `W(C)`: the same, except that `⊗` fuses *any* block of each side and `⅋` takes the union. `Sw ⊆ W` (`SitePartition.switchPart_wit` [Lean main]). The R00 tree condition uses the *dual witness family*: unions of one witness partition of the dual of each formula (`DualWitFamily`).

**Proof nets.** A *linking* is a partition of the leaves into dual pairs `{Xᵢ, Xᵢ^⊥}`. A *generalised net* has cells of any arity ≥ 1. A cell partition `P` is *switching correct* when `G(P, Q)` is a tree for every switching partition `Q`: by contracting the switched formula trees, this is the Danos–Regnier condition that every switching graph is acyclic and connected. For a linking it is Danos–Regnier correctness, and then (sequentialisation) `P` is the linking of a cut-free MLL proof. MLL+MIX correctness asks only for acyclicity (Fleury–Retoré).

**Grades.** The *degree* (defect) of a sequent is `δ = n − 2(k⊗ + 1)`. Its *charge* at atom `i` is `qᵢ = #Xᵢ − #Xᵢ^⊥`, and `q` is the vector of charges. A grade `(δ, q)` is *inhabited* in a sector when some sequent of that grade has an object of the sector. Every MLL-provable sequent has grade `(0, 0)`.

### 2.3 The reference regime R00

R00 is the regime of the multiplicative phase: intrinsic polarity, the one-class pole, H3 and static saturation.

**Orthogonality.** `X ⊥ Y` at `L` when `X ⊎ Y` lies in 𝒰ᵒ_L and has exactly one class (`Orthogonal` [Lean main]). For a set `A`, `A^⊥` is the set of constellations orthogonal to all of `A` (`neg`).

**Acceptance by failure.** The *blank star* `[X]` is one plain ray. It never links, so it is a class of its own. A test containing the blank accepts `Φ` exactly when the rest of the union has no class (`blank_union_singleClass_iff` [Lean main]): it accepts by the failure of `Φ`'s interaction.

**The interpretation.** An atom `Xᵢ` at a leaf `ℓ` is interpreted by the basis `Ωᵢ(ℓ) = {[+ℓ(X)], [+ℓ(i·Y)]}^⊥⊥`; other occurrences are relocations of it. Formulas and sequents are interpreted through orthogonality. The *members* of a placement `Θ` (a sequent with apart addresses) are the constellations of its interpretation (`placed`); the tests of a formula are the members of its dual. Every member of a nonempty apart placement satisfies `m + d = k⊗ + 1`, with `m` its number of stars and `d` its number of leaves holding no ray of the members' sign (`member_count` [Lean main]).

**Colour tests and the sign test.** For a colouring `c` of the leaves by the ground constants `l` and `r`, the colour test is `placedTest Θ c = blank ⊎ [∓ℓ(c ℓ)]_ℓ`, one one-ray star of the tests' sign per leaf. An admissible arrow passes it exactly when every payload unifies with its colour and every star has a *conflict*: one variable at two leaves of different colours (`orthogonal_placedTest_iff` [Lean main]). The **sign test** is the colour test that colours each leaf by its sign. A **sign-tested** member is a member that passes it (`SignTested`). For a member passing any colour test, `δ = Σ (held leaves − 2)` over its stars (`defect_eq_starSum` [Lean main]), and each star holds two leaves in conflict.

**Colour trees.** For a dual witness partition `W` and a colouring `c`, `colourTree Θ W N c` has one star per block of `W`, with a ray of the tests' sign and payload `c ℓ` at each leaf. For a sign-tested `Φ`, `blank ⊎ colourTree` accepts `Φ` exactly when some class of `Φ` is split by `c` (`orthogonal_colourTreeTest_iff_split` [Lean research]).

**G-nets and classes.** A *G-net* is a constellation with one star per cell, one site ray of the members' sign at every leaf, variable payloads, every star holding a leaf, *variable classes* (each variable of a star on one atom, with at most one positive leaf), a polar pair in every star, and the tree condition with every dual witness partition (`GNet` [Lean main]). Every sign-tested member is `~E`-equivalent to a G-net (`GNet.ofSignTested` [Lean main]). A G-net has two partitions of its leaves:
- its **star partition**: two leaves held by one star;
- its **class partition**: two leaves carrying one variable in one star (`pairPart` [Lean research]). A *class* is a block of it.

**Equalities.** `~ps` is presentation equivalence (renaming variables, reordering) once the sites of plain rays are forgotten. `~E` (`ErasedEquivalent`) is agreement once plain rays are erased; it is coarser. On G-nets, `~E` is presentation equivalence (`GNet.presentationEquivalent_iff_erasedEquivalent` [Lean main]).

**The sub-sectors of M2,** defined on erased forms so that each is closed under `~E`:
- **Lin:** every class has exactly one positive and one negative leaf;
- **NoCopy:** every class has at most one negative leaf;
- **NoLone:** every class has at least two leaves.

**Binarity and local dual typing.** These are two properties, kept apart here.
- **Binarity:** every cell has exactly two leaves. Every member that passes some colour test satisfies it at degree 0: by `defect_eq_starSum`, `δ = Σ (held − 2)` with every term ≥ 0, so `δ = 0` forces every star to hold two leaves. Every term is nonnegative because passing the colour test puts every star in conflict, and a conflict needs two rays at leaves of different colours (`colourNoClass_of_placedTest`, `ConflictAt` [Lean main]) [hand: this report, checked by the coordinator; review 26's point, immediate from these Lean main facts].
- **Local dual typing:** the two leaves of a binary cell form a dual pair `{Xᵢ, Xᵢ^⊥}`. The sign test gives it, since its conflict joins a positive and a negative leaf.

So at degree 0, sign-tested members have binary dual cells, and colour-tested members have binary cells. Outside the colour-tested members, binarity fails even at degree 0 (`coveringArrow_isAdmissibleArrow` [Lean main]).

### 2.4 Polarity and the pole: the regimes R00, R10, R01 and R11

Review 19 asked for the two changes of C-a4 to be isolated. Agent R defined four regimes, with approved choices 1–6 (Appendix A.3).

| Regime | Polarity | Pole |
|---|---|---|
| R00 (reference) | intrinsic | one class |
| R10 | assigned by role | one class |
| R01 | intrinsic | anchored |
| R11 | assigned by role | anchored |

**Role-assigned polarity.** The signs stored in site rays are ignored. When `X` (role 1) meets `Y` (role 2), the links are exactly the pairs of a ray of `X` and a ray of `Y` at one site with unifiable payloads: the links of `X⁺ ⊎ Y⁻`, where `X⁺` resets every sign to `+` and `Y⁻` every sign to `−`. So no object has internal links.

**The anchored regimes.** They follow Girard's *ヲ, clef de voûte logique* (revision dated 24 novembre 2026).
- **The anchor** `⚓` is a plain, ground ray with a reserved head symbol. It never links and lies outside every location (choice 1).
- **Designs** carry no anchor. **Guardians** carry exactly one occurrence of `⚓`; the star that holds it is the **petiole**.
- **Def 3** (p. 10): the petiole is *regular* when it holds a site ray. A guardian with a singular petiole is exactly `{[⚓]}`. R01 and R11 adopt this rule; the controls **R01°** and **R11°** drop it.
- **Pruning** (Def 7): `G⁻` deletes `⚓` from a regular petiole.
- **Design against guardian:** `D ⊥ G` when `D ⊎ G` satisfies the anchored pole (below). In R11 the design takes role 1 and the guardian role 2.
- **Guardian against guardian** (Def 8, p. 12; dogs only, no cerberi: choice 4): `G ⊥ J` when `G⁻ ⊥ J` and `J⁻ ⊥ G`. Orthogonals `𝒮^⊥` are taken among the regular guardians at the same location.
- **Designs of a set of guardians** (Def 11): the designs orthogonal to all of them.
- Classes follow the library, not Girard's residual policy (choice 2), and H3 is kept unchanged (choice 6).

**The anchored pole.** Three readings occur in the records. The proofs need the first.
- **The strict pole** (primary since review 23): the union has bounded support and finitely many classes, and **exactly one correct saturated class in all**, whose residual contains **exactly one occurrence of `⚓`, counted with multiplicity,** and no site ray. Padding may remain.
- **The repeated-anchor pole** (comparative): the same, with `⚓` allowed to occur more than once in the residual. Before review 23 this was the pole in force, and verifier V's model computed with it.
- **The weak pole** (rejected): one anchored class, other classes allowed.

Under H3 a class uses each star at most once (Lemma A), and a guardian carries one `⚓`. So wherever H3 holds, the strict and repeated-anchor poles coincide. They can differ only in unions without H3: the instantiation unions of §2.8 and the H3 study of §7.

### 2.5 What C-a4 found: self-duality and its costs

The notion of self-duality is fixed first: literal equality `A = A^⊥`; equality up to relocation, up to observational equivalence, or an isomorphism compatible with duality. Proofs are in A.3.

**In R00, nothing is self-dual.**
- **Theorem A:** no constellation is orthogonal to itself under R00's pole [hand: checked] (premises checked against `Orthogonal`, `LinearConstellations` and `singleClass_iff_of_noLink`).
- So no behaviour is self-dual, literally or up to any orthogonality-preserving equivalence, `~E` included. Relocations of odd order, the global polarity flip and sign-preserving involutive relocations are also refuted. Other automorphisms are Open.

**Self-duality, regime by regime** [hand; small scripts as evidence]:

| Regime | Self-orthogonal objects | Self-dual behaviours |
|---|---|---|
| R00 | none (Theorem A) | none |
| R10 | exactly the single stars with one site ray [hand: agent] | none: blocked by the empty test, and at two or more sites by free rays [hand: agent] |
| R01 | none, apart from the degenerate pair (∅, `{[⚓]}`) [hand: agent] | none |
| R11 | the guardians that are self-orthogonal are exactly the wires `[ℓ(t), ⚓]` [hand: checked] | exactly the families of wires at one site whose payloads form a maximal pairwise-unifiable set [hand: agent] |

- **Qualified by the regimes investigated.** Among these four regimes and the two controls, self-duality exists only in R11 and R11°, only at one site, and no compound formula has a self-dual interpretation. These are atomic, ヲ-like behaviours. Nothing is claimed about regimes outside this family.
- **R11° adds only the degenerate `{[⚓]}`** to R11's self-dual behaviours.
- Agent D's prediction, that R10 removes one half of Theorem A's proof and R01 the other, was half right: R01's contribution is removing the empty test, and only both changes together allow self-duality.

**What each change costs.**
- **R10 loses separation at atoms** [hand: argument checked; computed]: members of `⟦X⟧` are orthogonal to each other, so `⟦X⟧ ⊊ ⟦X^⊥⟧`, and every proof of `X` at an address is a proof of `X^⊥` there. Duality stays formally coherent: `interp_dual`'s triorthogonal argument still applies.
- **R01 and R11 with Def 3 lose acceptance by failure** [hand: agent; computed]. No guardian accepts `L = [+x, −x, +y, −y]` and rejects `N = [+x, −x, +y, −z]`. So Lin is no longer cut out by tests (M2.4 is lost), and the sign test is not a guardian. The exclusion of MIX by disconnection and the count survive, and the count now forces `d = 0`.
- **R11 and R11° also lose separation at atoms** [hand: checked]. The generic wire `[ℓ(X), ⚓]` and the generic design `[ℓ(X)]` lie on both sides of every atomic behaviour generated by wires, since a variable unifies with every payload. So `A ∩ A^⊥ ≠ ∅` at every atom, and `⟦X⟧ ⊊ ⟦X^⊥⟧` at both levels. Equality holds exactly when the typing's payloads form a maximal pairwise-unifiable set, as for the self-dual atoms.
- **R11° recovers M2.1's separation** of `L` from `N`, by external tests `[⚓] ⊎ T` that test by failure.

**R11 against R11°** (issuecomment-7201271681).
- **They interpret every formula identically** [hand: checked]. A guardian whose petiole is singular is never guardian-orthogonal to a regular guardian: the class that makes `G⁻ ⊎ J` succeed reappears in `J⁻ ⊎ G` beside the isolated star `[⚓]`, which gives two classes. Formula guardians are built from regular wires.
- **Duality** [hand; reading]. For guardians it holds: Def 8 is symmetric, so orthogonality is a Galois connection and an involution on behaviours. For objects it is not an involution: a design has no canonical petiole (p. 12), and pruning forgets which star was the petiole. Two-sorted coherence holds at atoms, and is Open for compound formulas.
- **Identities and composition** [hand]. The atomic axiom is a unit. The η-wiring at a compound formula is a design [hand sketch]. With signs painted by the placement, an R11 interaction has the same link graph, equations and classes as R00's (Lemma P) [hand: argument checked], so a cut executes as in R00. The record transfers associativity up to presentation from `wiredCut_assoc` [Lean main]; that lemma's hypotheses ask the operands to be R00 members (`placed`), which for R11 designs is part of H-corr below, so the transfer is conditional on it [this report's precision; the record is now corrected in place]. Closure of designs under cut, and the general unit law, are Open.
- **H-corr** [hypothesis]: the R11 designs of a placement are exactly R00's admissible members with signs erased. Checked by hand at atoms, at `X⊗Y`, at `X⅋Y` and at the identities. It is Open.

### 2.6 What the linear base forbids: C1 and C2

Two impossibility results bound the polymorphic switch rules within R00's linear base. Proofs are in A.3.

**C1, for P_inst** [hand: checked, with the correction below]. *The class:* members of `⊢ Γ` unchanged; unions required to lie in 𝒰ᵒ (H3); tests position by position, so that at each sub-position of an instantiated leaf the test has a ray dual to the member's ray at that leaf.
- Every member holding a leaf fails: its ray there has two partners, one test ray at each sub-position, which breaks H3.
- Every member at degree 0 holds a leaf, by `member_count`. So grade `(0, 0)` is uninhabited, which refutes P_inst in this class.
- The residual case, a member holding no leaf, is `∅`. It fails the adapted test of an instantiation that turns some literal into a par, since that test has at least two stars and no links (`adaptedTest_mem_tests` [Lean main]) [hand: checked]. So no grade is inhabited, relative to test families that contain the adapted tests of `Γ[v]`.

**C2, for P_basis** [hand: agent D; the coordinator checked the statement and the role of the class, not case (β); a reported refutation, with an incomplete proof record at case (β)]. *The class* PB-H3: H3 kept, members unchanged, any family of one-site bases under which the binary identity survives, and unions required to be one-class trees. If the binary identity survives, so does the lone-leaf star `Λ = [+a(X), −b(X), +c(Y)]`, of grade `(1, 1)`. So P_basis's prediction, that non-zero charge dies, fails throughout the class.

**Neither depends on the pole or on intrinsic signs** [hand: agent]. C1 rests exactly on H3 and unchanged members; C2 rests essentially on one-site bases, and also uses H3 and unchanged members. So both hold in all four regimes: no change of polarity or pole can reopen P_inst or P_basis within these classes.

### 2.7 Saturation: three notions, and why static saturation is kept

Review 20 asked whether acceptance by failure belongs to the observation or is an artefact of the library's saturation. Agent S kept three notions apart (issuecomment-7201121888, issuecomment-7201644126). Proofs are in A.2.

**The notions.** For a free port `p` of a diagram:
- **(i) locally linkable:** `p`'s ray has a dual partner in the constellation (`Linkable`);
- **(ii) correctly extendable:** the diagram has a correct extension at `p`;
- **(iii) saturated,** in three variants:
  - **static** (the library's): correct, and no free port is locally linkable;
  - **maximal-correct:** correct, and no correct extension exists;
  - **complete** (Girard's normal form): correct, and no free site ray at all.
- **Implications:** complete ⟹ static ⟹ maximal-correct.

**Results.**
- **Static saturation is the sources' own definition** [reading: checked]. ES2022 Def 2.19 (p. 13) defines saturation as ⊑-maximality among all diagrams, with no correctness condition, and Def 2.27 (p. 17) keeps the correct ones. ES2020 Example 28 (p. 6) is incompatible with maximal-correct saturation [hand: checked].
- **Where static and maximal-correct differ** under H3 [hand; computed]: exactly on components with no correct, statically saturated diagram. On an acyclic component with unsolvable equations (F1), static saturation gives 0 classes and maximal-correct at least 2 [hand: checked]. On a cyclic component with no solvable finite cover (F2), static gives 0, maximal-correct 0, finitely many or infinitely many.
- **Maximal-correct saturation is not conservative** [hand: checked in the parts stated]. Every acceptance by failure becomes a rejection. The sign test accepts no member with a star, so the sign-tested sector as defined becomes empty.
- **Complete saturation is degenerate as a replacement** [hand: agent S; checked]. The blank star is a complete class, while a member alone leaves a free site ray in every star; so the blank is orthogonal to every member and is a test of every formula. Then `blank ⊎ blank` is a test of every sequent with two or more formulas, and of every par, and gives two classes against any member, so those have no members. Without plain-only stars it is not degenerate, but the failure-based tests disappear and no test separates `L` from `N`. Completeness is carried safely only by the anchored pole.
- **Failure belongs to the observation** [reading]: ES2022, ES2020, the thesis's abstract and concrete executions, and Girard all define execution so that a saturated diagram is discarded when incorrect.
- **The thesis's Thm 51.16 fails** under both readings of its step rule [hand: agent S; checked] (A.2).
- **Under reuse** [hand; reading]. Once a ray may have several partners, Lemma A is lost: one class can contain several copies of a star over an acyclic dependency graph. Static saturation is then global (a free port counts as linkable if a partner exists anywhere), complete saturation local. Static saturation stays principled: ES2022's extension order already allows repeated stars (Fig. 13(b), p. 13), and it reproduces the reference exactly on every union satisfying H3.

**Consequence.** Static saturation is kept throughout, with no rule special to reuse. M2.9 depends on it: its sector changes with the notion of saturation (maximal-correct empties it; complete is degenerate), so independence from the saturation notion is not available.

### 2.8 The instantiation regime PI⚓

PI⚓ realises Girard's position-by-position instantiation in the anchored regimes. Review 21 recorded it as **a new interaction regime, not a theorem of the H3 model** (ruling 1). Its primary form is in R01; R11 gives the same proofs except where stated.

**Setting.** A sequent `⊢ Γ = ⊢ C₁, …, C_k` with `Γ ≠ []` (Girard's Def 12), at its root placement. At a leaf `λ`:
- the member sign `s(λ)` is `+` at `Xᵢ` and `−` at `Xᵢ^⊥`;
- the test sign is `t(λ) = −s(λ)`.

In R11 signs are dropped: designs and pruned guardians take role 1, guardians role 2.

**Interpretation I: Girard's literal superegos** (dogs only). A *wire* at `λ` is one star holding exactly one site ray at `λ`, together with `⚓` and possibly padding.
- **Literals.** `𝔗(λ)` is:
  - `Wu(λ)` at `Xᵢ`: the wires with sign `t(λ)` whose payload unifies with `i·Y`;
  - `Wg(λ)` at `Xᵢ^⊥`: the wires with sign `t(λ)` whose payload generalises `i·Y` (`i·Y` is an instance of it).

  These are `gen^⊥` and `gen^⊥⊥` for the generators `gen = {[+λ(X), ⚓], [+λ(i·Y), ⚓]}` (Lemma 0, A.6).
- **`⊗`:** `𝔗(C⊗D) = {G ⊛ J}`, where the fusion `⊛` renames apart, takes the union, and merges the two petioles into one star with one `⚓`.
- **`⅋`:** `𝔗(C⅋D) = {G + J⁻, G⁻ + J}`, renamed apart.
- **Sequents:** `𝔗(Γ) = {G_k + Σ_{j≠k} G_j⁻ : G_j ∈ 𝔗(C_j)}`.
- **Designs:** `Des(Γ)` is the set of designs orthogonal to every test in `𝔗(Γ)` (Def 11).

The tests are *generated*: they are not closed under biorthogonality.

**Typed and untyped.** Interpretation I as stated types the atoms: `Wu` and `Wg` carry index payloads. Its **typing-free variant** uses at each leaf the one-element superego `{[t(λ)λ(Z), ⚓]}`, the generic wire. The objects are untyped in both: every site ray of an object carries a variable. Only the atomic tests differ.

**Generic tests.** A test is *generic* when each of its site rays carries its own fresh variable. The generic wires lie in `Wu` and in `Wg`, so every switching of every sequent has a generic test.

**Instantiation.**
- An **all-compound instantiation** `v` sends each atom index `i` to a connective `∘ᵢ ∈ {⊗, ⅋}`.
- `Γ[v]` replaces each `Xᵢ` by `Xᵢ ∘ᵢ Xᵢ` and each `Xᵢ^⊥` by `Xᵢ^⊥ ∘ᵢ^⊥ Xᵢ^⊥`, where `⊗^⊥ = ⅋` and `⅋^⊥ = ⊗`. Its leaves are `λ·l` and `λ·r`.
- `v` **makes `λ` a tensor** when `λ`'s literal becomes a `⊗`: at `Xᵢ` when `∘ᵢ = ⊗`, at `Xᵢ^⊥` when `∘ᵢ = ⅋`. The substitution is uniform per atom and respects negation, so exactly one of `Xᵢ` and `Xᵢ^⊥` is made a tensor by each `v`.
- **The split** `split_v(Φ)` replaces each star `σ` by `σ_l` and `σ_r`, which carry `σ`'s rays at the leaves `λ·l`, respectively `λ·r`, and keep its padding.

**Relocation with side markers.** `π_v` sends a test ray `±(λ·d)(u)` of `Γ[v]` to `±λ(m_d·u)`, and fixes plain rays (so `⚓` too). Only one property of the markers is used: `m_l` and `m_r` are ground, plain and distinct.

**The pass condition.** A *variable object* is a design all of whose site rays carry variable payloads. It *passes* when:
1. `Φ ∈ Des(Γ)`, and every site ray of `Φ` has a variable payload;
2. for every `v` and every test `G ∈ 𝔗(Γ[v])`, the union `U = Φ ⊎ π_v(G)` satisfies the strict pole: bounded support, finitely many classes, and exactly one class in all, whose residual contains exactly one `⚓` and no site ray.

The links are the regime's. **H3 is not required in `U`.** Every ray of `Φ` has two partners there (§4.4).

**Where H3 holds.** In every orthogonality of the interpretation: Lemma 0's atomic superegos, Def 8, `Des(Γ)` and `Des(Γ[v])`. It is dropped only in the instantiation unions. §7 studies what happens when it is dropped everywhere.

**Families.** For a family `V` of all-compound instantiations, an object *passes `V`* when it satisfies (2) for every `v ∈ V`. Theorem P concerns the family of all of them.

**The closed interpretation I_cl** (agent R's closed variant): `𝔗_cl(Xᵢ) = Wu`, `𝔗_cl(Xᵢ^⊥) = Wg`, `𝔗_cl(C⊗D) = (𝔗_cl(C) ⊛ 𝔗_cl(D))^⊥⊥` and `𝔗_cl(C⅋D) = 𝔗_cl(C^⊥ ⊗ D^⊥)^⊥`, with sequent tests as in I. Then `𝔗_cl(C^⊥) = 𝔗_cl(C)^⊥` for every `C`.

**The library's stars, not Girard's Déf. 1.** Girard's Déf. 1 asks every ray of a star to use "exactement les mêmes variables" [reading: checked by the coordinator]. With a ground `⚓` (choice 1), no wire with a variable payload would then be a star. So PI⚓ uses the library's stars, and every result about it is relative to that departure.

**Why the earlier candidate H-PI failed, and why H-PI⚓ escapes.**
- **H-PI** (milestone 1) reused stars, addressed sides in payloads and substituted `X ↦ X∘X`, in R00. Verifier E showed that the identity at `⊢ X, X^⊥` fails a genuine test of the instantiated sequent [computed; that the test is a placed test was elaborated in a scratch Lean file on `main`], and that no object passes on any nonempty sequent [hand: agent E].
- **The fault** was in the relabelling: R00's empty atomic test makes unbalanced tests of `Γ[v]`, and static saturation counts a port that is linkable only through an incorrect extension (`rayInjectiveSaturated_iff_not_linkable`; the coordinator checked the lemma).
- **Under the anchored pole** the empty set is not a test. Every generated test of `Γ[v]` holds each leaf exactly once (Lemma B), so every relocated test is balanced. This balance comes from the regime's own interpretation, not from a family defined through the relocation, so it meets the requirement of independently defined tests.

### 2.9 Assumptions, theorem by theorem

There is no blanket scope. Each theorem states its own, and §8 discusses which assumptions keep identifiable roles. In summary:

| Result | Regime and domain | Further assumptions |
|---|---|---|
| M2.9 (§3.3) | R00, static saturation; a nonempty apart placement; sign-tested members | tests range over the whole universe 𝒰ᵒ_L, not only generated tests |
| The forgetful map (§3.4) | R00; linear members up to `~E` | Fleury–Retoré and MLL+MIX cut elimination, through secondary sources |
| Theorem P (§4.2) | PI⚓ in R01 and R11 (and their ° variants); interpretation I or its typing-free variant; the strict pole (the repeated-anchor pole gives the same set); variable payloads; `Γ ≠ []` | the library's stars; agent R's choices 1–6; Danos–Regnier and sequentialisation |
| Proposition F and the exact-cover theorem (§5) | as Theorem P, for one instantiation and for a family `V`; both poles; typed and untyped | — |
| The generalised calculi (§5.4) | the typing-free variant; a nonempty family `V` | — |
| Composition (§6.1) | as Theorem P | classical MLL cut elimination |
| I_cl (§6.2) | as Theorem P, with the closed interpretation | the partition duality, reproved here |
| H3 (§7) | PI⚓ with the strict pole; H3 dropped from every orthogonality | each result names its regime (R01 or R11) and its class of designs |

---

## 3. Observational equality and linear arrows

D1 kept R00's universe and varied the restrictions within it. This section reports the results on observation (what the tests can see), and on the linear sector's arrows (what proof-net identity forgets).

### 3.1 Milestone 1: abstract regimes and stellar sub-sectors

**Abstract regimes (M1, agent C).** The setting is partitions of a sequent's leaves, the five poles of §1.2 on `G(P, Q)`, and five local sets: none, (S1) (cells of at least two leaves), (S1)+(S2) (binary cells dual), (S2⁺) and linear. Proofs of T1 and T3 are in A.1.
- **A test-invariant quantity** [hand: checked]. Every test has `n − k⊗` blocks, so `κ = c − β₁ = |P| − k⊗` is the same for every test, and `δ = E + 2(κ − 1)` with excess `E = Σ(|p| − 2) = n − 2|P|`.
- **T1** [hand: checked]. With (S1), at `δ = 0`, a single acyclic test forces binary cells. So the tree and forest poles accept the same configurations at `δ = 0`. With (S2) these are exactly the Danos–Regnier-correct dual linkings. Binarity emerges here; duality is selected by (S2).
- **T2** [hand: checked; derived]. A connected pole with cycle rank `b ≥ 1` forces excess `2b` at `δ = 0`, so nothing it accepts there is binary. This holds in the abstract setting and in interaction graphs.
- **T3** [hand: checked; computed to 7 leaves]. For the tree and forest poles, switchings and witness partitions give the same verdict for every partition. For the cyclic poles they differ.
- **T8** [hand: agent]. Each structural rule holds exactly when the pole is closed under the rule's action on `(c, β₁)`. This matches phase semantics (MIX iff `⊥·⊥ ⊆ ⊥`; weakening iff `⊥` is an ideal).
- **T4(e)** [hand: agent; computed]. No partition-level test observes the local tests: separating them needs tests that see variables.
- **Composition by block fusion** [hand: agent; computed]. Tree and forest are closed and have exact units; the three cyclic poles are not closed, and the poles requiring `β₁ = 1` have no units.

**Reference rows (M3, agent A).** Five composition entries and six structural rules, for four domains of R00: the broad member sector, admissible arrows up to `~ps`, sign-tested arrows up to `~E`, and G-nets. 174 cited declarations were elaborated [Lean main]. Two results bear on this report:
- **MIX by disconnection is impossible in all four domains** [hand: checked, from `member_count`].
- **Binarity at degree 0** holds for colour-tested members, and local dual typing for sign-tested ones (§2.3). Outside them binarity fails even at degree 0.

**Stellar sub-sectors (M2, agent A).** Lin, NoCopy and NoLone (§2.3).
- **M2.1** [hand: argument checked]. `L = [+x, −x, +y, −y]` and `N = [+x, −x, +y, −z]` are separated by one of the model's colour tests: colour roots 0–2 with `l` and root 3 with `r`. `L` passes, since `y` sits at two leaves of different colours; `N` fails.
- **Separation in this direction is possible only by failure** (M2.2, M2.3) [hand: agent]. Positive acceptance is preserved by splitting a variable into lone occurrences, so `L`'s acceptance must come from its own interaction failing beside the blank star.
- **M2.4–M2.6** [hand: M2.4 checked; M2.5 and M2.6 agent]. Lin, NoLone and NoCopy are biorthogonally closed behaviours cut out by tests of the model. This is a characterisation, not emergence: the defining tests restate the targets in dual form.
- **M2.8** [hand: agent; computed, about 14 million cut pairs]. All three are closed under the wired cut.
- **Their calculi differ from G on arrows** [hand: agent]. G_lin proves exactly MLL+MIX. NoCopy proves what G proves, with different arrows: at `⊢ Xᵢ, Xᵢ^⊥, Xᵢ^⊥`, G has three class partitions and NoCopy two.
- **Grade profiles** [hand: agent; computed]. The full sector and NoCopy: `‖q‖₁ ≤ δ` with matching parity, an independent hand proof of E7. NoLone adds `q ≤ 0`. Lin: exactly `{(2j, 0)}`.

**The switch rules after milestone 1.** L1 was not triggered: arrows differ on sequents provable in both regimes, in the abstract setting (agent C) and in the stellar one (agent A). L2 was Established for all three sub-sectors, and its consequence was a Lean probe of the linear sector.

### 3.2 The linear-sector probe [Lean research]

**Where.** Branch `research/c3-linear-sector`, head 3e6b510 at the probe's end (tree 16de64d), branched from `main` 4f3b71d; extended by M2.9 to cc00813. No PR. 57 headlines at cc00813 use at most `propext`, `Classical.choice` and `Quot.sound` (Appendix D).

**Results.**
- **Observational definability and biorthogonal closure** (M2.4). Lin is exactly what is orthogonal to the sign tests and the linearity tests (`linMember_eq_neg`), and is biorthogonally closed (`linMember_biorthogonal`). A characterisation, not emergence.
- **Cut closure** (M2.8). `linMember_wiredCut`, with `hMGU`, which the wired cut needs. It is proved by a charge count, so agent A's Lemma F was not needed.
- **The five composition entries**, as restrictions of `NetP`'s (`linP_rightStarUnits`: Shulman's Def 7.2 with units; `linCompP_eq_netCompE`: C = E restricts).
- **The calculus G_lin.** Cut-free G_lin proves exactly what MLL+MIX proves (`gLinProvCF_iff`). Up to presentation, the linear G-nets are the nets of cut-free G_lin derivations (`linNet_gnetStatic`, `exists_glin_net`).

**Limitations.**
- Closure under static composition (`linNet_fuse`, `linCompP`, `linP_rightStarUnits`) takes `hMGU` as a premise, through `exists_named_gnet`, although nothing executes. Main's `netCompP` needs none.
- Only cut-free G_lin is in Lean. Its closure under G's cut reductions is [hand]: an atomic merge of two linear axioms is linear.
- The Lean tests carry the plain padding that `blockStars` builds in.

**Review 19's question.** Linearity of variables does not imply binarity of stars. At `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥`, the fused star `[+0(x), −1(x), +2(y), −3(y)]` and the two binary stars have the same pairing; the first is a linear member and the second is not a member (`review19_example` [Lean research]). So the probe studied the map that forgets a linear arrow's grouping and keeps its pairing.
- A linear member's **pairing** puts two leaves in one block when one star carries one variable at both (`pairPart`). Its blocks are dual leaves of one atom (`pairPart_linking`).
- Its **grouping** is its star partition. The pairing refines the grouping (`pairPart_le_starPartition`).
- **The image is the MLL+MIX proof nets.** ⊆: a linear member's pairing is acyclic against every dual witness partition (`linMember_pairing_forest` [Lean research]), hence acyclic in every switching (T3 [hand: checked]); that is MLL+MIX correctness (Fleury–Retoré, read through Nguyễn, arXiv 1901.10247v4, Thm 2.14 [reading]). ⊇ [hand: agent L]: Fleury–Retoré sequentialise an MLL+MIX net; the derivation becomes a cut-free G_lin derivation with MIX by fusing one axiom of each premise (`GLinProvCF.mix` [Lean research]); its net has the same pairing (this last step is not in Lean).
- **The fibre criterion** [Lean research: `linMember_iff_forest_count`, through Euler's formula for two partitions, `tree_iff_forest_count`]. A G-shaped constellation with linear classes is a linear member exactly when its grouping is acyclic against every dual witness partition and has `k⊗ + 1` blocks.
- **In words** [derived; the criterion for one witness partition, agent L's, checked by the coordinator]. The fibre over a correct linking consists of the ways to group its links into `k⊗ + 1` generalised axioms so that the grouped net is connected and acyclic in every switching. With no tensor, the fibre is the single star (`starCount_eq_one_of_noTensor` [Lean research]). Over a linking that is already MLL-correct, the fibre is the binary grouping alone.

**Summary** [derived]. A linear arrow is an MLL+MIX proof net together with a grouping of its links into `k⊗ + 1` generalised axioms that makes the net switching correct. "The pole sees it" means only that the tree condition decides which groupings are admissible; whether two admissible groupings are observably distinct is the question M2.9 answers.

### 3.3 M2.9: observational completeness [Lean research]

**The statement** (fixed in review 19, as formalised at cc00813):

```
erasedEquivalent_iff_orthogonal : PlacedApart Θ → Θ ≠ [] → SignTested Θ Φ₁ → SignTested Θ Φ₂ →
  (ErasedEquivalent Φ₁ Φ₂ ↔ ∀ T, Universe (placedSites Θ) T →
    (Orthogonal (placedSites Θ) T Φ₁ ↔ Orthogonal (placedSites Θ) T Φ₂))
```

`Universe L` is 𝒰ᵒ_L. In words: on a nonempty apart placement, two sign-tested members are equal up to `~E` exactly when every test of the universe is orthogonal to both or to neither.

**The route** (agent M; A.4).
1. **`~E` is two partitions** (`erasedEquivalent_iff_partitions`). Two G-nets are `~E`-equivalent exactly when their star partitions and class partitions agree.
2. **Different star partitions** (`exists_test_of_starPartition`). Take leaves `a` and `b` in one star of `Φ₂` but in different stars of `Φ₁`. The test is a one-colour colour tree on a partition `tqPart` of all the leaves, whose one large block meets `a`, `b` and one leaf of every other star of `Φ₁`. Against `Φ₁` the union is a solved tree, so one class. Against `Φ₂` the star holding `a` and `b` is linked twice to the large block: a closed walk of two distinct links, so infinitely many classes, and the union leaves the universe. This test uses neither the blank star nor acceptance by failure.
3. **Equal star partitions, different classes** (`exists_test_of_pairPart`). The test is `blank ⊎ colourTree`, coloured `l` on one class of `Φ₁` and `r` elsewhere. It accepts the member whose class is split, by failure.
4. **(⇒)** is `orthogonal_erasedEquivalent_iff` [Lean main].

**Scope and qualifications.**
- **The quantification is over the whole universe**, not over generated tests. The class-partition separator (step 3 of the route; case 2 in A.4) uses acceptance by failure, and the star-partition test (step 2) does not. A failure-free variant of case 2 exists by hand only: the same colour tree without the blank, with its verdicts swapped [hand: agent S; checked by agent M]. It still rejects by the failure of a tree, so it does not make M2.9 independent of failure, and it is not a theorem of independence from the saturation notion.
- **M2.9 depends on static saturation.** The sign-tested sector itself changes with the notion of saturation (§2.7).
- **A by-product:** `pairPart_presentationEquivalent` [Lean research] makes the forgetful map of §3.4 well defined in Lean.
- **Before Lean,** review 20 required a full hand reconstruction. The written case (b) of agent A's first proof covered only one configuration (2,316 of 13,392 linear fibre-mate pairs in an 8-leaf family met it in neither direction [computed]); agent M's free-star lemma [hand: checked] and agent S's double-link test [hand: agent S, checked independently by agent M; its core step checked by the coordinator] each close the gap (A.4). Lean follows the second.

### 3.4 The forgetful map [hand]

Agent M (issuecomment-7201809465); review 21 accepted it as a hand result. Proofs are in A.5.

**The map.** `F` sends a linear member, up to `~E`, to its pairing.
- **Well defined:** the class half of `erasedEquivalent_iff_partitions` (in Lean via `pairPart_presentationEquivalent`).
- **Into the MLL+MIX-correct linkings:** `linMember_pairing_forest` [Lean research] with T3 [hand: checked].
- **Onto them** [hand: agent]: Fleury–Retoré's sequentialisation [reading, through secondary sources] and MIX as axiom fusion in G_lin.

**Composition is path composition** [hand: checked].
- In a composite of two linear G-nets along a cut `A`/`A^⊥`, each leaf has exactly one pair edge and at most one cut wire. So pairs and wires form paths and cycles.
- A path alternates pairs and wires and ends at uncut leaves. Its sign flips `2k − 1` times, so its ends form a dual pair: this is the path composition of linkings, which is what MLL+MIX cut elimination does to axiom links [reading: Blute–Scott §2.1–2.2; Hughes 2012, §3.1].
- **No cycle occurs.** In the graph of the operands' stars and the cut wires, `V − E = k⊗(Γ) + k⊗(Δ) + 1`, the number of stars of the composite G-net. No star of a G-net is empty, so every component gives a star, and the graph is a forest.
- `F` also preserves identities (the η-wires), relocation and exchange. So **`F` is a strict morphism of `∗`-polycategories with units onto the MLL+MIX proof nets. It is full on hom-sets and not faithful.**

**The fibres.**
- For a correct linking `π` and a dual witness partition `W`, let `κ_W` partition `π`'s links by the components of `G(W, π)`. There are always `n/2 − k⊗` components, one more than the number of MIX rules in any sequentialisation [hand: agent M].
- **`fibre(π) = 𝒦(π)^⊥`** [hand: checked]: a grouping of the links is admissible exactly when, for every `W`, the incidence graph of the groups and the blocks of `κ_W` is a tree. So in Danos–Regnier orthogonality on the set of links, the fibre is the orthogonal of `{κ_W}`, hence equal to its own biorthogonal. Reading it as a "type" in Acclavio–Maieli's sense is an [analogy].
- **`fibre(π)` is the set of groupings that MIX by fusion produces** [hand: agent]: those of MLL+MIX sequentialisations of `π` in which each axiom is a star and each MIX fuses one star of each premise.
- **Composition on fibres is neither onto nor injective** [computed; the non-surjectivity example checked by the coordinator by hand]. So composition loses grouping information, and does not reach every grouping over the composite linking.

**Scope: where grouping information lives** [hand].
- **Grouping information exists only where MIX is needed.** A linear member has `k⊗ + 1` stars; a linking that needs no MIX has `k⊗ + 1` links. So each star holds one link, the fibre over an MLL proof net is one point, and `F` is a bijection there.
- **A linking that needs MIX can still have a one-point fibre.** At `⊢ X, X^⊥, Y, Y^⊥` the linking needs MIX, but `k⊗ = 0` forces a single star, so the fibre is the single fused star. More generally, with no tensor the fibre is one point.
- **Observability.** In R00 the grouping is observable, by tests that are not generated: M2.9 separates fibre-mates with the colour tree on `tqPart`. Whether R01's generated tests can see it is a [hypothesis] of the coordinator's (they cannot, on a sketch through Lemma B): it turns on the quantification dimension.
- **Anchored instantiation removes it.** A grouped star of `j ≥ 2` links carries `j` variables, so it fails in PI⚓ by L2 (§4.2). The groupings found in R00 do not survive there.

### 3.5 How D1 and D2 meet

- **D1 finds extra structure; D2 removes it.** In R00 the linear sector's arrows carry more than MLL+MIX proof nets: the MIX groupings, which the model's own tests can observe (M2.9). PI⚓ selects exactly the MLL proof nets, over which the forgetful map is a bijection, and grouped stars fail.
- **The observation family determines the cells.** Restricting the family of instantiations changes the admissible cells (§5). That is the precise bridge between D2's selection and D1's generalised axioms.

---

## 4. Polymorphic selection of logical cells

D2 changed the construction of the universe. This section reports what polymorphic interaction selects in PI⚓ (§2.8): which cells survive instantiation, and which ingredient of the regime is responsible for each constraint.

### 4.1 The question

P_inst's switch rule asked for a stellar realisation of position-by-position instantiation that keeps one-class trees and whose inhabited grades are exactly `{(0, 0)}`, with necessity and realisability both proved. Girard's claim behind it is that closure under instantiation forces binary dual links. Within R00's linear base the answer is negative (C1, §2.6). PI⚓ gives a positive answer beyond it.

### 4.2 Theorem P

**Theorem P** (agent S; issuecomment-7202004798, issuecomment-7209521599). For `Γ ≠ []` and a variable object `Φ`, `Φ` passes every all-compound instantiation exactly when `Φ` is, up to padding and renaming, the net `V_π` of a cut-free MLL proof `π` of `⊢ Γ` (one binary star `[λ(x_a), λ′(x_a)]` per axiom `a`, with the member signs).

**Corollary.** Across nonempty sequents, the inhabited grades are exactly `{(0, 0)}`; an unprovable sequent has no passing object at all (A.6). Instantiation selects exactly the binary dual cells of correct MLL nets. MIX nets fail too.

**Status.** Established [hand + classical: Danos–Regnier and sequentialisation], in the scope below.
- The coordinator checked in full the structure of the proof, L1 (links, sides, correctness and saturation), the grade computation, soundness and Lemma S; and balance, L2 and the typing lemmas at the level of their arguments.
- Verifier V, an independent agent briefed to refute it (review 21), could not. It verified all five obligations: balance, relabelling, multiple variables, atomic typing and realisability, and the remaining lemmas. One step's wording failed and was repaired (below). The coordinator checked V's counterexample and both repairs by hand, the two Lean facts V cites, and Girard's Déf. 1.
- P_inst was then declared Established relative to H-PI⚓ (review 21's switch).

**The proof in outline** (complete proof in A.6).

| Step | Content | Status |
|---|---|---|
| Lemma A | Under H3, an acyclic component gives one class if solvable and none otherwise | [hand: verified by V] |
| Lemma 0, 0′ | The atomic superegos are `gen^⊥ = Wu` and `gen^⊥⊥ = Wg`; generalisation is unifying with everything that unifies with `i·Y` | [hand: argument checked; verified by V] |
| Lemma G | Against a generic side holding each leaf once, orthogonality forces a single tree with every site ray linked, and makes the other side hold each leaf once | [hand: argument checked; verified by V] |
| Lemma B, B4 | Generated tests hold each leaf once, with a switching partition as star partition; designs hold each leaf once and have `k⊗ + 1` stars | [hand: argument checked; verified by V] |
| L1 | For one-variable designs, relabelling is a bijection of classes between `Φ ⊎ π_v(G)` and `split_v(Φ) ⊎ G` | [hand: checked; verified by V] |
| L2 | A star with two variables fails at every `v` | [hand: argument checked; verified by V] |
| L3 and the grades | `2s = k⊗(Γ[v]) + 1`, hence `q = 0` and `δ = 0` | [hand: checked; verified by V] |
| Lemma S | A singleton star fails: make its literal a par | [hand: checked; verified by V] |
| Lemma T, repaired | Typed tests with distinct constants kill pairs across atoms and positive pairs; the charge kills negative pairs | [hand: argument checked; gap found and repaired by V; repair checked] |
| Lemma P2 | A star holding two leaves that are not a dual pair fails: make both tensors | [hand: verified by V; checked] |
| Lemma D | A linking of dual pairs in `Des(Γ)` is a correct net, so it is some `V_π` | [hand + classical: Danos–Regnier, sequentialisation; verified by V] |
| Soundness | `V_π ∈ Des(Δ)`, and `split_v(V_π) = V_{π[v]}` | [hand + classical: Danos–Regnier; checked; verified by V] |

**The repaired step** [hand: checked].
- **The gap.** Lemma T used one constant `c` at every positive leaf. Then `x = i·c` and `x = i·c` are solvable, so a `(+, +)` pair of one atom survives typing, and a `(−, −)` pair of the same atom balances the charge.
- **The witness.** `Γ = ⊢ X⊗X^⊥, X, X^⊥` and `Φ₀ = [+0l(x), +1(x)] + [−0r(y), −2(y)]`. Its linking is a Danos–Regnier tree and `q = 0`, and it passes the generic tests and the one-constant tests.
- **The theorem stands:** `Φ₀` still fails. Distinct constants kill it, and so does `v(X) = ⊗`, by a 4-cycle.
- **Repair 1:** pairwise distinct ground constants at the positive leaves. These wires lie in `Wu`.
- **Repair 2:** Lemma P2 (§4.3), which needs no typing and no charge count.

**Scope.** PI⚓ in R01, and in R11 by the same proof; their ° variants change nothing.
- Interpretation I with generated tests, or its typing-free variant. V proved more [hand: verified by V]: the pass set does not depend on how atoms are typed. Any atomic superego that contains the generic wire and lies inside `Wu` (or `Wg` at a negative leaf) gives the same pass set, including the one-element superego.
- The strict pole. The repeated-anchor pole gives the same pass set (§4.6).
- H3 in the interpretation, dropped only in the instantiation unions.
- Variable payloads; `Γ ≠ []`; agent R's choices 1–6; the library's stars, not Déf. 1.

**The pole matters.** S's proof uses the strict reading in Lemma 0, Lemma G, L2 and Lemma S. Under the weak pole (other unanchored classes allowed) the theorem is false: MIX nets pass, and so does `[+a(x)] + [−b(y)]` at `⊢ X, X^⊥` [hand: verified by V].

**Against verifier E.** Every counterexample E gave to H-PI uses a test with no ray at some sub-leaf: the empty atomic test, or a removed pendant star. Lemma B excludes such tests here [hand: agent; verified by V].

### 4.3 The pair-selection lemma is Girard's mechanism

**Lemma P2** (verifier V). Let `Φ ∈ Des(Γ)` have one variable per star. If a star `σ` holds two leaves `λ, λ′` that are not `{Xᵢ, Xᵢ^⊥}` of one atom, then `Φ` fails some test. Choose `v` making both leaves tensors. In every test of `Γ[v]`, `λ·l` and `λ·r` lie in one star `B`, and `λ′·l` and `λ′·r` in one star `B′`. So `σ_l` and `σ_r` both link `B` to `B′`: a 4-cycle, or a double edge if `B = B′`. Against a generic test this is a correct saturated diagram on a cycle, so there are infinitely many classes. Only dual pairs escape, because no uniform, negation-respecting substitution makes `Xᵢ` and `Xᵢ^⊥` both tensors.

**Credit** [reading: checked by the coordinator in TS I]. The mechanism is Girard's, in TS I §4.1 (pp. 11–12):
- "A cancelling ordeal for literals consists in selecting between X and ∼X for each propositional variable; the selection is done in the same way for all 'occurrences' of each variable." Each selected occurrence `A` gets the star `⟦q_A(l·x), q_A(r·x)⟧`.
- "Any other combinations between literals (X/Y, X/X, ...) can be shown to be incorrect by an adequate switching of both sides: X and Y since they are independent, X and X since they can be both put to 'X'". This yields "the typical vicious circle", and links `X/∼X` survive.

That is P2 piece by piece: the uniform selection; a star joining the `l` and `r` sub-addresses of each selected occurrence (our fused tensor test, with our markers in the role of Girard's `l·` and `r·`); a cycle for every pair whose two leaves can both be selected; dual pairs spared.

**What is ours** is the setting and the proof: the anchored pole in place of Girard's cancellation condition, the proof in the localised model, and P2's place in Theorem P.

**Consequences.**
- Every star of a passing object holds at most two leaves, since three literals include two of one polarity.
- Every binary star is a dual pair of one atom.
- P2 never uses ray signs, so it holds verbatim in R11.

### 4.4 One-class trees on unfoldings

The instantiation unions break AtMostOnePartner: each ray of `Φ` has exactly two partners, the relocated copies of the test rays at `λ·l` and `λ·r`. For a passing object:
- the union has exactly one class, and its diagram is a finite tree, isomorphic to the one-class tree of `split_v(Φ) ⊎ G`;
- that tree uses every link once, each star of `Φ` twice (once per side) and each test star once.

So "keeps one-class trees" holds for the classes and their unfoldings, not for the union. (These facts are agent S's, and follow from L1, which the coordinator checked.) **Review 21's ruling 1** accepted this reading, on condition that the correspondence with unfolded execution be proved, saturation and multiplicity included. That condition is L1 (A.6).

### 4.5 What each ingredient contributes

The mechanism map (agent S, issuecomment-7209633895; [hand: checked]). Throughout, `Φ ∈ Des(Γ)` has variable payloads and `Γ ≠ []`.

| Constraint | Enforced by | Tests used | Needs | Does not need |
|---|---|---|---|---|
| One variable per star (L2) | any single `v` | generic | the strict pole, or finiteness | markers, uniform substitution |
| At least two leaves per star, (S1) (Lemma S) | a `v` making the leaf a `⅋` | every generated test | the strict pole: a class without `⚓` | markers, uniform substitution, H3 |
| At most two leaves, and these a dual pair (P2) | a `v` making both leaves tensors | generic | finiteness | markers, typing, the charge count |
| Star count `s = k⊗ + 1` (B4) and generalised switching correctness (Lemma D) | no instantiation: the anchored tests at `Γ` | generic, one per switching | the strict pole, and H3 in the interpretation | — |

**Correctness.** The anchored tests at `Γ` enforce *generalised* switching correctness: the star partition is a tree with every switching partition, whatever the arity of the stars. Once instantiation has made the cells binary and dual, this is ordinary MLL correctness. Correctness does not come from instantiation, and neither does the star count; instantiation selects the cells.

**(Z), `n = 2(k⊗ + 1)`, is derived.** L2, Lemma S and P2 make every star a binary dual pair, so `n = 2s`; B4 gives `s = k⊗ + 1`. Hence `δ = 0`, and `q = 0`. A second route goes through L3 at every `v` (A.6). The pole gives the star count; (Z) also needs the binarity that instantiation gives.

**Agent C's T1 is derived.** T1 says that `δ = 0`, (S1) and one acyclic test force binary cells, with duality selected by a local set (S2). PI⚓ derives each premise: (S1) is Lemma S, the acyclic test is B4, and `δ = 0` is (Z). It also derives (S2), which C had to select: that is P2.

**Duality** (review 22). *The local duality of axiom links is derived, given a negation-preserving substitution on formulas. Formula duality is presupposed.*
- At `{Xᵢ, Xᵢ^⊥}` every `v` makes exactly one of the two a tensor, because the negative occurrence receives `∘ᵢ^⊥`. So P2 never fires on a dual pair.
- The tests carry no pairing information: they are wires generated per literal. Avoiding the pair-selection obstruction requires that no negation-respecting substitution makes two of a cell's leaves tensors. Survival also requires at least one tensor leaf at every instantiation (the par obstruction), and the other hypotheses of Proposition F (one variable per star, membership of `Des`). The exact statement is §5.2's matrix condition `M_V s = 1`. So cell duality reduces to formula duality.
- In R11, where rays carry no sign, cell duality still emerges: P2 uses only the polarity of literals in the formula, through `Γ[v]`'s connectives.

### 4.6 The strict anchor changes nothing for the theorems

Review 23 made exactly one `⚓` (counted with multiplicity) the primary pole, and asked for the general preservation corollary.

**Corollary** (the coordinator's argument, written up by agent S; [hand: checked]). Theorem P, Theorem C (passing is orthogonality of the split at every `v`), Proposition F, the exact-cover theorem and composition hold verbatim under the strict pole.
- **The interpretation is unchanged.** Every orthogonality in it is computed on a union satisfying H3, with exactly one anchor-bearing star (a guardian's petiole). Under H3 a class uses each star at most once, so "contains `⚓`" means "exactly one `⚓`".
- **Necessity transfers,** since the strict pole accepts fewer unions.
- **Realisability transfers.** For `V_π` and `G ∈ 𝔗(Γ[v])`, L1 matches the classes of `U` with those of `U′ = V_{π[v]} ⊎ G`, preserving the graph and the test labels. `U′` satisfies H3 and its unique class is the whole tree, so the petiole occurs once.

Proof in A.6.

### 4.7 Ablations

Each ingredient's role is shown *relative to the rest of the setting held fixed*. This does not show that no other condition is necessary, or that nothing could replace an ingredient.

| Ingredient removed or changed | Effect | Status |
|---|---|---|
| (a) Side markers that do not unify (no markers, or unifiable ones) | Necessity unchanged; **nothing passes** on a nonempty sequent | [hand: checked; computed] |
| (b) Uniform substitution per atom that respects negation (per occurrence, or one connective at both polarities) | Necessity unchanged; **nothing passes** | [hand: checked; computed] |
| (c) H3 in the interpretation | Repeated-anchor pole: copycat guardians enter the atomic superego and nothing passes [hand: checked; computed]. **Strict pole: the copycats drop out** [hand: checked], **and the identity passes** [computed, on guardians with at most two site rays in at most two stars]. For guardians without internal links the strict atomic superego is exactly `Wu` [hand: agent]. Whether H3 is then redundant is §7 | see the entry |
| (d) Variable payloads (structured payloads allowed) | The pass set grows: the side-coupled unshared wire `[+a(U·V), −b(U·W)]` at `⊢ X, X^⊥` passes. L2 fails; Lemma S and P2 survive | [hand: checked; computed] |
| (e) Partial instantiations added to the all-compound family | Pass set unchanged | [hand: checked] |
| (e′) Single-atom steps only | **Strict pole: exactly the MLL nets** (§4.8). Repeated-anchor pole: strictly larger, MIX by fusion admitted | strict [hand: checked]; repeated-anchor [computed] |
| (f) The weak pole | MIX nets pass, and so does `[+a(x)] + [−b(y)]` at `⊢ X, X^⊥` | [hand: verified by V] |

- **Dropping H3 in the instantiation unions is necessary by construction:** with H3 imposed there, every union leaves the universe, since each object ray has two partners.
- **Realisability needs both** non-unifying side markers and a negation-respecting substitution, each with the rest fixed; necessity needs neither.
- **The repeated-anchor single-atom set** passes the nets plus "fused" designs, in which each star holds, for each atom, either no leaf or one positive and one negative leaf. They appear on every tested sequent that is provable only with MIX [computed]. A hand characterisation is **Deferred** (review 25).

### 4.8 Single-atom steps under the strict pole

**Proposition** (agent S; [hand: checked]). Let the family consist of the single-atom steps `{i ↦ ⊗}` and `{i ↦ ⅋}`, for every atom `i`. Under the strict pole its pass set is exactly the MLL nets, so MIX by fusion is excluded.
- **A star with leaves of two atoms `i ≠ j` dies** (the parity argument). Take the step that makes an `i`-leaf `λ` of the star `σ` a tensor, and a test whose petiole `τ` holds a `j`-leaf `μ` of `σ`. In any class, `σ` and `τ` occur equally often, since their `μ`-rays are each other's only partners; and `σ` occurs twice as often as the fused test star holding `λ·l` and `λ·r`. So the petiole occurs an even number of times, never exactly once.
- **Single-atom stars** fall under Proposition F's analysis for the stepped atom: with both values, each star has exactly one positive and one negative leaf, hence is a dual pair, and Lemma D gives a net.
- So under this pole single-atom steps separate the atoms even without typing [computed on 13 sequents, five of them provable only with MIX].

The anchor's multiplicity therefore carries information: under single-atom steps it separates what the two poles admit. Single-atom steps are a different family of operations, not an instance of the extremal problem of §5.3.

---

## 5. Exact covers and generalised calculi

Theorem P uses every all-compound instantiation. This section asks what a single instantiation selects, and what an arbitrary family selects. The answer is a family of calculi, of which MLL is one.

### 5.1 One instantiation: Proposition F

**Proposition F** (agent S, issuecomment-7210638619; [hand: checked]). Let `Γ ≠ []`, let `Φ` be a variable object and `v` an all-compound instantiation. Then `Φ` passes at `v` (it lies in `Des(Γ)`, and every union `Φ ⊎ π_v(G)` with `G ∈ 𝔗(Γ[v])` satisfies the pole) exactly when:
1. `Φ ∈ Des(Γ)`;
2. every star of `Φ` carries one variable;
3. every star of `Φ` has exactly one leaf that `v` makes a tensor.

It holds under the strict and the repeated-anchor poles, with typed and with untyped atomic tests.

**The three obstructions** (A.7):
- **two variables in a star:** L2;
- **two tensor leaves in a star:** P2, a cycle or a double edge;
- **no tensor leaf in a star (the par obstruction):** choose the test whose pruned premise is on side `r` at every leaf of the star. The star's `r`-copy and those one-ray stars then close into a component without the petiole.

**Conversely,** for each switching of `Γ[v]`, the tree at `Γ` is split star by star, each half joined to the block of the star's unique tensor leaf, with the pruned one-ray stars as pendants. The result is a tree using each test star once, and L1 carries it to the union.

[computed] 21 sequents (up to 4 leaves, 1–3 atoms), every pair (`Φ ∈ Des`, `v`), typed and untyped, both poles: 0 mismatches.

### 5.2 Families: the exact-cover theorem

**Supports.** For a family `V` of all-compound instantiations and a literal `λ`, let `T_λ = {v ∈ V : v makes λ a tensor}`. Since every `v` respects negation, `T_{Xᵢ^⊥} = V ∖ T_{Xᵢ}`.

**The criterion.** By Proposition F at each `v ∈ V`, a star survives `V` exactly when every `v ∈ V` lies in exactly one support `T_λ`, for `λ` ranging over the star's leaves with multiplicity. That is, **its literals' supports form an exact cover of `V`, counted as a multiset.**

**Matrix form** (review 25). Index the `2k` literals of `k` atoms, and let `M_V` be the `V × 2k` matrix with `M_{v,λ} = 1` when `v` makes `λ` a tensor and 0 otherwise. Let `s ∈ ℕ^{2k}` be a star's vector of literal multiplicities. The star survives `V` exactly when `M_V s = 1`, the all-ones vector. So the **admissible cell signatures** are

  𝒜_V = {s ∈ ℕ^{2k} : M_V s = 1}.

Proposition F's other two conditions (membership of `Des`, one variable per star) still apply.

**The exact-cover theorem** (agent S, from the coordinator's sketch; [hand: checked]). Say that `V` *suffices* when every object passing `V`, on every sequent over its atoms, is an MLL net.
- **Untyped atomic tests.** `V` suffices exactly when
  - (i) every atom takes both values in `V`, and
  - (ii) every exact cover of `V` by literal supports is a dual pair `{Xᵢ, Xᵢ^⊥}`.

  The necessity witnesses are the one-star objects `[λ₁(x), …, λ_k(x)]` on `⊢ λ₁, …, λ_k`, one for each non-dual exact cover. They pass under the strict pole, and are not nets.
- **Typed atomic tests (interpretation I).** `V` suffices exactly when every atom takes both values. So two instantiations, such as all-`⊗` and all-`⅋`, suffice uniformly, and two is the minimum. A single sequent can need fewer: `⊢ X, X^⊥` needs one.

Proofs in A.8. [computed] 6 untyped families of up to 4 atoms: 0 mismatches.

**MLL as a case.** Binary dual pairs are exact covers of every family, since each `v` makes exactly one of `Xᵢ` and `Xᵢ^⊥` a tensor. So in matrix form, with untyped atomic tests: **`V` suffices exactly when 𝒜_V consists exactly of the binary dual pairs.** Typed atomic tests restrict `Des` further, which is why two instantiations suffice there. For a nonempty `V`, condition (i) is contained in (ii): if atom `i` is constant on `V`, one of its literals has support `V`, and its singleton is a non-dual exact cover [hand: this report; checked by the coordinator].

**Where the typing lives.** In both versions the objects are untyped: every site ray carries a variable. The typing that the two-instantiation result uses is in the tests, the atomic superegos `Wu` and `Wg`, whose payloads carry the atom's index. Typing at `Γ` already kills every pair across atoms and every positive pair; what remains for instantiation is within one atom.

### 5.3 How many instantiations are needed

Write `m(k)` for the least size of a family that suffices for `k` untyped atoms.

**Bounds** (review 24; [hand: checked; confirmed by agent S]).
- **Lower bound:** `m(k) ≥ 1 + ⌈log₂(k + 1)⌉`. Different atoms need different nontrivial complementary pairs of subsets of `V`, and there are `2^{m−1} − 1` such pairs.
- **The binary-code construction:** `m(k) ≤ 2 + ⌈log₂ k⌉`. Take all-`⊗` first and all-`⅋` last, with rows in between that give the atoms distinct codes. Every positive support contains the first row and every negative support the last, so an exact cover has exactly one positive and one negative literal, and distinct codes make them a dual pair.
- So the bounds differ by at most one, and coincide when `k` is a power of two.

**The exact value, through an extremal function** (review 24's reduction; both directions checked by the coordinator and by agent S). Fix `v₀ ∈ V`. For each atom, let `A_i` be the support of whichever of its literals misses `v₀`. Then `V` suffices exactly when the `A_i` are distinct, nonempty subsets of `V ∖ {v₀}` and no `A_i` is a disjoint union of two or more others. Hence

  m(k) = 1 + min{n : f(n) ≥ k},

where `f(n)` is the largest size of a family of distinct nonempty subsets of an `n`-set in which no member is a disjoint union of two or more others.

**Values.**
- `f(1), …, f(4) = 1, 2, 4, 10` [computed: two independent brute forces; short hand proofs in A.8, this report, checked by the coordinator]. The ten-set family is the 2- and 3-element subsets of a 4-set.
- `f(5) = 20` [hand: agent S; checked] (A.8).
- `f(6) ≥ 41` (the 3- to 5-element subsets of a 6-set).

| k | 1 | 2 | 3–4 | 5–10 | 11–20 | 21–41 |
|---|---|---|---|---|---|---|
| m(k) | 2 | 3 | 4 | 5 | 6 | 7 |

Within the table, the lower bound is not attained at `k = 3`, `5–7`, `11–15` and `21–31`, and is attained at every other `k ≤ 41` [hand: this report, checked by the coordinator; review 24's record listed only `k = 3` and `11–15`, and is now corrected in place]. All subsets with sizes from `t` to `2t − 1` form a valid family; with `t ≈ n/3` this gives `f(n)/2ⁿ → 1`, so the lower bound is exact for all but a vanishing fraction of `k` [hand: the coordinator's; confirmed by agent S].

**Literature** [reading: agent S read pp. 1–2 of the preprint]. P. Frankl and A. Kupavskii, *Partition-free families of sets*, arXiv:1706.00215 (2017).
- **Their condition:** a family is partition-free when no member is the disjoint union of two others.
- **Kleitman's theorem, as they state it:** for `n = 3m + 1` the maximum is `Σ_{t=m+1}^{2m+1} C(n, t)`. Their reference is D. J. Kleitman, J. Combin. Theory 5 (1968) 235–237, which none of us has read.
- **Their Theorem 2** extends the bound to `n = 3m` and `n = 3m + 2` for `m ≥ 6`.
- **How it applies.** Our condition forbids two *or more* parts, so it is stronger, and `f(n)` is at most their maximum. Their extremal family (sizes `m + 1` to `2m + 1`) also meets our condition. So `f(n)` equals their maximum wherever that is known; for example `f(7) = 91`.
- **Not covered by the cited theorems:** `n = 6, 8, 9, 11, 12, 14, 15, 17`. We have not surveyed the later literature, so we do not claim that these cases are open.
- **No novelty is claimed** for the extremal problem. It is a stronger-condition variant of the Erdős–Kleitman partition-free problem. The investigation was closed in review 25.

**What the count measures.** It counts substitution assignments, not stellar tests. The trade-off it shows is between the atomic interpretation of the tests and the number of instantiations: two with typed atomic tests, against `1 + ⌈log₂(k + 1)⌉` or one more without.

### 5.4 Generalised calculi

**Theorem** (the coordinator's sketch in review 25's record, confirmed by agent S in issuecomment-7211740014, §7; closure [hand: agent S's check of the coordinator's sketch]). Let `V` be a **nonempty** family of all-compound instantiations, with untyped atomic tests. Then the passing objects `Pass_V` are closed under cut and execution, and they form a `∗`-polycategory of **generalised nets**:
- **objects:** formulas; **arrows** of `⊢ Γ`: the objects of `Pass_V(⊢ Γ)`, up to renaming and padding;
- **cells:** each star carries one variable, and its literal multiset is an exact cover of `V`, that is, its signature lies in 𝒜_V;
- **correctness:** the cell partition is switching correct (generalised, any arity);
- **composition:** the regime's own execution of a cut;
- **identities:** the η-wirings, whose binary dual cells exactly cover every `V`.

It contains the MLL nets, and equals them exactly when `V` suffices, that is, when 𝒜_V is exactly the binary dual pairs.

**The laws.** Review 26 asked for associativity, interchange, relocation and the identity laws to be stated explicitly, not only closure. A.11 proves each from the execution and path-composition facts [hand: this report; checked by the coordinator]. In outline:
- **Execution is block fusion.** In a cut union, the graph of cells and atomic cuts is a forest (Lemma K, for any arity). Each component gives exactly one class, whose residual is one star with one variable, holding the component's uncut leaves. Its signature is an exact cover, since `t_v = c − (c − 1) = 1` for `c` cells joined by `c − 1` cuts.
- **Associativity and interchange:** both bracketings of two cuts give the components of one graph, the cells of all three operands joined by both sets of wires.
- **Relocation:** the conditions defining `Pass_V` and the component construction are invariant under renaming leaves.
- **Identity laws:** cutting with an η-wiring replaces each cut leaf by its partner through a binary cell, which relocates the other operand.

**Why `V` must be nonempty.** With `V = ∅` there is no instantiation test, so the passing objects are all the variable designs of `Des(Γ)`. Their stars may carry several variables, since L2 needs some `v`. And the count `t_v = 1`, which keeps every fused cell nonempty, is vacuous: for instance `[+λ(x)]` on `⊢ X` and `[−λ(y)]` on `⊢ X^⊥` would both pass, and their cut would leave a closed component on the empty sequent [hand: this report; checked by the coordinator].

**Examples** [hand: this report, checked by the coordinator; immediate from the definitions].
- `V = {all-⊗}`: a cell is any multiset with exactly one positive literal, and any negative literals, of any atoms.
- `V = {all-⊗, all-⅋}`: a cell has exactly one positive and one negative leaf, of any atoms: binary cells that ignore the atoms. More generally, in any two-instantiation family where two atoms both take both values, their columns are equal or complementary, which admits a non-dual binary cell; so two atoms need three instantiations (review 23).
- Review 23's family `{⊗⊗, ⊗⅋, ⅋⅋}` on two atoms suffices: its cells are exactly the binary dual pairs [computed: the pass set is the nets on 11 sequents, under both poles].

**Reading.** Restricting the family of instantiations changes the admissible cells. Each family determines its own calculus, and the logic selected depends on how polymorphism is realised. That connects D2's selection back to D1's generalised axioms (§3.5).

---

## 6. Composition and closed interpretations

### 6.1 Composition is MLL cut elimination

**Theorem** (agent S, issuecomment-7210000101, §1; [hand + classical: MLL cut elimination; checked]). In PI⚓, cut `V_π ∈ Pass(⊢ Γ, A)` against `V_ρ ∈ Pass(⊢ A^⊥, Δ)`, with links across the identified leaves of `A` and `A^⊥`, and execute.
- **Paths, not cycles.** By agent M's path lemma, the dependency graph is a disjoint union of paths and cycles of binary stars. A cycle would be a vicious circle of axioms and atomic cuts, which a correct cut net cannot contain.
- **One class per path.** Each path is a solvable tree with one variable per star, so it gives one class. Its residual is the binary star at the path's two uncut ends: path composition, which is MLL cut elimination on linkings.
- **The composite passes.** It is `V_σ` for the cut-free normal form `σ`, so it passes by Theorem P. Padding accumulates, hence "up to padding".

**So PI⚓'s pass sets form the `∗`-polycategory of cut-free MLL proof nets,** up to padding and renaming, with the η-wirings as identities. Composition is the regime's own execution.
- Identities: the η-wirings pass, and cutting with one relocates.
- Associativity and interchange follow from path composition.
- An empty composite would need passing objects at `⊢ A` and `⊢ A^⊥`. That is impossible, because MLL is consistent.
- Review 23 accepted composition as a hand result with its classical dependencies, subject to the strict-anchor corollary, which holds (§4.6). It holds in I_cl unconditionally (§6.2).

Proof in A.10. The generalised calculi of §5.4 extend it.

### 6.2 The closed interpretation passes the same objects

**Theorem** (agent S, issuecomment-7210890680 and issuecomment-7211740014, §6). **`Pass_cl = Pass_I` = the MLL nets,** under the strict and the repeated-anchor poles.

**Status.** Established [hand]. The coordinator checked (S4), the partition duality, and (S7), the payloads, which agent S asked to be checked above all; review 25 accepted the result as a checked hand result and asked for the complete arguments in the permanent record. A.12 gives them.

**Necessity, `Pass_cl ⊆` MLL nets** [hand: checked]. L2, Lemma S, P2, B4 and Lemma D use only generic generated tests, and these lie in the closure by the gluing lemma.

**Soundness, every MLL net passes against the closure.**
- **(S1) Balance.** Every closure guardian holds each leaf exactly once, with no internal links.
- **(S3)** The star partition of every closure guardian of `C` lies in `Sw(C^⊥)^⊥`.
- **(S4) The partition duality `Sw(F^⊥)^⊥ ⊆ Sw(F)^⊥⊥`.** Read both partitions as generalised axiom structures, cut them together, and reduce with **Lemma K**, which preserves acyclic connectedness for axiom cells of any arity. With the easy half, `Sw(F^⊥)^⊥ = Sw(F)^⊥⊥`.
- **(S5) The product lemma:** `(∏ S_j)^⊥ = (∏ S_j^⊥⊥)^⊥`. So the sequent tests' partitions lie in a set that every linking in `Sw(Γ)^⊥` is orthogonal to.
- **(S6)** A cut-free net's linking lies in `Sw(Γ)^⊥` (Danos–Regnier), so it is orthogonal to every closure test partition.
- **(S7) Payloads.** Typed dual tests force the guardian's payloads to be jointly typeable, with distinct variables at negative leaves. The net's equations then form a triangular system, which a tree cannot make cyclic.
- **(S8)** The union satisfies H3 and its tree uses each star once, so `⚓` occurs once.
- **(S9)** Instantiation is handled by L1, which needs (S1).

**Credit.** The duality (S4) is the classical Danos–Regnier duality, `O_C = O_{C^⊥}^⊥` for organisations, and is credited to the Danos–Regnier line. It was reproved by hand because the source cited for it presupposes it [reading: agent S read Acclavio–Maieli in full]:
- Acclavio and Maieli (CSL 2020, LIPIcs 152, 6:1–6:16) state `O_F = ⌊𝒫•_F⌋^⊥` (Prop. 46, credited to Danos–Regnier 1989), and for the duality cite Maieli 2019 on p. 6:15.
- Their sequential connectives (Def 26) assume `P ⊥ Q` from the start. For the pair `(O_F, O_{F^⊥})`, that assumption is exactly the inclusion needed.
- Maieli 2019 and Danos–Regnier 1989 were not read.

What is new here is only that our closure's test partitions fall under the duality.

**Two precisions from writing out the proof** [hand: this report; checked by the coordinator] (A.12).
- **Soundness does not need agent S's (S2)**, the recursion that describes the closure's star partitions exactly. It needs only (S1), the upper bound in (S3), and (S4)–(S9). The exact description `GP(F) = Sw(F)^⊥⊥` is a by-product, and A.12 proves it from (S4).
- **The payload step needs every leaf to be linked** in the union of a closure guardian with a typed test. A.12 proves this (Lemma L): when the two star partitions form a tree, an unlinked leaf would leave a site ray in the residual.

[computed] With 0 failures: the duality on all 1,619 formula shapes of up to 6 leaves; `GP = Sw^⊥⊥` on all 275 shapes of up to 5 leaves; the product lemma on all 137 pairs of up to 5 leaves in total.

---

## 7. The interaction discipline H3

### 7.1 The question

H3 (a ray has at most one partner) is an interaction discipline imposed on the universe. PI⚓ keeps it in the interpretation and drops it in the instantiation unions. Review 25 asked a last question: can the strict anchored pole replace H3? H3 is dropped from every orthogonality (the atomic superegos, Def 8, `Des(Γ)` and `Des(Γ[v])`), with the strict pole, variable payloads and the library's stars kept. Three outcomes were to count as results:

| Outcome | Meaning |
|---|---|
| (A) Every test of the interpretation, and every design against its tests, satisfies H3 | H3 is recovered by observation |
| (B) Some tests violate H3, but the pass sets are unchanged | H3 is unnecessary for logical selection |
| (C) Extra tests or designs change the pass sets | H3 remains a substantive assumption |

**The outcome** (agent S, issuecomment-7211740014):

| Regime | Outcome | Status |
|---|---|---|
| R11, generated interpretation I | **(A)**, for the formula interpretation, as reported | the test half [hand: argument checked]; the design half rests on D3, so reported, with an incomplete proof record (A.13); [computed] |
| R01, generated interpretation I | **Not (A)** [hand: checked; computed]. **(B) on polarised designs,** as reported, with an incomplete proof record (D1, D2, neutrality at negative leaves). Whether any design with internal links passes instantiation is **Open** | parts as below; Open |
| I_cl, R01 and R11 | **Open** | — |

### 7.2 Three tools [hand: checked]

- **Tree lemma.** Under either pole, the unique class is a finite tree, with no loops and no parallel edges: a cycle gives infinitely many classes (`not_finiteClasses_of_onCycle` [Lean main], which needs no H3).
- **Root-block lemma.** The tests of one switching differ only in which formula keeps `⚓`, and `⚓` never links, so they have the same classes. Hence each formula's root block occurs exactly once in the unique class.
- **Free correctness.** Against generic tests, a variable design's equations are all between variables, so every saturated diagram is correct.

### 7.3 R01: two escapes, and polarised designs

**Atoms: Theorem A1** [hand: agent S; argument checked]. Under the strict pole without H3, a guardian `J` at a positive leaf lies in `gen^⊥` exactly when `J` is a wire `[−λ(u), ⚓]` with `u` unifying with `i·Y`, plus stars that lie in no class of the four relevant unions: **dead stars**. The proof cuts an internal link and recloses it with a fresh generator, which always produces a second class (A.13).

**Dead stars exist** [hand: checked]. Take the wire plus `γ = [+λ(l·V), −λ(V)]`.
- `γ`'s positive ray can link only to negative rays of copies of `γ`. In a finite diagram those links form a permutation of the `γ`-copies, and around each cycle `V = l·V` fails the occurs check. So `γ` never enters a class.
- Yet the generator's ray has two partners, so the union violates H3.
- Observation cannot see such garbage. So outcome (A) fails in the literal sense.

**Neutrality** [hand: agent S]. Against polarised objects, the garbage lies in no class of any generated test or instantiation union, so a test with garbage behaves exactly like the clean test. A *polarised* design is one whose rays at each leaf carry only that leaf's member sign; every net is polarised.

**Designs.**
- **Lemma D1, no absent blocks** [hand: agent S; outline checked only, not every step of its Farkas argument].
- **Lemma D2, no absent stars** [hand: agent S].
- **Theorem D3** [hand: agent S; checked given D1–D2; a reported result with an incomplete proof record: its (⇒) direction needs D1 and D2, whose proofs are recorded in outline, and its (⇐) direction needs neutrality, whose case at negative leaves is not treated (A.13)]. A polarised design lies in `Des` without H3 exactly when it lies in `Des` with H3. Each leaf lies in a root block for some switching; there its block occurs exactly once, so exactly one star holds it, once.

**Internal links enter `Des`** [computed; checked by the coordinator by hand]. On `⊢ X⊗Y, X^⊥, Y^⊥`, take `D_int = {[+x(v)], [−x(w), +y(w), −x̄(w), −ȳ(w)]}`, whose second star carries the test sign at `x`. (The records call it D1.)
- It lies in the untyped `Des` under both poles.
- Its unique class is a six-vertex tree in which `[+x]` occurs twice, one copy absorbed by the internal link. `⚓` still occurs once.
- So B4 fails once internal links are allowed.

**Pass.**
- On polarised designs, `Pass` without H3 equals `Pass` with H3: the MLL nets. L1, Theorem P, Proposition F and composition hold verbatim there. This is outcome (B) on polarised designs, as reported: it rests on D3, so its proof record is incomplete.
- Every design with internal links that the searches found fails some instantiation [computed]. For example `D_int` passes at `⊗⊗` and `⊗⅋` and fails at `⅋⊗` and `⅋⅋`.
- **Open:** whether any design with internal links passes every instantiation. Heuristically each one simulates a B4-shaped design of fused clusters, and the clusters found are never nets.

### 7.4 R11: H3 recovered by the formula interpretation

**Result** [hand: agent S; argument checked; computed. The test half, gen^⊥ = Wu and gen^⊥⊥ = Wg, is complete. The design half uses D3, so it is a reported result with an incomplete proof record (A.13)]. Roles allow only cross-links, so no object can link to itself. That rules out internal links and self-linking garbage. So `gen^⊥ = Wu` and `gen^⊥⊥ = Wg` exactly; the generated tests satisfy Lemma B; and every design is effectively polarised, so D3 gives B4. Hence every test of the interpretation, and every design against its tests, satisfies H3. The R01 garbage guardian and `D_int` both fail under roles [computed].

**What this does and does not show** (review 26, §3).
- **It concerns the formula interpretation:** the atomic superegos, Def 8 and `Des`. The instantiation unions permit reuse by design, and are not affected.
- **It is relative.** R11 recovers H3 relative to a substrate that already forbids internal links: role-assigned polarity. It does not derive linearity from the anchor alone.
- **R01 stays primary for instantiation, and R11 is complementary.** No unification of the two is attempted.
- R11 pays for this with separation at atoms (§2.5).

**I_cl.** Open in both regimes. In R11 the route looks clear, by D3 with the gluing lemma, but it has not been checked.

### 7.5 What the strict anchor counts [derived]

- It counts uses of the anchor-bearing star, so it polices how often a leaf is held: a partner holding a leaf twice would need two copies of the petiole, hence two `⚓`.
- It does not police an object's interaction with itself. Intrinsic polarity allows internal links and inert garbage, so in R01 H3 is recovered at best on polarised designs, and that is a reported result (§7.3).
- On this question R11 behaves better than R01, the regime that review 21 preferred for P_inst.

---

## 8. What is derived and what is presupposed

Review 26 asked for three levels: the identity of objects, the objects themselves, and their composition. At each level this section says what is derived, from which conditions, and what is presupposed.

### 8.1 Identity: M2.9

- **Derived.** On the sign-tested sector of R00, which objects are equal: `~E` is exactly what the model's own tests can distinguish [Lean research]. Variable names and padding are invisible to observation; the star partition and the class partition are visible.
- **Relative to:**
  - the sector (sign-tested members of a nonempty apart placement);
  - the quantification: every test of the universe 𝒰ᵒ_L, not only generated tests, and acceptance by failure in one case;
  - static saturation, which fixes the sector itself (§2.7);
  - H3, which defines the universe.
- **Not derived:** whether generated tests alone would see the groupings of the linear sector. In R01 the coordinator's sketch says they would not [hypothesis].

### 8.2 Objects: Theorem P and Proposition F

- **Derived, in PI⚓** (the mechanism map, §4.5):
  - one variable per star (L2), at least two leaves (Lemma S), at most two leaves and these a dual pair (P2): **from instantiation**;
  - the star count and generalised switching correctness: **from the anchored observation at `Γ`**, with no instantiation; with binary cells this is MLL correctness;
  - (Z) and zero charge: from both together;
  - the local duality of axiom links: from polymorphic interaction, *given a negation-preserving substitution on formulas*.
- **For a family `V`,** the admissible cells are 𝒜_V; which logic is selected depends on how polymorphism is realised (§5).

### 8.3 Composition: execution

- **Derived.** Composition is the regime's own execution, and the passing objects are closed under it: in PI⚓ it is MLL cut elimination (§6.1), and for every nonempty family it is block fusion of generalised nets (§5.4). It is not specified independently and then compared, as in the multiplicative phase; it is computed by the interaction and then shown to agree with cut elimination.
- **Relative to** the classical theory of MLL cut elimination (path composition of linkings), and to Lemma K for generalised cells.

### 8.4 The assumptions that keep identifiable roles

These are presupposed. Each has a role that the ablations or the proofs identify.

| Assumption | Role | Evidence |
|---|---|---|
| **Formula negation:** `Xᵢ^⊥` receives `∘ᵢ^⊥` under instantiation | the source of cell duality | P2 never fires on a dual pair because of it (§4.5) |
| **The substitution discipline:** uniform per atom, respecting negation, all atoms at once | spares the dual pairs; separates the atoms | ablation (b): nothing passes per occurrence; single-atom steps differ by pole (§4.7–§4.8) |
| **The pole:** exactly one class, exactly one `⚓`, no residual site ray | (S1), one variable per star, the star count and correctness | Lemma S, L2 and Lemma G use it; the weak pole admits MIX nets (ablation (f)); the anchor's multiplicity matters under single-atom steps |
| **The payload language:** variable payloads in objects; ground, distinct side markers; index-typed atomic tests | keeps the two copies of each star apart; one variable per star; where typing lives | ablation (a): nothing passes without non-unifying markers; ablation (d): structured payloads enlarge the pass set; §5.2 |
| **The library's stars,** not Girard's Déf. 1 | makes wires with variable payloads stars | with a ground `⚓`, Déf. 1 would forbid them (§2.8) |
| H3 in the interpretation | balance of the tests | ablation (c) under the repeated-anchor pole; under the strict pole see §7 |
| Static saturation | the classes themselves | §2.7 |
| `Γ ≠ []` | the count and B4 | at `Γ = []` there are no tests |

Agent S's list of assumptions (issuecomment-7210000101, §4) has nine items: the polarity of literals in the formula; uniform substitution per atom; instantiation of all atoms at once; the anchor and the strict pole; H3 in the interpretation; side markers that do not unify; variable payloads; interpretation I's superegos (fusion and the pruned premise); the library's stars. The table groups them by role.

**Emergence, read carefully.** The tests carry no pairing information: they are wires generated per literal. Avoiding the pair-selection obstruction requires that no negation-respecting substitution makes two of a cell's leaves tensors. Survival also requires at least one tensor leaf at every instantiation (the par obstruction), and the other hypotheses of Proposition F (one variable per star, membership of `Des`). The exact statement is §5.2's matrix condition `M_V s = 1`. So the derivation *explains* binarity and cell duality relative to the stated assumptions; it does not derive formula duality, which it presupposes. Uniform substitution per atom is source-backed: TS I's cancelling ordeals choose "in the same way for all 'occurrences' of each variable" (§4.1, p. 11) [reading: checked by the coordinator].

---

## 9. Limitations and open questions

### 9.1 What is not in Lean

- **None of D2 is formalised:** Theorem P, Proposition F, the exact covers, composition, I_cl and H3 are hand results.
- **The forgetful map** is a hand result; only its well-definedness (`pairPart_presentationEquivalent`), the first step of the image inclusion (`linMember_pairing_forest`) and the fibre criterion (`linMember_iff_forest_count`) are in Lean.
- **The probe's limitations,** kept with its promotion (review 26):
  - static composition closure still takes `hMGU` in the probe;
  - the full image theorem over MLL+MIX nets depends on hand arguments (the step through T3, and ⊇);
  - the forgetful map's compositional correspondence is not formalised.
- No large formalisation package is to be created to remove them.

### 9.2 Decisions of review 26

| Item | Ruling |
|---|---|
| Foundational phase | Complete |
| M2.9 and the probe's core | Promotion into the experimental library, with the limitations above: #446, merged as 0525104 |
| Euler lemmas for two partitions | A separate generic library PR: #445, merged as b57e927 |
| Partition duality and Lemma K | The complete proof is preserved (A.12); formalisation deferred |
| New D2 formalisation (Proposition F, Theorem P, exact covers, H3) | Deferred; they stay in the research record |
| The forgetful map | Preserved as a hand result |
| Evidence branch | Approved and pushed (Appendix C) |
| Remaining secondary research | Deferred; no new research agents until the next direction is decided |

### 9.3 Open

- whether R01 designs with internal links ever pass instantiation (§7.3);
- H3 in I_cl, in both regimes (§7.4);
- whether R01's generated tests are blind to the linear sector's groupings [hypothesis] (§3.4);
- H-corr: the R11 designs are R00's admissible members with signs erased [hypothesis] (§2.5); with it, closure under cut and the general unit law in R11;
- two-sorted coherence of duality for compound formulas in R11 and R11° (§2.5);
- dead stars in `gen^⊥⊥` (§7.3);
- complete proof records for Lemmas D1 and D2, and neutrality at negative leaves, on which D3 and the H3 results of §7.3–7.4 rest (A.13);
- a reconstruction of C2's case (β) (A.3).
- self-duality up to automorphisms other than those refuted by Theorem A (§2.5);
- M2.4 under maximal-correct saturation, beyond `L`'s own placement (A.2);
- the extremal values `f(n)` for `n = 6, 8, 9, 11, 12, 14, 15, 17`, which the cited theorems do not cover; the investigation is closed, and we have not surveyed the later literature (§5.3).

### 9.4 Deferred

- P_basis beyond PB-H3 (§1.3); the candidate mechanisms listed there are the current analysis, not a proved exhaustive list;
- the repeated-anchor single-atom characterisation (§4.7);
- structured payloads, a limitation of Theorem P (§4.7, ablation (d)).

### 9.5 Questions worth carrying forward

In the coordinator's order of interest:
1. whether R01 designs with internal links can pass;
2. H3 in I_cl, where the route in R11 looks clear;
3. R01's observational blindness to groupings, which would settle how D1's extra structure behaves under the anchored pole;
4. P_basis beyond its refuted class.

---

## Appendix A. Hand proofs and proof records

Each proof carries the status of the result as recorded. Where a record only sketched a step, the step is written out here and labelled **[hand: this report; checked by the coordinator]**. Where a step could not be completed from the records, it is marked **[gap]**, with what is missing.

### A.0 Standing facts

**Graph facts.** All graphs are finite multigraphs. `c` is the number of components and `β₁ = E − V + c` the cycle rank; a tree has `c = 1` and `β₁ = 0`, equivalently `V = E + 1` and connected.
- **(G1) Contracting a forest** (a set of edges with no cycle) preserves `c` and `β₁`.
- **(G2) Gluing:** two trees that share exactly one vertex form a tree. A tree and a new vertex joined to it by one edge form a tree.
- **(G3) Removing a vertex of degree `d`** from a tree leaves exactly `d` components, each containing exactly one former neighbour.
- **(G4) Immersions:** a locally injective homomorphism from a connected graph to a tree is injective, and its image is a subtree. A cycle would map to a closed walk without backtracking, which a tree does not have; two vertices with one image would be joined by a path mapping to such a walk.

**Lemma A (components under H3)** [hand: verified by V; the core is backed by `RawConstellation.AtMostOnePartner.classes_components_of_linksSolvedBySubstitutions` [Lean main]].
*Statement.* Let `U` satisfy H3, and let `K` be a component of its dependency graph.
1. If `K` is acyclic, then `K` gives exactly one class when its equations are solvable, and none otherwise.
2. If a correct saturated diagram has an edge on a cycle, `U` has infinitely many classes.

*Proof.*
1. Under H3 each ray has at most one partner, and in a ray-injective diagram each port carries at most one edge. So the edges at a vertex map to pairwise distinct links: the diagram is locally injective. By (G4) every diagram over an acyclic `K` is a subtree of `K`, embedded once. If the subtree misses a neighbour of one of its stars, the ray of that star joining it to the neighbour is a free port with a partner, so the subtree is not saturated. Hence the only saturated diagram over `K` is `K` itself, and it is a class exactly when its equations are solvable.
2. This is `RawConstellation.not_finiteClasses_of_onCycle` [Lean main], which needs no H3. A loop and a parallel edge lie on cycles. ∎

**Lemma L (balanced unions over a tree)** [hand: this report; checked by the coordinator]. It is used in A.12.
*Statement.* Let `G` and `H` each hold every leaf of a location exactly once, with no internal links, and suppose `G(P_G, P_H)` is a tree, where `P_G` and `P_H` are their star partitions. If `G⁻ ⊥ H` under an anchored pole, then every leaf is linked: the dependency graph is the whole tree `G(P_G, P_H)`, the unique class uses every star once, and the whole system of equations is solvable.

*Proof.*
- The only possible links are, at each leaf, between `G`'s ray and `H`'s ray, and only when their payloads unify: there are no internal links, and distinct leaves are distinct sites. So the dependency graph is `G(P_G, P_H)` minus the edges of the unlinked leaves: a forest. H3 holds.
- By Lemma A, the unique class is a whole component `K`, the one containing the anchor-bearing star, and its equations are solvable.
- Suppose `K` misses a vertex. The tree `G(P_G, P_H)` is connected, so some edge of the tree has exactly one end in `K`, and that edge's leaf is unlinked. Its ray at the end in `K` has no partner, so it is a free site ray of the class and lies in the residual. The pole forbids that.
- So `K` contains every vertex. An unlinked leaf with both ends in `K` would close a cycle in the tree with the path in `K` between them. So no leaf is unlinked. ∎

### A.1 Milestone 1: the invariant κ, T1, T3 and Theorem A

**The invariant and T1** (agent C) [hand: checked]. Let `P` partition the `n` leaves of a nonempty, cut-free, unit-free sequent with `k⊗` tensors, and let `Q` be any switching or witness partition.
- `Q` has `n − k⊗` blocks: each `⊗` clause merges two blocks, each `⅋` clause none.
- By Euler's formula for `G(P, Q)` (`V = |P| + n − k⊗`, `E = n`), `c − β₁ = V − E = |P| − k⊗ =: κ`, the same for every test.
- With excess `E(P) = n − 2|P|`, `δ = n − 2(k⊗ + 1) = E(P) + 2(κ − 1)`.
- **T1.** Under (S1), `E(P) ≥ 0`. If `δ = 0` and `G(P, Q)` is acyclic for one `Q`, then `c = κ ≥ 1`, so `0 = E(P) + 2(κ − 1)` forces `E(P) = 0` and `κ = 1`: every cell has exactly two leaves, and every acyclic test is a tree. ∎

**T3: switchings and witness partitions agree for acyclic poles** (agent C) [hand: checked; computed to 7 leaves].
*Statement.* `G(P, Q)` is acyclic for every `Q ∈ Sw(Γ)` exactly when it is acyclic for every `Q ∈ W(Γ)`. By the invariant, the same holds for trees.

*Proof.*
- **(⇐)** `Sw ⊆ W`.
- **(⇒)** By induction on `μ(Γ)`, the sum over the `⅋` nodes of their numbers of proper `⊗` ancestors.
- **Base, `μ = 0`.** Every formula is a `⅋`-tree over `⊗`-trees of atoms. Both families give one block per `⊗`-tree of atoms, with unions at the `⅋` nodes, so `Sw = W`.
- **Step.** Take a `⅋` node with a `⊗` ancestor, and let `t` be its nearest `⊗` ancestor. The child of `t` on that path is a `⅋`, so `Γ` contains `t = (A⅋B)⊗C`; the mirror case is the same. Set `Γ₁ = Γ[t := (A⊗C)⅋B]` and `Γ₂ = Γ[t := A⅋(B⊗C)]`. They have the same leaves, `n` and `k⊗`.
  - **(i) The measure drops:** `μ(Γ₁) = μ(Γ) − 1 − #⅋(B)` and `μ(Γ₂) = μ(Γ) − 1 − #⅋(A)`.
  - **(ii) `W(Γ) = W(Γ₁) ∪ W(Γ₂)`.** At `t`, `W` fuses a block `x` of `R_A ∪ R_B` with a block `y` of `R_C`. If `x` lies in `R_A`, the result is a witness partition at `(A⊗C)⅋B`; if in `R_B`, at `A⅋(B⊗C)`. Conversely every witness partition at the rewritten occurrences arises this way. Above `t`, `W` acts member by member.
  - **(iii) Sw-acyclicity passes from `Γ` to `Γ₁`** (for `Γ₂`, exchange `A` and `B`). Fix a switching `σ₁` of `Γ₁`, and let `σ_L`, `σ_R` be the switchings of `Γ` that agree with `σ₁` elsewhere and choose `A`, respectively `B`, at the `⅋`. Let `X_A`, `B₀`, `X_C` be the root blocks of `A`, `B`, `C`, and `U` the outside leaves that the context joins to `t`'s position. Let `R₀` keep `X_A`, `B₀`, `X_C` and `U` separate. Then `Q_L = R₀` with `{X_A, X_C, U}` merged, `Q_R = R₀` with `{B₀, X_C, U}` merged, and `Q₁` is either `Q_L` or `R₀` with `X_A ~ X_C` and `B₀ ~ U` merged. In `G₀ = G(P, R₀)`, identifying two vertices adds a cycle exactly when they lie in one component. `Q_L` acyclic makes `[X_A]`, `[X_C]`, `[U]` pairwise distinct; `Q_R` acyclic makes `[B₀]`, `[X_C]`, `[U]` pairwise distinct. In `Q₁`, `X_A ~ X_C` merges two components; then `B₀ ~ U` closes a cycle only if `[B₀] = [U]`, which `Q_R` excludes, or if both lie in `{[X_A], [X_C]}`, which `Q_L` excludes since `[U]` lies in neither.
  - **(iv)** Combine (ii) and (iii) with the induction hypothesis. ∎

For the cyclic poles the families differ: at `⊢ X₀⊗(X₁⊗(X₂⅋X₃))` with `P = {0,2},{1,3}`, the switchings give `(c, β₁) = (1, 1)` and the witness partition `{0,2},{1,3}` gives `(2, 2)` [checked].

**Theorem A: no constellation is orthogonal to itself in R00** (agent D) [hand: checked against the Lean definitions].
*Statement.* For every `L` and `Φ`, `Φ` is not orthogonal to itself.

*Proof.* Let `U = Φ ⊎ Φ`. Duality of rays depends only on their values, and the disjoint union keeps values (`RawConstellation.rayRef_disjointUnion` [Lean main]); no ray is dual to itself (`dual_located` [Lean main]).
- **Case 1: `Φ` has two dual rays** `x` at `(k, p)` and `y` at `(k′, p′)`. Then the ray of `U` at `(2k, p)` has two partners, at `(2k′, p′)` and at `(2k′ + 1, p′)`. So `U` breaks H3 and is not in the universe.
- **Case 2: `Φ` has no dual pair,** so neither has `U`. With no link, the classes are the stars (`RawConstellation.singleClass_iff_of_noLink` [Lean main]): `U` is one class exactly when it has exactly one star occurrence. But each star `k` of `Φ` gives two, `2k` and `2k + 1`, and an empty `Φ` gives none. ∎

*Corollaries.* `A^⊥ ≠ A` for every `A`: if `A = ∅`, then `∅^⊥` is the whole universe, which contains `∅`; otherwise a member of `A` would be orthogonal to itself. And if `Φ ∈ A`, `Φ′ ∈ A^⊥` and `{Φ}^⊥ = {Φ′}^⊥`, then `Φ′ ⊥ Φ′`; so no equivalence that preserves orthogonals (`~E`, observational equivalence) identifies a member of `A` with one of `A^⊥`.

### A.2 Saturation

The setting is H3 in R00 unless stated. Statuses as in §2.7.

**F1: an acyclic component `K` with unsolvable equations** [hand: checked].
- *Static:* by Lemma A, 0 classes.
- *Maximal-correct:* at least 2. Every single star is a correct one-vertex diagram, and each extends to a maximal correct subtree. If there were only one maximal correct subtree, it would contain every vertex, so it would be `K`, which is unsolvable.

**F2: a cyclic component with no solvable finite cover** [hand: agent; computed]. Static saturation gives 0 classes: under H3 the saturated diagrams over a cyclic component are its finite covers, and none is correct. Maximal-correct saturation can give 0 (`[−c(X), +c(f(X))]`: paths always extend and cycles fail the occurs check), exactly 1 with reuse (`[+c(X), +d(X)] ⊎ [−c(a), −d(b)]`: the class `s₁–s₂–s₁′` uses `s₁` twice), or infinitely many.

**Maximal-correct saturation empties the sign-tested sector** [hand: checked]. Against the sign test (the blank plus one-ray colour stars), the components are `Φ`'s stars, each with its pendant colour stars. A component without a conflict is solvable and gives 1 class; one with a conflict is an F1 component and gives at least 2. The blank adds one more. So no member with a star passes.

**M2.4 under maximal-correct saturation** [hand: agent S; computed]. The blank-based tests `blank ⊎ T_{W,c}` accept nothing. At `L`'s own placement, `Lin = {L}` is still cut out from the syntactically sign-tested members `{L, N, N′}`, by cyclic tests that reuse stars: `T′ = [−2(a), +3(b)]` with `a ≠ b` ground (`L ⊎ T′` has exactly one class, `σ–τ–σ′`, which uses `L`'s star twice; `N ⊎ T′` has solvable covers, hence infinitely many classes) and `T″ = [−0(c), +1(d)]`. In general it is Open.

**Complete saturation is degenerate as a replacement** [hand: agent S; checked].
- The blank `[X]` is a complete class (no site ray). A member on its own leaves a free site ray in every star, so alone it gives no complete class. Hence the blank is orthogonal to every member, and is a test of every formula.
- So `blank ⊎ blank` lies among the tests of every sequent with two or more formulas, and of every par. Against any member it gives two complete classes, so those sequents and pars have no members.
- Without plain-only stars it is not degenerate, but the blank-based tests disappear. A variable-payload member holding every leaf leaves no room for a test-only complete class, so no test accepts `L` and rejects `N`.

**ES2020 Example 28 against maximal-correct saturation** [hand: checked]. ES2020 states `Ex(Σex) = [x, g(x)]` (p. 6). Under maximal-correct saturation, `Σex` would also give `[x, −a(g(x))]` and `[g(x), f(x), +b(f(x))]`. The constellation `Σex` is ES2020's Example 14 (p. 4); it is not reproduced here.

**The thesis's Thm 51.16 fails** [hand: agent S; checked]. Thm 51.16 (p. 257) claims that interactive execution agrees with concrete execution up to duplicates.
- If a step of interactive execution needs a match, `Σex` is a counterexample: `[x, −a(g(x))]` matches nothing more and stays in the normal form, but it is not a star of the concrete execution `[x, g(x)]`.
- If a step may fire on an unmatched ray and delete the star, `[+a(x)]` alone is one: its concrete execution is `{[+a(x)]}`, its interactive execution `∅`.

**Under reuse.** A ray with several partners lets one class contain several copies of a star over an acyclic dependency graph: for example the identity against a balanced relocated test, whose unique class uses the identity star twice [hand: agent S; computed]. So Lemma A is lost.

### A.3 The regimes: self-duality, atoms, separation; C1 and C2

**Agent R's choices** (approved): 1. the anchor is plain and ground; 2. classes follow the library, not Girard's residual policy; 3. Def 3's singular-guardian rule is adopted (R01°, R11° drop it); 4. dogs only; 5. role links leave no internal links; 6. H3 is kept unchanged.

**R11: self-orthogonal guardians are the wires** [hand: checked].
*Statement.* `G ⊥ G` exactly when `G` is a single star holding exactly one site ray and `⚓` (and possibly padding).
*Proof.* By Def 8, `G ⊥ G` means `G⁻ ⊥ G`. In R11, `G⁻` takes role 1 and `G` role 2, and each ray of `G⁻` is dual to its own copy in `G`.
- If two site rays of `G` at one site unified, a ray would have two partners (both copies), breaking H3.
- A star with `k` site rays gives `k` parallel links between its two copies: a cycle if `k ≥ 2`, and the links are renamings, so solvable; hence infinitely many classes. So `k ≤ 1`.
- With no cross-unification, each star and its copy form a component of their own, which gives a class. One class means one star. It carries `⚓`, and by Def 3 it is regular, so it holds exactly one site ray.
- A wire is self-orthogonal: one link, solvable, residual `⚓`. ∎

**R11: the orthogonal of a wire, and self-dual behaviours** [hand: agent R; computed].
- `J ⊥ [ℓ(t), ⚓]` exactly when `J` is a wire `[ℓ(s), ⚓]` with `s` unifying with `t`: any other site ray of `J` would be free in the anchor's class, or would form another class.
- If `𝔾 = 𝔾^⊥`, every member is self-orthogonal, hence a wire. Two wires at different sites are not orthogonal (a site ray stays free). So `𝔾` is a set of wires at one site `ℓ` with payload set `T`, and `𝔾^⊥` is the set of wires at `ℓ` whose payload unifies with every member of `T`. Self-duality is `T = {s : s unifies with every t ∈ T}`: a maximal pairwise-unifiable set. For example `{t : g is an instance of t}` for a ground `g`.
- No compound formula has a self-dual interpretation, since self-duality is confined to one site.

**R10** [hand: agent R; computed].
- `X ⊥₁₀ X` exactly when `X` is one star with exactly one site ray: two site rays of one star give two parallel twin links (a cycle) or, at one site with unifying payloads, break H3; two stars give two classes, since a cross link would give a ray two partners. Also `Φ ⊥₁₀ ∅` exactly when `Φ` is one star.
- **No self-dual behaviour.** If `A = A^⊥`, every member is one star with one site ray, so orthogonal to `∅`; hence `∅ ∈ A^⊥ = A`, and `∅ ⊥ ∅`. But `∅ ⊎ ∅` has no class.

**R01** [hand: agent R]. Designs and guardians have different sorts, and any role exchange that only adds or removes the anchor leaves the links of `D ⊎ D` unchanged, since the anchor never links. So Theorem A's two cases apply, and the only self-orthogonal pair is the degenerate `(∅, {[⚓]})`. At the guardian level, `G⁻ ⊎ G` has the links of `G ⊎ G`: an internal dual pair breaks H3, and otherwise there are `2|G| ≥ 2` classes.

**R11 and R11°: separation is lost at atoms** [hand: checked].
- The generic wire `[ℓ(X), ⚓]` lies in every atomic guardian behaviour generated by wires and in its orthogonal, since a variable unifies with every payload. Likewise the generic design `[ℓ(X)]` lies in the designs of `C` and of `C^⊥`.
- With the model's typing, `⟦X⟧` is the wires whose payload generalises `i·Y` and `⟦X^⊥⟧` those whose payload unifies with it. Generalising implies unifying (Lemma 0′), and `i·c` unifies without generalising. So `⟦X⟧ ⊊ ⟦X^⊥⟧`. Equality holds exactly when the payloads form a maximal pairwise-unifiable set.

**R11 and R01 with Def 3: no guardian accepts `L` and rejects `N`** [hand: agent R; computed].
- *R11.* Guardian rays link only to the design's rays, so the petiole's site ray (Def 3) links to `L`'s single star. So `L`'s star lies in the anchor's component, which must be an acyclic correct class (Lemma A). `N` has the same rays at the same sites with variable payloads, so the same graph; its equations relax `L`'s (`z` is fresh), and the other components are unchanged. So `N` passes whenever `L` does.
- *R01.* If `L`'s star lay outside the petiole's component, the petiole's ray would have to link inside the guardian at some leaf; one of those two guardian rays is also dual to `L`'s variable-payload ray there, which breaks H3. Then the R11 argument applies.

**R11 and R11° interpret every formula identically** [hand: agent S; checked].
*Lemma.* A guardian `G = [⚓] ⊎ G′` with a singular petiole is never guardian-orthogonal to a regular guardian `J`.
*Proof.* `G⁻ ⊎ J` and `J⁻ ⊎ G` have the same links and the same equations on the stars other than `[⚓]`, since the anchor never links. For `G⁻ ⊥ J`, the component of `J`'s petiole must be a correct saturated class. That component reappears in `J⁻ ⊎ G`, beside the isolated class `[⚓]`: two classes. ∎ Formula guardians are built from regular wires by fusion, pruned unions and orthogonality, so they are regular in both regimes.

**C1** (agent D; corrected after review 20) [hand: checked].
- A member holding a leaf has a ray there, with a partner at each sub-position of the instantiated leaf; that breaks AtMostOnePartner. So every member holding a leaf fails.
- Every member at `δ = 0` holds a leaf: by `member_count`, stars plus missing leaves equal `k⊗ + 1 = n/2`, and a member holding no leaf would have `n` missing leaves.
- *The residual case* (agent S) [hand: checked]. A member holding no leaf has `m = k⊗ + 1 − n` stars, forcing `k⊗ = n − 1` and `m = 0`: the sequent is one formula built from literals by tensors, and the member is `∅`. It is a member exactly when the formula is a negative literal or a tensor of at least two literals. Choose an atom index `i` in it and an instantiation making some occurrence a par (`⅋` at a positive occurrence, `⊗` at a negative one). The adapted test of the instantiated formula (`adaptedTest_mem_tests` [Lean main]) has a ray at every sub-position and `n′ − k⊗(A[v]) ≥ 2` stars, since `A[v]` has a par node; it has no links. So `∅` against it gives at least two classes. ∎

**C2** (agent D) [hand: agent D; the coordinator checked the statement and the role of the class, not case (β); a reported refutation, whose proof record is incomplete at case (β)].
- (i) If the fused star survives the family, so does the identity: remove the `y`-subtrees.
- (ii) Suppose the identity `I` survives. Relocate `T_c`, the test of the atom at `c`, to the site `a`. The one-class tree `I ⊎ T_c′ ⊎ T_b` forces one of two cases:
  - (α) `T_c = ∅`. Then `Λ`'s extra ray has no partner, and the union has the same diagrams as before.
  - (β) `T_c` has exactly one negative ray `r`, with no internal partner, and `T_c` alone is a one-class tree. Gluing it by the edge `+c(Y)–r` gives an acyclic, connected, solvable union, which is one class (`singleClass_of_solvedTreeBySubstitutions` and `finiteClasses_of_linksSolvedBySubstitutions` [Lean main]).
- **[gap]** Case (β) is recorded as above. The records do not reconstruct it independently, and this report does not either: the derivation of the two cases from the one-class tree, and the solvability of the glued union, are agent D's.
- In R11 case (α) disappears (no empty test) and case (β) remains [hand: agent S].

**C1 and C2 do not depend on the pole or the signs** [hand: agent R]. C1's only failure is a member ray with two partners, which role links do not change and which no pole repairs. C2 uses one-site bases essentially, and H3 and unchanged members; its pendant `c`-part is a consumed one-ray pendant under the anchored pole as well.

### A.4 M2.9 by hand

M2.9 is in Lean [Lean research] (`erasedEquivalent_iff_orthogonal`, Probe/ErasedSeparation.lean, cc00813). The hand proof below is the one the Lean follows (agent M, with agent S's test for case 1) [hand: checked; computed].

**Setting.** `Θ` is a nonempty apart placement and `L = placedSites Θ`. A sign-tested member is `~E`-equivalent to a G-net (`GNet.ofSignTested` [Lean main]), whose erased form holds every leaf exactly once, with the members' sign and a variable payload.

**Lemma 2.1: `~E` is two partitions.** For G-nets `N` and `N′`, `N ~E N′` exactly when their star partitions agree and their class partitions agree.
- (⇒) On G-nets, `~E` is presentation equivalence (`GNet.presentationEquivalent_iff_erasedEquivalent` [Lean main]). A presentation equivalence sends a ray `±ℓ(z)` of star `k` to `±ℓ(ν_k z)` of star `β k`: same leaf, same sign, renamed variable. So holding a leaf, and sharing a variable within a star, are kept both ways (`starPartition_presentationEquivalent` [Lean main], `pairPart_presentationEquivalent` [Lean research]).
- (⇐) Let `β k` be the star of `N′` holding a leaf of `k`: well defined, injective and onto, because the star partitions agree, every star holds a leaf and each leaf is held once. Match the positions of `k` and `β k` by their leaves. Let `ν_k` send each variable of `k` to the variable of `β k` at any leaf of its class: well defined and injective since the class partitions agree, and extended to a permutation (`VariablePermutation.exists_extending` [Lean main]). Renaming by `ν_k` sends each ray of `k` to the ray of `β k` at the matched position. (`presentationEquivalent_of_partitions` [Lean research].) ∎

**Exhaustiveness.** If `Φ₁ ≁E Φ₂`, Lemma 2.1 gives either different star partitions, or equal star partitions and different class partitions. In the first case two leaves lie in one block of one partition and in different blocks of the other; in the second, two leaves lie in one class of one member and not of the other.

**Case 1: different star partitions** (agent S's test; `exists_test_of_starPartition`). Take `a`, `b` in one star of `Φ₂` and in different stars of `Φ₁`.
- *The test* `T_Q`: one star `q₀` with rays of the tests' sign at `a`, at `b`, and at one leaf of each other star of `Φ₁`; a one-ray star at every other leaf. (Agent S used fresh variables; the Lean test uses one ground colour. The verdicts are the same.)
- *Universe:* the rays of `T_Q` sit at pairwise distinct leaves, so no two are dual; with no link, each star is a class, finitely many.
- *The dependency graph* of `Φ ⊎ T_Q` is `G(P_Φ, Q)`: each leaf carries one ray of each, dual to each other and to nothing else.
- *`Φ₁` passes.* `q₀` meets each block of `P₁` exactly once (`a`, `b` and the representatives lie in distinct blocks), and the other test stars are pendants. So `G(P₁, Q)` is a tree (in Lean, `tree_tqPart`, through `tree_of_compose` and `forest_of_singletons` [Lean main]). Every equation is solved by one constant, so there is exactly one class (`singleClass_of_solvedTreeBySubstitutions` [Lean main]).
- *`Φ₂` fails.* `a` and `b` lie in one star `S′` of `Φ₂`, so the links at `a` and at `b` both join `S′` to `q₀`: a closed walk of two distinct links. Every ray has exactly one partner and every diagram is correct, so there are infinitely many classes (`not_finiteClasses_of_closedWalk_of_diagramsCorrect` [Lean main]), and the union leaves the universe.

**Case 2: equal star partitions, different classes** (`exists_test_of_pairPart`). Some class `D_y` of one member, `Φ₂`, lies in no class of `Φ₁`. Take `x ∈ D_y` and let `D_x` be the class of `x` in `Φ₁`. Colour `D_x` with `l` and every other leaf with `r`.
- *The test:* `blank ⊎ colourTree Θ W N c` for a dual witness partition `W` and a key bound `N`. It lies in the universe (`colourTreeTest_universe` [Lean research]).
- *Verdicts* (`orthogonal_colourTreeTest_iff_split` [Lean research]): it accepts exactly the members with a class split by `c`. Every class of `Φ₁` is monochromatic, so `Φ₁` fails; `D_y` contains `x` (coloured `l`) and a leaf outside `D_x` (coloured `r`), so `Φ₂` passes, by failure of its tree.

**(⇒)** is `orthogonal_erasedEquivalent_iff` [Lean main]. ∎

**The alternative route** (agent M) [hand: checked; not in Lean]. Split by contents (the classes of a star with at least two leaves): (a) the class partitions differ; (b) the classes agree but the sets of contents differ; (c) contents agree and a lone leaf lies in different stars.
- (a) is case 2 above.
- (b) **The free-star lemma:** some star `B*` of one member has a content containing the content of no star of the other (otherwise the two sets of contents would coincide, since contents within one G-net are disjoint and nonempty). Colour `B*`'s leaves `l`, give every other class with at least two leaves both colours, and every lone leaf outside `B*` the colour `r`. The model's colour test accepts a member exactly when every star has a conflict (`orthogonal_placedTest_iff` [Lean main]): `B*` has none, while every star of the other member has a class outside `B*`, which is bichromatic.
- (c) A two-ray test star joining the misplaced lone leaf to a leaf of a class of its other star, with one-ray colour stars elsewhere and the blank. In one member every component has a bichromatic class, so the blank is the only class; in the other, a star with monochromatic content keeps a class.

**The gap this closed.** Agent A's written case (b) took a star `B` of one member that is not a star of the other, and needed the other to have exactly one star inside `B`. In the 8-leaf family `⊢ X⊗X, X⊗X, X^⊥⅋X^⊥, X^⊥⅋X^⊥` (leaves 0–7, links `p₀ = {0,4}`, `p₁ = {1,5}`, `p₂ = {2,6}`, `p₃ = {3,7}`), the fibre-mates `{p₀ | p₁p₂ | p₃}` and `{p₁ | p₂ | p₀p₃}` meet that condition in neither direction [computed]. The free-star test with `B* = {1, 5}` separates them: the first passes (every star has a conflict), the second fails (its star `{1, 5}` has none).

### A.5 The forgetful map

Agent M; statuses as in §3.4.

**Definition.** For a linear member `Φ` of `Θ`, `F[Φ] = pairPart(E Φ)`. It is a linking: each leaf has exactly one other leaf in its block, of the opposite sign and the same atom (`pairPart_linking` [Lean research]). It is well defined on `~E`-classes by Lemma 2.1 (⇒).

**Image.**
- ⊆: `linMember_pairing_forest` [Lean research] gives acyclicity of `G(W, π)` for every dual witness partition `W`, which is acyclicity in every switching by T3, that is MLL+MIX correctness [reading: Fleury–Retoré, through Nguyễn, Thm 2.14].
- ⊇ [hand: agent L and agent M]: a correct `π` has an MLL+MIX sequentialisation [reading, as above]. Read in G_lin with each MIX as axiom fusion (`GLinProvCF.mix` [Lean research]), it gives a linear G-net over `π`.

**Lemma 2.A (paths)** [hand: checked]. Let `N₁` be a linear G-net on `(A, Γ)` and `N₂` one on `(A^⊥, Δ)`, composed by static fusion along the cut wires, which join leaf `i` of `A` to leaf `i` of `A^⊥`. Let `M` be the graph on both operands' leaves whose edges are the pairs of `π₁`, `π₂` and the wires.
- Each leaf has exactly one pair edge, and at most one wire (one at a leaf of `A` or `A^⊥`, none at a leaf of `Γ` or `Δ`). So every degree is at most 2, and the components of `M` are paths and cycles.
- A path alternates pairs and wires, begins and ends with a pair edge, and its ends are exactly leaves of `Γ` and `Δ`.
- Signs flip along a pair (a linear class is `{+, −}`) and along a wire (`A` and `A^⊥` have opposite signs at each position). A path with `k` pairs and `k − 1` wires flips `2k − 1` times, so its ends have opposite signs. Atoms are kept along both kinds of edge.
- So the paths form a linking of `Γ, Δ`: the path composite `π₂ ∘ π₁`. ∎

**The composite's classes** [hand, from the specification of `IsFusion` [Lean main]]. Fusion links the variables across each wire and keeps the entries off the wire ends. So the composite's classes are the components of `M` off the wire ends; a cycle would give a class with no entry (`no_output_class_of_all_ends` [Lean research]).

**No cycle occurs** [hand: checked]. The composite is a G-net, with `k⊗(Γ) + k⊗(Δ) + 1` stars, one per component of the graph of the operands' stars (blocks) and the wires, and no star of a G-net is empty. That graph has `V − E = (k⊗(Γ, A) + 1) + (k⊗(A^⊥, Δ) + 1) − n_A = k⊗(Γ) + k⊗(Δ) + 1`, since `k⊗(A) + k⊗(A^⊥) = n_A − 1`. So the number of components equals `V − E`, and `β₁ = 0`: the graph is a forest. A cycle of `M` would give a closed trail of distinct wires in it, since consecutive wires of the cycle meet inside one block through a class. ∎

**`F` preserves composition** [hand: checked; reading]. On the MLL+MIX side, composition is cut elimination: the `⊗/⅋` step splits the cut into position-wise atomic cuts, and the axiom step composes two axiom links through an atomic cut, which is path composition [reading: Blute–Scott, *Linear Läuchli semantics*, §2.1 Thm 2.3 and §2.2; Hughes 2012, §3.1, Props 1 and 3]. So `F(g ∘ f) = F(g) ∘ F(f)`. `F` sends the η-wires of `GNet.ident` to the identity linking, and moves with relocation and exchange (`linNet_act` [Lean research]). The linear G-nets form a sub-`∗`-polycategory with units of `NetP` (`linP_rightStarUnits` [Lean research]). So `F` is a strict morphism of `∗`-polycategories with units, full on hom-sets (onto the correct linkings) and not faithful (fibres up to 4 at 8 leaves [computed]).

**The fibres.** Fix a correct linking `π` on `n` leaves with `k⊗` tensors.
- **(i) Components** [hand: agent M]. For `W` in the dual witness family, `G(W, π)` is a forest with `|W| = n − k⊗` blocks, so it has `n/2 + (n − k⊗) − n = n/2 − k⊗` components. Since `#axioms = #⊗ + #MIX + 1` in any sequentialisation, this is the number of MIX rules plus one.
- **(ii) `fibre(π) = 𝒦(π)^⊥`** [hand: checked]. Let `κ_W` partition `π`'s pairs by the components of `G(W, π)`. *Claim:* a grouping `G` (a partition of the pairs) is in the fibre exactly when, for every `W`, the incidence graph `H_W(G)` of the groups and the `κ_W`-blocks, one edge per pair, is a tree. *Proof.* Let `K` have vertices the `W`-blocks, the pairs and the groups, with the leaf edges of `G(W, π)` and one membership edge per pair. Contracting the membership edges (a forest of stars) gives `G(W, P_G)`; contracting the leaf edges (the forest `G(W, π)`) gives `H_W(G)`. By (G1) both have the `c` and `β₁` of `K`, so `G(W, P_G)` is a tree exactly when `H_W(G)` is. By `linMember_iff_forest_count` with `tree_iff_forest_count` [Lean research], `G` is in the fibre exactly when `G(W, P_G)` is a tree for every `W`. For an incorrect `π` some `G(W, π)` has a cycle, which survives in `K`, so the fibre is empty. ∎ Hence the fibre is the Danos–Regnier orthogonal of `{κ_W}` on the set of pairs, and equals its own biorthogonal.
- **(iii) MIX by fusion** [hand: agent M]. The fibre is the set of groupings produced by MLL+MIX sequentialisations of `π` in which each axiom is a star and each MIX fuses one star of each premise. One way: such a MIX permutes up through `⊗` and `⅋` to the axioms, along the premises holding the chosen stars, where it becomes axiom fusion (`gLinAxiom_fuse` [Lean research]); the result is a cut-free G_lin derivation whose net is linear over `π`. The other way: every linear G-net is the net of a cut-free G_lin derivation (`exists_glin_net` [Lean research]), and a fused axiom of `j` pairs is `j` axioms joined by `j − 1` MIX-fusions.

**Composition on fibres** [hand, from the specification of `IsFusion`; computed]. The composite's grouping is the join of the operands' groupings through the cut. This map from pairs of groupings to the composite's fibre is:
- **not onto** [checked by the coordinator]: cut `N₁` on `⊢ X, X, X^⊥, X^⊥` (linking `{0,3}{1,2}`, a single star) against `N₂` on `⊢ X^⊥, X, X⊗X^⊥` (linking `{0,2}{1,3}`) along `A = X`. The composite on `⊢ X, X^⊥, X^⊥, X, X⊗X^⊥` has pairs `{0,1}`, `{2,4}`, `{3,5}` and a fibre of two groupings, `{0,1,2,4} | {3,5}` and `{2,4} | {0,1,3,5}`. The join gives only the first, because `N₁`'s single star carries the cut leaf together with another link.
- **not injective:** whenever the composite has no tensor (a single star) while an operand's fibre has two elements, for example `A = X⊗X` between `⊢ X⊗X, X, X^⊥, X^⊥, X^⊥` and `⊢ X^⊥⅋X^⊥, X, X`.

**Scope.** A linear member has `k⊗ + 1` stars (`member_count` with `d = 0`), and a linking that needs no MIX has `k⊗ + 1` links (one component, `n/2 − k⊗ = 1`). So each star holds one link, and the fibre over an MLL net is one point. A linking that needs MIX can also have a one-point fibre: at `⊢ X, X^⊥, Y, Y^⊥` (`k⊗ = 0`), the only grouping is the single fused star (review 26's example; with no tensor a sign-tested member has exactly one star, `starCount_eq_one_of_noTensor` [Lean research]).

### A.6 Theorem P

The setting is PI⚓ in R01 (§2.8): interpretation I, the strict pole, H3 in every orthogonality of the interpretation, variable payloads, `Γ ≠ []`. In R11 every step is the same with roles in place of signs: on the objects that occur, R01's links are exactly role cross-links. Statuses are those of the table in §4.2.

**Lemma 0′ (generalisation).** A plain term `u` unifies with every `t` that unifies with `i·Y` exactly when `u` generalises `i·Y`.
- (⟸) If `i·Y = uθ` and `t` unifies with `i·Y`, a common instance of `t` and `i·Y` is an instance of `u`, hence a common instance of `t` and `u`.
- (⟹) Suppose `u` does not generalise `i·Y`. If `u` does not unify with `i·Y`, take `t = i·Y`. Otherwise the most general common instance is `i·(Yμ)` for some substitution `μ`, and `Yμ` is not a variable (else `u` would generalise `i·Y`). So `Yμ` has a head symbol `f` among `l`, `r` and `·`. Take `t = i·c` with `c` ground and of a different head (`l`, `r` and `·` supply one). Then `t` unifies with `i·Y`. A common instance of `t` and `u` would be a common instance of `u` and `i·Y`, hence an instance of `i·(Yμ)`, whose argument has head `f`; but `t` is ground with an argument of another head. ∎

**Lemma G (a generic side).** Let one side of `D ⊎ G` be *generic* (each of its site rays carries its own variable) and hold each leaf of the location exactly once. If `D ⊥ G`, then the dependency graph is a single tree with every site ray linked, and the other side holds each leaf exactly once, with the opposite sign, has no internal links and no plain-only stars.
- *No internal links on the other side.* If it had two dual rays at a leaf, one of them would have the sign opposite to the generic ray there, and would be dual to it too (a variable unifies with anything): two partners, which H3 forbids.
- *Every diagram is correct.* Every link joins a generic ray to a ray of the other side, so every equation has the form `z = t` with `z` a variable private to one generic port. Such a system is solvable.
- *No cycle.* A cyclic component is itself a ray-injective, saturated diagram (H3 makes it ray-injective, and it uses every link), correct by the previous point, with a cycle; by Lemma A there would be infinitely many classes.
- *One component.* By Lemma A each acyclic component gives exactly one class, so exactly one class means exactly one component.
- *Everything linked.* All stars lie in that component, and the pole forbids a site ray in its residual, so every site ray is linked.
- *Holding.* Each generic ray is linked, and only once (H3), to a ray of the other side with the opposite sign. A second ray of the other side at the same leaf would either be dual to the generic ray (two partners for it) or dual to the first ray (an internal link), or stay unlinked. A plain-only star would be a component of its own. ∎

Only this direction is used. The converse is false as worded: a tree on stars does not give H3, since two rays of the right sign at one leaf can sit in different stars [verifier V].

**Lemma 0 (atoms).** At a leaf `λ` of atom `i`, with the generators `gen = {[+λ(X), ⚓], [+λ(i·Y), ⚓]}` carrying `Xᵢ`'s sign at every leaf (verifier V's wording correction): `gen^⊥ = Wu(λ)` and `gen^⊥⊥ = Wg(λ)`.
- *First equality.* Let `J ∈ gen^⊥`. By Def 8, `[+λ(X)] ⊥ J`. The generic design `[+λ(X)]` holds the single leaf once, so by Lemma G, `J` holds `λ` exactly once with the sign `−`, has no plain-only star, and forms one tree with it. That tree is the generic star and the star of `J` holding `λ`; any other star of `J` would hold no site ray. So `J` is one star, the petiole by Def 3, with one site ray: a wire `[−λ(u), ⚓]` plus padding. Then `[+λ(i·Y)] ⊥ J` needs the link, so `u` unifies with `i·Y`. Conversely such a wire is orthogonal to both generators, in both directions of Def 8.
- *Second equality.* Let `K ∈ Wu^⊥`. `Wu` contains the generic wire `[−λ(Z), ⚓]`, so by the same argument `K` is a wire `[+λ(t), ⚓]`. Then `K ⊥ [−λ(u), ⚓]` exactly when `t` and `u` unify. So `K ∈ Wu^⊥` exactly when `t` unifies with every `u` that unifies with `i·Y`, that is (Lemma 0′) when `t` generalises `i·Y`. ∎

H3 is used here: without it, `gen^⊥` contains the copycat `[−λ(U₁), −λ(U₂), ⚓]` under the repeated-anchor pole (§7).

**Lemma B (balance of generated tests).** Every `G ∈ 𝔗(E)` for a formula `E`, every `G ∈ 𝔗(Γ)` and every `G ∈ 𝔗(Γ[v])`:
- holds each leaf exactly once, with the test sign;
- has no internal links and no plain-only stars, and a regular petiole;
- has as star partition a switching partition, with the petiole as root block;
- has `n − k⊗` stars.

*Proof, by induction.* A literal's tests are wires (Lemma 0). `G ⊛ J` merges the two petioles and keeps the rays apart: `N_C + N_D − 1` stars, and the switching partition of `C ⊗ D` with the fused root. `G + J⁻` and `G⁻ + J` are disjoint unions with `N_C + N_D` stars, whose petiole is the switched premise's root block. Sequent tests are unions. Stars are merged or pruned, never split, and every star holds a site ray. No two rays share a site, so there are no internal links. The leaves `λ·d` of `Γ[v]` keep their literal's sign. ∎

**Lemma B4 (designs).** Every `D ∈ Des(Γ)` holds each leaf exactly once with the member sign, has no plain-only stars and no internal links, and has `s = k⊗ + 1` stars.
*Proof.* Take a generic test of `Γ` (generic wires lie in `Wu` and `Wg`). By Lemma G the union is a tree with `V = s + (n − k⊗)` vertices and `E = n` edges, so `s = k⊗ + 1`. ∎

**L1 (relabelling with reuse).** Let `Φ ∈ Des(Γ)` have variable payloads and one variable per star, and `G ∈ 𝔗(Γ[v])`. Then relabelling is a bijection, up to isomorphism, between the correct diagrams with at least one edge of `U = Φ ⊎ π_v(G)` and of `U′ = split_v(Φ) ⊎ G`. It preserves the graph, the test labels, free ports, static saturation and residuals. Hence `Φ ⊎ π_v(G)` satisfies the pole exactly when `split_v(Φ) ⊥ G`.
1. **Links.** By B4, `Φ` has one ray at each leaf `λ`, with the member sign and a variable payload. By Lemma B, `G` has one ray at each of `λ·l` and `λ·r`, with the test sign; after `π_v` both sit at `λ`. So in `U` each ray of `Φ` has exactly two partners, `π_v(g_{λ,l})` and `π_v(g_{λ,r})`. There are no links within `Φ` (one ray per leaf) and none within `π_v(G)` (the two rays at `λ` have the same sign). In `U′`, each sub-leaf carries exactly one link, so `U′` satisfies H3.
2. **Sides.** In a correct diagram of `U`, all edges at a vertex `w` over a star `σ` lie on one side `d(w)`. Each edge gives an equation `x_w = m_d·u′`, with `x_w` the star's single variable; edges on both sides would force `m_l·u₁ = m_r·u₂`, hence `m_l = m_r`. A connected diagram with an edge has no isolated vertex, so every vertex over a star of `Φ` has a side.
3. **The maps.** `R` relabels each such `w` as a copy of `σ_{d(w)}` and its port `λ` as `λ·d(w)`, and keeps everything else. Each edge at `w` then joins `σ_{d(w)}`'s ray at `λ·d(w)` to `g_{λ·d(w)}`, a link of `U′`. The inverse `S` relabels back. Both commute with isomorphisms, since sides are read off ports, and both keep ray-injectivity.
4. **Correctness.** Given a solution `θ` for a diagram of `U`, each `θ(x_w)` has the form `m_{d(w)}·ν_w`; set `θ′(x_w) = ν_w`, well defined because `·` is injective. Conversely set `θ(x_w) = m_{d(w)}·θ′(x_w)`. The test variables are unchanged.
5. **Saturation.** In `U` and in `U′` every site port is linkable: `Φ`'s ports because `G` holds every sub-leaf, `G`'s because `Φ` holds every leaf. So a diagram is saturated exactly when it has no free site port (`rayInjectiveSaturated_iff_not_linkable` [Lean main], which needs no H3), and `R`, `S` preserve free site ports. A single vertex is never saturated, so every saturated diagram has an edge.
6. **Residuals** are the plain rays: the padding, and `⚓` exactly when the petiole occurs, with the same multiplicity on both sides. Class counts, finiteness and bounded support transfer. ∎

**L2 (one variable per star).** If a star `σ` of `Φ ∈ Des(Γ)` carries two distinct variables `x ≠ y` on site rays, `Φ` fails at every `v`, against every generic test `G` of `Γ[v]`.
- Let `U′₀ = split_v(Φ) ⊎ G`; it satisfies H3. The relabelling `S` of L1 still maps diagrams of `U′₀` to diagrams of `U`. Generic test variables make every diagram of both correct, and every site port is linkable in both, so `S` maps correct saturated diagrams to correct saturated diagrams. Let `K` be the component of `U′₀` containing `σ_l`.
- **(a) `K` cyclic.** `K` itself is a correct saturated diagram with a cycle, and so is `S(K)`: infinitely many classes.
- **(b) `σ_r` in another component `K′`.** Both are acyclic, and by Lemma A each is a class containing its star once. `S(K)` has a single vertex over `σ`, whose edges all go to side-`l` rays; in `S(K′)` they all go to side-`r` rays. Isomorphisms preserve the rays at the ends of edges, so these are two classes.
- **(c) `σ_r ∈ K`.** Let `w₀`, `w₁` be the vertices of `S(K)` over `σ` coming from `σ_l` and `σ_r`. Exchange the edges at their `y`-ports. Every port is still used once, the diagram still maps into `U`, and it is correct: the equations of `w₀` now put `x_{w₀}` on side `l` and `y_{w₀}` on side `r`, which are different variables, and the test variables are private. Its component containing `w₀` is a correct saturated diagram with a *mixed* vertex, one with edges on both sides. `S(K)` has no mixed vertex, and isomorphisms preserve mixedness. So there are at least two classes.

With three or more variables, exchange one variable's ports. ∎

**L3 and the grades.** For a one-variable `Φ ∈ Des(Γ)` that passes a generic test `G` of `Γ[v]`, L1 gives `split_v(Φ) ⊥ G`, and Lemma G makes it a tree with `V = 2s + n′ − k⊗(Γ[v])` and `E = n′ = 2n`. So `2s = k⊗(Γ[v]) + 1`.
- Let `pᵢ`, `mᵢ` be the numbers of leaves `Xᵢ` and `Xᵢ^⊥`. Each `Xᵢ` becomes a new tensor when `∘ᵢ = ⊗`, each `Xᵢ^⊥` when `∘ᵢ = ⅋`. So `k⊗(Γ[v]) = k⊗ + t(v)` with `t(v) = Σᵢ ([∘ᵢ = ⊗]·pᵢ + [∘ᵢ = ⅋]·mᵢ)`.
- With B4 (`s = k⊗ + 1`): `t(v) = k⊗ + 1` for every `v`.
- Changing `v` at `i` alone changes `t` by `pᵢ − mᵢ`, so `qᵢ = 0`.
- With `v` all `⊗`: `Σ pᵢ = k⊗ + 1`, so `n = 2(k⊗ + 1)` and `δ = 0`. ∎

**Lemma S (singletons fail).** Let a star `σ` of `Φ` hold a single leaf `λ`. Choose `v` making `λ`'s literal a `⅋`. Every generated test of `Γ[v]` tests that `⅋` by `H + K⁻` or `H⁻ + K`, so one premise is a pruned one-ray star at `λ·l` or `λ·r`, with no `⚓`, which no later fusion touches (fusion merges petioles only). In `U`, `σ`'s ray is dual to the relocated ray of that pruned star. The two-vertex diagram they form uses every port of both, and its equation `x = m_d·u` is solvable. So it is a class without `⚓`, and the strict pole fails. No L1 is needed. ∎

**Lemma T, as repaired.** Use the typed generated tests of `Γ` with **pairwise distinct ground constants** `cλ` at the positive leaves (payload `i·cλ`, in `Wu`) and `j·Zμ` at the negative leaves (in `Wg`). Against `Φ ∈ Des(Γ)` such a test has the same dependency graph as the generic test of its switching, a tree with each star once. So a one-variable star's equations are `x = (payload at λ)` for its leaves. Two positive leaves give `x = i·c₁` and `x = j·c₂` with `c₁ ≠ c₂`: unsolvable. Leaves of two atoms `i ≠ j` give `i·… = j·…`: unsolvable, since index numerals differ. So every binary star is `{Xᵢ, Xᵢ^⊥}` or `{Xᵢ^⊥, Xᵢ^⊥}`, and `qᵢ = −2·#{(−,−) pairs of atom i} = 0` excludes the second. ∎

The original wording used one constant `c` at every positive leaf, which lets `{Xᵢ, Xᵢ}` survive typing; §4.2 gives the witness.

**Lemma P2 (local pair selection).** Let `Φ ∈ Des(Γ)` have one variable per star, and let a star `σ` hold leaves `λ, λ′` that are not `{Xᵢ, Xᵢ^⊥}` of one atom. Choose `v` making both tensors: for two positive leaves `Xᵢ, Xⱼ`, `∘ᵢ = ∘ⱼ = ⊗`; for two negative ones, `∘ᵢ = ∘ⱼ = ⅋`; for `Xᵢ` and `Xⱼ^⊥` with `i ≠ j`, `∘ᵢ = ⊗` and `∘ⱼ = ⅋`.
- In every generated test of `Γ[v]`, the test of `λ`'s literal `L ⊗ L` fuses the two wires at `λ·l` and `λ·r` into one star `B`; stars are never split afterwards. Likewise `λ′·l` and `λ′·r` lie in one star `B′`.
- In `U′ = split_v(Φ) ⊎ G`, `σ_l` links to `B` and `B′`, and so does `σ_r`: a 4-cycle if `B ≠ B′`, a double edge if `B = B′`.
- Against a generic test the component is a correct saturated diagram with an edge on a cycle, so there are infinitely many classes; by L1 so does `U`. ∎

**Lemma D (correctness).** If `Φ ∈ Des(Γ)` and every star is a binary dual pair, then for every switching `s` the generic test `G_s` gives, by Lemma G, a tree, which is `G(P_Φ, Q_s)`. So `P_Φ` is a Danos–Regnier-correct linking, and by sequentialisation it is the linking of a cut-free MLL proof `π`: `Φ = V_π` up to padding and renaming [classical]. ∎

**Soundness.** For a cut-free MLL proof `π` of `⊢ Δ` with `Δ ≠ []`, `V_π ∈ Des(Δ)`.
- Take `G ∈ 𝔗(Δ)`. By Lemma B its star partition is a switching partition `Q_s`. There is one link per leaf and no other, so the dependency graph is `G(P_π, Q_s)`, a tree by Danos–Regnier [classical]. H3 holds.
- For an axiom `a` on leaves `λ` (`Xᵢ`) and `λ′` (`Xᵢ^⊥`), the equations are `x_a = u_λ` with `u_λ` unifying with `i·Y`, and `x_a = u_λ′` with `u_λ′` generalising `i·Y`. The rays of a generated test have disjoint variables (wires are renamed apart before fusion), so the system splits by axiom, and each part is solvable by Lemma 0′.
- By Lemma A there is exactly one class, the whole tree. It uses the petiole once, and every site ray is linked. ∎

**Theorem P.** For `Γ ≠ []` and a variable object `Φ`: `Φ` passes exactly when `Φ = V_π` up to padding and renaming, for a cut-free MLL proof `π` of `⊢ Γ`.
- (⇐) `V_π ∈ Des(Γ)` by soundness. For each `v`, `split_v(V_π) = V_{π[v]}`, where `π[v]` substitutes `Xᵢ := Xᵢ ∘ᵢ Xᵢ` in `π` and η-expands each axiom, pairing `l` with `l` and `r` with `r`: a cut-free MLL proof of `⊢ Γ[v]`. By soundness at `Γ[v]`, `V_{π[v]} ⊥ G` for every `G ∈ 𝔗(Γ[v])`, and L1 gives the pass.
- (⇒) Passing gives `Φ ∈ Des(Γ)`. By L2, every star carries one variable. By Lemma S, none is a singleton. By P2, every star holds at most two leaves (three literals include two of one polarity) and every binary star is a dual pair. By Lemma D, `Φ = V_π`. (Alternatively: the grade computation gives `n = 2s`, so with Lemma S every star is binary, and repaired Lemma T with the charge makes them dual.) ∎

**The grades.** Necessity gives `δ = 0` and `q = 0` for every passing object, and `⊢ Xᵢ, Xᵢ^⊥` realises `(0, 0)`. So the inhabited grades are exactly `{(0, 0)}`. `Γ ≠ []` is used in B4 and the count; at `Γ = []` there are no tests.

**The strict-anchor preservation corollary** [hand: checked].
1. **The interpretation.** Every orthogonality of the interpretation is computed on a union that satisfies H3 and contains exactly one anchor-bearing star: a guardian's petiole; designs and pruned guardians carry none. Under H3 a class over an acyclic component uses each star once (Lemma A), and a cyclic component gives infinitely many classes, which the pole excludes. So "the residual contains `⚓`" and "it contains exactly one `⚓`" coincide there: `Wu`, `Wg`, `𝔗` and `Des` are the same under both poles.
2. **Necessity.** The strict pole accepts a subset of the unions the repeated-anchor pole accepts, so every necessity argument transfers. (L2, P2, Lemma S and the par obstruction fail under both poles anyway.)
3. **Realisability.** For `V_π` and `G ∈ 𝔗(Γ[v])`, L1 matches the classes of `U` with those of `U′ = V_{π[v]} ⊎ G`, keeping the graph and the test labels. `U′` satisfies H3 and its unique class is the whole tree, so the petiole occurs once in it, hence once in `U`'s class. The stars of `V_π` occur twice there, but carry no `⚓`.

So Theorem P holds verbatim under the strict pole, and so do Theorem C, Proposition F, the exact-cover theorem and composition, whose positive directions all go through L1 to an H3 tree. ∎

### A.7 Proposition F

The setting is that of A.6, at one all-compound `v`, under either pole, typed or untyped.

**(⇒).** Suppose `Φ` passes at `v`.
- *One variable per star:* L2 (any single `v`, a generic test).
- *At most one tensor leaf per star:* if a star has two leaves that `v` makes tensors, the argument of P2 at this `v` gives a cycle or a double edge against a generic test.
- *At least one tensor leaf per star (the par obstruction).* Let `σ` have no leaf that `v` makes a tensor, so each of its leaves `λ` becomes `L ⅋ L`. Choose a generic test of `Γ[v]` that tests each of these pars by `H + K⁻`, so that the pruned premise sits on side `r` at every leaf of `σ`. Each pruned star is a one-ray star at `λ·r` without `⚓`, and nothing else holds `λ·r`. In `U′`, the component of `σ_r` is `σ_r` with these pendants. It is a solvable tree, a class without `⚓`; by L1 so is its image in `U`. Under either pole that is failure.

**(⇐).** Suppose the three conditions hold, and take any `G ∈ 𝔗(Γ[v])`, with star partition `Q′` a switching partition of `Γ[v]` for a switching `s′` (Lemma B). Let `s` be the switching of `Γ` that `s′` induces, and `Q` its partition.
- *How `Q′` relates to `Q`.* At a leaf `λ` that `v` makes a tensor, the block of `Q` containing `λ` contains both `λ·l` and `λ·r` in `Q′`. At a leaf made a par, the sub-leaf chosen by `s′` takes `λ`'s place in its block, and the other sub-leaf is a singleton block (a pruned one-ray star).
- *The tree.* `G(P, Q)` is a tree, since `Φ ∈ Des(Γ)` (Lemma G with the generic test of `s`). `G(P′, Q′)`, with `P′` the split partition, is obtained from it by replacing each star `σ` by `σ_l` and `σ_r`, both joined to the block of `σ`'s unique tensor leaf; each other edge of `σ` goes to the half on the side `s′` chose; and each unchosen sub-leaf adds a pendant edge. It is connected, and it has `2s + (n − k⊗) + (n − s)` vertices (`s` tensor leaves, one per star, and `n − s` par leaves each adding a singleton block) and `2n` edges. With `s = k⊗ + 1` that is `2n + 1` vertices: a tree, using each test star once [hand: this report, the count written out; checked by the coordinator].
- *Solvability.* Each star occurs once and the test rays have disjoint variables, so the system splits by star. Each half `σ_d` has the equations `x = u_{λ·d}` for its leaves. The payloads of a generated test can be chosen independently at each leaf, so some test of `Γ` carries the payload `u_{λ·d}` at each leaf `λ` of `σ`; since `Φ ∈ Des(Γ)`, `σ`'s equations against it are solvable, and those are `σ_d`'s.
- *The class.* By Lemma A, `U′` has exactly one class, the whole tree, with the petiole once and every site ray linked. L1 carries it to `U`. ∎

### A.8 Exact covers, the binary code and the extremal function

**The exact-cover criterion.** Immediate from Proposition F: a star passes every `v ∈ V` exactly when, for each `v`, exactly one of its leaves (with multiplicity) is made a tensor by `v`, that is, exactly one support `T_λ` contains `v`.

**Untyped: (i) and (ii) suffice.** If every exact cover of `V` is a dual pair, every passing star is a binary dual pair, and Lemma D gives a net.

**Untyped: (ii) is necessary.** Let `{λ₁, …, λ_k}` be a non-dual exact cover. On `⊢ λ₁, …, λ_k` (one literal per formula, so `k⊗ = 0`), take `σ = [λ₁(x), …, λ_k(x)]` with the member signs.
- `σ ∈ Des`: every switching partition is the discrete one, and `G(P, Q)` is a star graph, a tree; with untyped tests the equations are between variables.
- At each `v ∈ V` exactly one leaf is a tensor, and `σ` carries one variable. By Proposition F, `σ` passes at `v`, under the strict pole.
- `σ` is not a net: it is not a binary dual pair. ∎

**Untyped: (i) is necessary.** If atom `i` is constant on `V`, one of its literals has support `V`, and its singleton is the case `k = 1` above.

**Typed: both values suffice, and are necessary.**
- *Necessary:* as for (i), with the typed tests: the singleton `[λ(x)]` on `⊢ λ` lies in the typed `Des` (one link, `x` against any payload) and passes.
- *Sufficient.* After L2 every star carries one variable. Typing at `Γ`, with distinct constants at positive leaves (repaired Lemma T), leaves only stars within one atom with at most one positive leaf. With `A = T_{Xᵢ}` and `V ∖ A = T_{Xᵢ^⊥}`, both nonempty: `m ≥ 2` copies of `Xᵢ^⊥` overlap on `V ∖ A`; one copy alone misses `A`; `Xᵢ` alone misses `V ∖ A`; `{Xᵢ, Xᵢ^⊥}` is exact. So only dual pairs pass, and Lemma D gives a net.
- So `{all-⊗, all-⅋}` suffices, and one instantiation never does uniformly, since each atom is then constant. ∎

**The lower bound** [hand: checked]. For each atom, `{T_{Xᵢ}, T_{Xᵢ^⊥}}` is a complementary pair of subsets of `V`, nontrivial by (i). If two atoms had the same pair, then either `T_{Xᵢ} = T_{Xⱼ}`, and `{Xᵢ, Xⱼ^⊥}` is a non-dual exact cover, or `T_{Xᵢ} = T_{Xⱼ^⊥}`, and `{Xᵢ, Xⱼ}` is one. There are `2^{m−1} − 1` nontrivial complementary pairs, so `k ≤ 2^{m−1} − 1` and `m ≥ 1 + ⌈log₂(k + 1)⌉`. ∎

**The binary-code construction** [hand: checked]. Take `b = ⌈log₂ k⌉` rows giving the `k` atoms distinct codes, preceded by all-`⊗` and followed by all-`⅋`: `m = b + 2`. Every atom takes both values. Every positive support contains the all-`⊗` row and no negative support does; every negative support contains the all-`⅋` row and no positive support does. So an exact cover has exactly one positive literal `Xᵢ` and exactly one negative literal `Xⱼ^⊥`, and nothing else. They partition `V` exactly when, at every row, `∘ᵢ = ⊗` or `∘ⱼ = ⅋` but not both, that is, when columns `i` and `j` agree. Distinct codes force `i = j`. ∎ At `k = 2^j` the bounds give `j + 2` both ways.

**The reduction to `f`** [hand: checked by the coordinator and by agent S]. Fix `v₀ ∈ V`. Each atom has exactly one literal whose support misses `v₀`; call that support `A_i ⊆ V ∖ {v₀}`. The other literal has support `V ∖ A_i`, which contains `v₀`.
- In an exact cover, exactly one member contains `v₀`, say `V ∖ A_a`, and the others partition `A_a` and miss `v₀`, so they are supports `A_b`. So the exact covers are `{V ∖ A_a} ∪ {literals whose supports partition A_a}`.
- `{V ∖ A_a, A_a}` is the dual pair of atom `a`. A non-dual exact cover arises exactly when some `A_a` is empty (a literal with empty support can be added to any cover), equals another `A_b`, or is a disjoint union of two or more others.
- So `V` suffices exactly when the `A_i` are distinct, nonempty subsets of `V ∖ {v₀}` and none is a disjoint union of two or more others. Conversely any such family is realised, by setting `v₀` all-`⊗` and `∘ᵢ = ⅋` at `v` exactly when `v ∈ A_i` (then `A_i = T_{Xᵢ^⊥}`).
- Hence `m(k) = 1 + min{n : f(n) ≥ k}`. ∎

**`f(5) = 20`** [hand: agent S; checked].
- *A singleton caps the family at `2^{n−1}`.* If `{a}` is a member, pair each `B ∌ a` with `B ∪ {a}`. Both cannot be members when `B ≠ ∅`, since `B ∪ {a}` would be the disjoint union of `B` and `{a}`; and `∅` is not a member. So at most one per pair.
- *So does the full set.* If `[n]` is a member, pair each `S` with its complement; both cannot be members, since `[n]` would be their disjoint union.
- For `n = 5` the cap is 16 < 20. So an extremal family has no singleton and not the full set: its members have sizes 2, 3 and 4. A disjoint union of two or more members has at least 4 elements, and 5-element unions are not members, so the only constraint is that no member 4-set is the disjoint union of two member 2-sets.
- *Double counting.* Each 4-set has three partitions into two 2-sets, with pairwise disjoint pairs of parts. A member 4-set needs an excluded 2-set in each of its partitions, so it contains at least 3 excluded 2-sets. Each 2-set lies in exactly three 4-sets of `[5]`. Counting pairs (member 4-set, excluded 2-set inside it): `3 · #4-sets ≤ 3 · #excluded 2-sets`. So `#2-sets + #4-sets ≤ 10`, and with the ten 3-sets the family has at most 20 members.
- The 2- and 3-element subsets of `[5]` give 20, and a disjoint union of two or more of them has at least 4 elements. ∎

**`f(1), …, f(4) = 1, 2, 4, 10`** [computed: two independent brute forces; the hand proofs below are this report's].
- `f(1) = 1` trivially. `f(2) = 2`: on two points the only non-singleton is the full set, so a family with three members would contain a singleton, and the cap gives at most `2^{1} = 2`; `{1}, {2}` attains it.
- `f(3) = 4`: a family with a singleton or the full set has at most `2^{2} = 4` members; otherwise its members are among the three 2-sets. `{12, 13, 23, 123}` attains 4 (the full set is not a disjoint union of two or more members).
- `f(4) = 10`: a family with a singleton or the full set has at most `2^{3} = 8` members. Otherwise its members have 2 or 3 elements, and a disjoint union of two or more of them has at least 4 elements, so it would be the full set, which is not a member: no constraint remains, and all `6 + 4 = 10` such sets qualify.

### A.9 Single-atom steps under the strict pole

The family is the single-atom steps `{i ↦ ⊗}` and `{i ↦ ⅋}`, which instantiate atom `i` only. Agent S's argument [hand: checked].

**A star with leaves of two atoms dies.** Let `σ` hold an `i`-leaf `λ` and a `j`-leaf `μ`, `i ≠ j`. Take the step that makes `λ` a tensor (`{i ↦ ⊗}` if `λ` is `Xᵢ`, `{i ↦ ⅋}` if it is `Xᵢ^⊥`). Take a generated test of the stepped sequent whose petiole `τ` holds `μ`: choose the formula containing `μ` to keep `⚓`, and a switching that puts `μ` in its root block. Count occurrences `c(·)` in any class of the union.
- `μ` is not instantiated, so the test has exactly one ray at `μ`, in `τ`, and `Φ` has exactly one, in `σ` (B4). In a saturated diagram every `σ`-vertex's `μ`-port and every `τ`-vertex's `μ`-port is used, and each can only link to the other. Ray-injectivity makes this a perfect matching: `c(σ) = c(τ)`.
- The fused test star `B` holds `λ·l` and `λ·r`; after relocation both its rays sit at `λ`, and they are the only partners of `σ`'s ray there. In a saturated diagram every `σ`-vertex's `λ`-port is used once, and each of the two `λ`-ports of every `B`-vertex is used once, each by a `σ`-vertex. So `c(σ) = 2c(B)`.
- Hence `c(τ)` is even, and the residual contains `c(τ)` occurrences of `⚓`: never exactly one. No class satisfies the strict pole. ∎

**Stars of one atom.** A step splits every star of the stepped atom completely and touches no other star, so L1 holds with the untouched stars unsplit, and Proposition F's three obstructions apply to the stars of the stepped atom. With both values for atom `i`, each star of atom `i` has exactly one leaf made a tensor by `{i ↦ ⊗}` (its positive leaves) and exactly one by `{i ↦ ⅋}` (its negative leaves). So it has exactly one positive and one negative leaf: a dual pair. Lemma D gives a net. Nets pass: η-expansion on one atom is still an MLL proof, and the realisability argument of A.6 applies. ∎

Under the repeated-anchor pole the parity argument does not apply, and fused designs pass [computed]; their hand characterisation is Deferred.

### A.10 Composition is MLL cut elimination

Agent S, with agent M's path lemma [hand + classical: MLL cut elimination; checked].

**The setting.** `V_π ∈ Pass(⊢ Γ, A)` and `V_ρ ∈ Pass(⊢ A^⊥, Δ)`; by Theorem P, `π` and `ρ` are cut-free MLL proofs. The cut identifies each leaf `a` of `A` with the leaf `a′` of `A^⊥` at the same position. `V_π`'s ray at `a` and `V_ρ`'s ray at `a′` have opposite member signs and variable payloads, so they link. Execution takes the classes of the union.

1. **Degrees.** Each star is binary. A ray at a cut leaf has exactly one partner, its cut partner; a ray at a leaf of `Γ` or `Δ` has none. So every star has degree at most 2 in the dependency graph, whose components are paths and cycles of binary stars. H3 holds.
2. **No cycle.** The cut net, `π` and `ρ` joined by a cut on `A`/`A^⊥`, is Danos–Regnier correct: each switching graph is the two switching graphs of `π` and `ρ`, which are trees, joined through the cut node (G2). Lemma K (A.12), applied until every cut is atomic, keeps it correct. In the resulting structure, a cycle of axioms and atomic cuts contains no `⅋` node, so it would be a cycle in every switching graph. Hence the paths have no cycle components.
3. **One class per path.** Each path is a tree whose equations are between variables, hence solvable. By Lemma A it is exactly one class. Its residual is the two uncut rays at its ends, carrying one variable. Along a path, signs flip at each axiom and at each cut, `2k − 1` times for `k` axioms, so the ends form a dual pair, and the atom is kept.
4. **The composite** is the set of these binary stars: the path composite of the linkings of `π` and `ρ`, which is the linking of the cut-free normal form `σ` of the cut net (the `⊗/⅋` step splits the cut into atomic cuts, the axiom step composes axiom links through an atomic cut, and a cut-free net is determined by its axiom links) [reading: Blute–Scott; Hughes]. So the composite is `V_σ`, up to padding, and passes by Theorem P.

**The structure.**
- **Identities.** The η-wiring of `A` passes. Cutting with it composes each path with one binary cell, which relocates: `V_π ∘ η = V_π` relocated.
- **Associativity and interchange.** Composites of composites are computed by path composition, which is associative (concatenation of paths) and does not depend on the order of two cuts on different formulas (see A.11, which proves both for generalised cells).
- **The empty composite.** It would need passing objects on `⊢ A` and on `⊢ A^⊥`, hence proofs of both, and so a proof of the empty sequent: impossible, since MLL without units is consistent.

So the pass sets form the `∗`-polycategory of cut-free MLL proof nets, up to padding and renaming. ∎

### A.11 The generalised calculi

**Status.** The closure under cut and execution is the coordinator's sketch (review 25's record, §2), confirmed by agent S (issuecomment-7211740014, §7) [hand: agent S's check]. The laws below are written out here [hand: this report; checked by the coordinator].

**The setting.** `V` is a **nonempty** family of all-compound instantiations; atomic tests are untyped (the generic wire). By Proposition F, `Pass_V(⊢ Γ)` is the set of variable designs `Φ ∈ Des(Γ)` whose stars each carry one variable and have literal multisets in 𝒜_V.

**Untyped `Des` is a partition condition** [hand: agent S; written out here]. A variable design lies in the untyped `Des(Γ)` exactly when it holds each leaf once with the member sign, has no internal links and no plain-only stars, and its star partition `P` is switching correct (`G(P, Q)` a tree for every switching partition `Q`).
- (⇒) Lemma G and B4, with the generic tests.
- (⇐) Against a generic test the dependency graph is `G(P, Q_s)`, a tree; its equations are between a design variable and a fresh variable, so solvable. By Lemma A there is one class, using the petiole once, with every site ray linked.

So an arrow of `Pass_V` is determined, up to renaming of variables and padding, by its cell partition: a switching-correct partition of the leaves whose blocks have signatures in 𝒜_V. Call such a partition a **`V`-net**.

**Cut and execution.** Let `Φ ∈ Pass_V(⊢ Γ, A)` and `Ψ ∈ Pass_V(⊢ A^⊥, Δ)`, with cell partitions `P₁` and `P₂`. Cut them as in A.10. The **wire graph** has the cells of `P₁` and `P₂` as vertices and one edge per position of `A`, joining the cell of `Φ` holding `a` to the cell of `Ψ` holding `a′`.
1. **The wire graph is a forest.** The structure with generalised axiom cells `P₁`, `P₂` and a cut on `A`/`A^⊥` is switching correct, as in A.10 (step 2), since `P₁` and `P₂` are. Lemma K holds for cells of any arity, so reducing to atomic cuts keeps it correct. A cycle of cells and atomic cuts contains no `⅋`, so it would lie in every switching graph. So each component of the wire graph is a tree, with some `c` cells and `c − 1` wires.
2. **One class per component.** H3 holds in the cut union (each ray has at most its cut partner). Each component is a tree whose equations are between variables, so it is exactly one class (Lemma A). Its residual is one star holding the component's uncut leaves, carrying the single variable to which the links unify the cells' variables. Call it the **fused cell**.
3. **Exact covers are kept.** The fused cell's signature is `Σ s_cell − Σ_wires (e_λ + e_{λ^⊥})`. For every `v ∈ V`, `t_v(fused) = Σ t_v(cell) − Σ_wires (t_v(λ) + t_v(λ^⊥)) = c − (c − 1) = 1`, because each cell is an exact cover and a negation-respecting `v` makes exactly one of `λ` and `λ^⊥` a tensor. In matrix form `M_V(e_λ + e_{λ^⊥}) = 1`.
4. **No fused cell is empty.** `V` is nonempty, so `t_v(fused) = 1` for some `v` gives the fused cell a leaf. So every component yields a star, and none is closed.
5. **The composite is a `V`-net.** Executing an atomic cut contracts the path cell–cut–cell; contracting a connected subgraph of a tree keeps it a tree. So the partition of the leaves of `Γ, Δ` into fused cells is switching correct. The fused cells hold each leaf once with its member sign, have no internal links (their rays sit at distinct leaves) and are nonempty. By the partition condition the composite lies in `Des(⊢ Γ, Δ)`, with one variable per star and signatures in 𝒜_V. ∎

**Composition as block fusion.** Points 1–5 show that the composite's cell partition is

  `P₂ ∘_A P₁` = the restrictions to the leaves of `Γ, Δ` of the components of the wire graph,

and that execution computes it. The laws are statements about this operation, up to renaming and up to padding. Padding is a separate quotient: execution and L1 preserve the anchor's multiplicity and the absence of residual site rays, not the literal form of padding, whose substituted payloads carry side markers.

**Identities** [hand: this report; checked by the coordinator]. The η-wiring `η_A ∈ Pass_V(⊢ A^⊥, A′)` has one binary cell `{a′, a″}` per position: an exact cover of every `V`, switching correct, one variable per cell. Compose `Φ ∈ Pass_V(⊢ Γ, A)` with it along `A`. A cell `C` of `Φ` is joined, at each of its `A`-leaves `a`, to the η-cell `{a′, a″}`, and to nothing else; η-cells are joined to nothing else. So the components are `C` together with the η-cells at its `A`-leaves, and the fused cell is `C` with each `a` replaced by `a″`. Hence `η_A ∘_A Φ` is `Φ` relocated from `A` to `A′`; the other unit law is symmetric. ∎

**Associativity (sequential)** [hand: this report; checked by the coordinator]. Let `f ∈ Pass_V(⊢ Γ, A)`, `g ∈ Pass_V(⊢ A^⊥, Δ₁, B)` and `h ∈ Pass_V(⊢ B^⊥, Δ)`. Let `H` be the graph whose vertices are the cells of `f`, `g` and `h`, with the `A`-wires and the `B`-wires as edges.
- Composing `f` and `g` along `A` fuses each component of the `A`-wire subgraph into one cell. A `B`-leaf of `g` lies in exactly one such component, so the `B`-wires attach to the fused cells. The components of the fused cells and the `B`-wires are then exactly the components of `H`: two cells are connected in `H` exactly when a sequence of `A`-steps and `B`-steps joins them, and fusing first along `A` keeps the `A`-steps inside cells.
- The same holds composing `g` and `h` along `B` first.
- In both cases the result is the restriction of the components of `H` to the leaves of `Γ, Δ₁, Δ`. Point 4 holds at each stage, so no component is lost. So the two bracketings give the same `V`-net, and the same arrow up to renaming and padding. ∎

**Interchange (parallel)** [hand: this report; checked by the coordinator]. Let `f ∈ Pass_V(⊢ Γ, A, B)`, `g ∈ Pass_V(⊢ A^⊥, Δ₁)` and `h ∈ Pass_V(⊢ B^⊥, Δ₂)`. Cutting `g` along `A` and then `h` along `B`, or in the other order, gives in both cases the restriction to the leaves of `Γ, Δ₁, Δ₂` of the components of the graph on the cells of `f`, `g` and `h` with the `A`- and `B`-wires, by the same argument. ∎

**Relocation and exchange** [hand: this report; checked by the coordinator]. A relocation transports a sequent's formula forest and placement to another placement: it is an isomorphism of formula forests, so it preserves literals and maps switching partitions to switching partitions. Exchange permutes formulas. The three conditions defining `Pass_V` are invariant under it: switching partitions move with the leaves, so switching correctness is kept; literals are kept, so supports and signatures are; variables are untouched. The wire graph of a cut depends only on which cells hold which cut leaves, so relocating the operands' contexts and then composing equals composing and then relocating, and the composite does not depend on the positions of the cut formulas. ∎

**Why this needs library facts nowhere.** Main's `wiredCut_assoc` [Lean main] gives associativity of R00's wired cut up to presentation, under `hMGU`, for three operands that are *members of R00's interpretation* (`placed`) at an apart placement. It does not apply here: objects of `Pass_V` are R01 designs, and untyped `V`-nets need not be R00 members at all (a variable shared by two positive leaves, or by two atoms, is excluded from R00 membership). The laws above are proved directly on cell partitions.

**MLL as a case.** If `V` suffices, every cell is a binary dual pair, and composition is the path composition of A.10. ∎

### A.12 The closed interpretation I_cl

**Status.** Established [hand]: necessity checked by the coordinator; (S4) and (S7) checked by the coordinator; the other steps agent S's; review 25 accepted the result as a checked hand result. Steps marked [hand: this report; checked by the coordinator] complete arguments that the records state more briefly.

**Definitions** (§2.8): `𝔗_cl(Xᵢ) = Wu`, `𝔗_cl(Xᵢ^⊥) = Wg`, `𝔗_cl(C⊗D) = (𝔗_cl(C) ⊛ 𝔗_cl(D))^⊥⊥`, `𝔗_cl(C⅋D) = 𝔗_cl(C^⊥⊗D^⊥)^⊥`, sequent tests `G_k + Σ_{j≠k} G_j⁻` with `G_j ∈ 𝔗_cl(C_j)`. Orthogonals are Def 8's, among regular guardians at the location.
- **`𝔗_cl(C^⊥) = 𝔗_cl(C)^⊥`**, by induction: at atoms `Wg = Wu^⊥` (Lemma 0) and `Wu = Wg^⊥` (`gen^⊥⊥⊥ = gen^⊥`); `𝔗_cl((C⊗D)^⊥) = 𝔗_cl(C^⊥ ⅋ D^⊥) = 𝔗_cl(C⊗D)^⊥` by definition; and `𝔗_cl((C⅋D)^⊥) = 𝔗_cl(C^⊥⊗D^⊥)`, which is a biorthogonal, hence `= 𝔗_cl(C^⊥⊗D^⊥)^⊥⊥ = 𝔗_cl(C⅋D)^⊥`.

**The gluing lemma.** If `A ∈ 𝔗_cl(C)` and `B ∈ 𝔗_cl(D)`, then `A + B⁻` (and symmetrically `A⁻ + B`) lies in `𝔗_cl(C⅋D)`. [hand: agent S; written out here, this report; checked by the coordinator]
Since `𝔗_cl(C⅋D) = (𝔗_cl(C)^⊥ ⊛ 𝔗_cl(D)^⊥)^⊥`, it suffices that `A + B⁻ ⊥ G ⊛ J` for all `G ∈ 𝔗_cl(C)^⊥` and `J ∈ 𝔗_cl(D)^⊥`. We know `A ⊥ G` and `B ⊥ J`. Links occur only between rays at one site, and the sites of `C` and of `D` are disjoint, so gluing two unions at a merged star adds no link and keeps H3. Under H3 and finitely many classes, an anchored union has exactly one class, which is the whole (acyclic) component of the anchor-bearing star, and every other component yields no class (a *failing* component).
- **First half: `(A + B⁻)⁻ = A⁻ + B⁻` against `G ⊛ J`.** In `A⁻ ⊎ G` the unique class is the component `K_C` of `G`'s petiole; in `B⁻ ⊎ J` it is the component `K_D` of `J`'s petiole. In the glued union the merged petiole joins them: `K_C ∪ K_D` sharing one vertex is a tree (G2). Its equations are those of `K_C` and of `K_D`, on disjoint variables (the merged petiole's rays from `G` and from `J` were renamed apart), so solvable. It has no free site ray and one `⚓`. The other components of both unions are unchanged and still fail. So there is exactly one class.
- **Second half: `(G ⊛ J)⁻` against `A + B⁻`.** In `G⁻ ⊎ A` the unique class is the component `K` of `A`'s petiole; in `J ⊎ B⁻` it is the component `K′` of `J`'s petiole. The merged star `P⁻ = G⁻'s petiole ∪ J⁻'s petiole` carries no `⚓`.
  - If `G`'s former petiole lies in `K`, the component of `A`'s petiole in the glued union is `K ∪ K′⁻`, sharing `P⁻`: a solvable tree, complete, with one `⚓`. The other components still fail.
  - Otherwise it lies in a failing component `F` of `G⁻ ⊎ A`, and `K` is unchanged, still a class with one `⚓`. The new component `F ∪ K′⁻` yields no class: any correct saturated diagram over it has a vertex over `F` (a saturated connected diagram with a vertex over the tree `K′⁻`, every ray of which is linked, reaches a vertex over `P⁻`), and restricting it to the vertices and edges over `F` gives correct saturated diagrams over `F` (subsets of solvable equations are solvable; ports over `F` are used exactly as before), which do not exist.
  So there is exactly one class. ∎

**Generated tests lie in the closure.** For every formula `E`, the generated tests of `E` (generic and typed) lie in `𝔗_cl(E)`. By induction: wires lie in `Wu` and `Wg`; `G ⊛ J ∈ 𝔗_cl(C) ⊛ 𝔗_cl(D) ⊆ (·)^⊥⊥`, since `S ⊆ S^⊥⊥`; and `⅋` is the gluing lemma. In particular `𝔗_gen ⊆ 𝔗_cl`, so `Des_cl ⊆ Des_gen` and `Pass_cl ⊆ Pass_gen`.

**Necessity: `Pass_cl ⊆` MLL nets** [hand: checked]. The generic generated tests of `Γ` and of every `Γ[v]` lie in the closure. So B4 and Lemma D apply (generic tests at `Γ`), and L2, Lemma S and P2 apply (generic tests at `Γ[v]`, through L1, which needs only balance of those tests). Theorem P's (⇒) goes through unchanged.

**(S1) Balance** [hand: agent S]. Every `K ∈ 𝔗_cl(C)` holds each leaf exactly once, with no internal links and no plain-only stars. *Proof.* A generic generated test `T` of `C^⊥` lies in `𝔗_cl(C^⊥) = 𝔗_cl(C)^⊥`, so `K ⊥ T`, hence `K⁻ ⊥ T`; Lemma G with the generic side `T` gives the claim, and makes `K⁻ ⊎ T` a single tree. ∎

**(S3) The upper bound** [hand: agent S]. The star partition `P_K` of every `K ∈ 𝔗_cl(C)` lies in `Sw(C^⊥)^⊥`: for each switching of `C^⊥`, the tree of (S1)'s proof is `G(P_K, Q)`. (The lower bound `Sw(C) ⊆ GP(C)`, the star partitions of closure guardians, holds because generic generated tests lie in the closure.)

**Lemma K** (any arity ≥ 1) [hand: agent S; checked as part of (S4)]. Take a proof structure whose axiom cells have any arity, with a cut between `A⊗B` and `A^⊥⅋B^⊥`, and replace it by the cuts `(A, A^⊥)` and `(B, B^⊥)`. If every switching graph was a tree, so is every switching graph of the result.
1. Fix a switching `σ′` of the result, and let `G₀` be its graph without the two new cut nodes.
2. Extend `σ′` by switching the removed `⅋` to `A^⊥`. The old graph is `G₀` plus the path `⊗`–cut–`⅋`, with edges from `⊗` to `A` and `B` and from `⅋` to `A^⊥`. Contracting the path (G1) gives `G₀` plus one vertex adjacent to `A`, `B` and `A^⊥`, a tree. By (G3), `G₀` has exactly three components, containing `A`, `B` and `A^⊥` one each.
3. Switching the removed `⅋` to `B^⊥` instead puts `A`, `B` and `B^⊥` in three different components; so `B^⊥` lies in `A^⊥`'s component.
4. The new cuts join `A` to `A^⊥` and `B` to `B^⊥`: each joins two different components, so the result is a tree.
5. The arity of the cells is never used, and the case with `⊗` and `⅋` exchanged is symmetric. ∎

**(S4) The partition duality `D_hard`: `Sw(F^⊥)^⊥ ⊆ Sw(F)^⊥⊥`** [hand: agent S; checked].
1. Take `R ∈ Sw(F^⊥)^⊥` and `T ∈ Sw(F)^⊥`, and read them as axiom cells on the leaves of `F^⊥` and of `F`.
2. Contracting the components of a switched formula tree (disjoint subtrees) maps each switching graph onto `G(R, Q)` and preserves being a tree both ways. So both structures are switching correct.
3. Cut their conclusions: each switching graph is two trees joined through the cut node, a tree (G2).
4. Apply Lemma K until every cut is atomic. The final structure has no `⊗` or `⅋` left; its graph is `G(R, T)` with each edge subdivided by the two leaves and the cut. It is a tree, so `R ⊥ T`. ∎

**The easy half: `Sw(F^⊥) ⊆ Sw(F)^⊥`** [hand: this report; checked by the coordinator]. By induction: at a literal both partitions are `{{ℓ}}`, and `G` is one edge. For `F = C⊗D`, a partition of `Sw(F)` fuses the root blocks of `Q_C` and `Q_D`, and one of `Sw(F^⊥) = Sw(C^⊥⅋D^⊥)` is a union `Q′_C ∪ Q′_D`; the graph is `G(Q′_C, Q_C)` and `G(Q′_D, Q_D)`, trees by induction, glued at the fused root vertex (G2). `F = C⅋D` is symmetric. Taking orthogonals, `Sw(F)^⊥⊥ ⊆ Sw(F^⊥)^⊥`; with (S4), **`Sw(F^⊥)^⊥ = Sw(F)^⊥⊥`**.

**(S5) The product lemma** [hand: agent S; written out here, this report; checked by the coordinator]. Let `X = X₁ ⊔ X₂` with `X₁ ≠ ∅`, `R` a partition of `X`, and `s` a partition of `X₂`. Let `F` be the graph on the blocks of `R` and of `s`, with one edge per element of `X₂`. Let `R^s` be the partition of `X₁` putting two elements together when their `R`-blocks lie in one component of `F`. Then for every partition `t` of `X₁`: `R ⊥ t ∪ s` exactly when (a) `F` is a forest, (b) every component of `F` contains an `R`-block meeting `X₁`, and (c) `R^s ⊥ t`.
- *Proof.* `G(R, t ∪ s)` is `F` plus the `t`-blocks, with one edge per element of `X₁`. If `F` has a cycle, so does the whole. A component of `F` with no element of `X₁` is a component of the whole, which has others since `X₁ ≠ ∅`. Otherwise contracting the components of `F` (G1) gives `G(R^s, t)`. ∎
- *Consequence.* `R ∈ (S₁ × S₂)^⊥` exactly when, for every `s ∈ S₂`, (a) and (b) hold and `R^s ∈ S₁^⊥ = S₁^⊥⊥⊥`; and the same characterises `R ∈ (S₁^⊥⊥ × S₂)^⊥`. So `(S₁ × S₂)^⊥ = (S₁^⊥⊥ × S₂)^⊥`, and by iterating over the factors, `(∏ S_j)^⊥ = (∏ S_j^⊥⊥)^⊥`.

**(S6) Linkings are orthogonal to closure tests** [hand: agent S + classical: Danos–Regnier; written out here, this report; checked by the coordinator]. Let `G = G_k + Σ_{j≠k} G_j⁻` be a closure test of `Γ`. Its star partition is `∏_j P_{G_j}`, and by (S3) and (S4), `P_{G_j} ∈ Sw(C_j^⊥)^⊥ ⊆ Sw(C_j)^⊥⊥`. A cut-free net's linking `P_π` lies in `Sw(Γ)^⊥ = (∏_j Sw(C_j))^⊥` by Danos–Regnier, which equals `(∏_j Sw(C_j)^⊥⊥)^⊥` by (S5). So `P_π ⊥ P_G`. ∎

**(S7) Payloads** [hand: agent S; checked; the step "every leaf is linked" is this report's, checked by the coordinator]. Let `G` be as in (S6) and `π` a cut-free net. The union `V_π ⊎ G` has one link per leaf (`V_π`'s payloads are variables), so by (S6) its dependency graph is the tree `G(P_π, P_G)`, with each star once, and H3 holds by (S1). Correctness is the solvability of `E = {x_a ≐ u_λ}`, one equation per leaf, `x_a` the variable of the axiom at `λ` and `u_λ` the guardian's payload there.
1. **Standardisation apart.** Variables are local to stars: the stars of different `G_j`, and the stars within one `G_j`, are renamed apart. (Within one star of a closure guardian, rays may share variables; that is what the next point controls.)
2. **Joint typeability, and distinct negative variables.**
   - The typed generated tests `T` of `C_j^⊥` lie in `𝔗_cl(C_j^⊥) = 𝔗_cl(C_j)^⊥`, so `G_j⁻ ⊥ T`. Both hold each leaf once with no internal links ((S1), Lemma B), and `P_{G_j} ⊥ P_T` by (S3). By Lemma L, every leaf is linked and the whole system of the union is solvable.
   - With the test carrying `i_λ·Z_λ` at every leaf (in `Wu` and in `Wg`), this makes `{u_λ ≐ i_λ·Z_λ}` solvable; each `Z_λ` occurs once, so its most general unifier `ψ_j` exists and acts star by star.
   - With tests carrying pairwise distinct ground terms `i·g_μ` at the negative leaves `μ` of `C_j` (where `C_j^⊥` has a positive literal, tested by `Wu`) and `i·Z` elsewhere: if `Z_μψ_j` had a head symbol, a ground `g_μ` of another head would make the system unsolvable; if `Z_μψ_j = Z_μ′ψ_j` for `μ ≠ μ′`, two distinct grounds would clash. So each `Z_μψ_j` is a variable `w_μ`, and these are pairwise distinct.
3. **The reduction.** Let `ψ = ∪_j ψ_j`, acting on disjoint sets of variables. For an axiom on a negative leaf `ν` and a positive leaf `ν̄` of one atom `i`, `Eψ` contains `i·w_ν ≐ i·T_ν̄` with `T_ν̄ = Z_ν̄ψ`. So `Eψ` is equivalent to `E′ = {w_ν ≐ T_ν̄}`, and a solution of `E′` composed with `ψ` solves `E`. Each `w_ν` is the left side of exactly one equation. Since `ψ` acts star by star, a variable `w_μ` can occur in `T_ν̄` only if `μ` is a negative leaf of the star `τ(ν̄)` holding `ν̄`. (Other variables of `T_ν̄` are left sides of no equation, and impose nothing.)
4. **No dependency cycle.** `E′` is solvable unless the relation `ν → ν′` (`w_ν′` occurs in `T_ν̄`) has a cycle. Take a shortest one, `ν₀ → ν₁ → … → ν_k = ν₀`. It gives the walk `τ(ν̄₀) –ν₁– a(ν₁) –ν̄₁– τ(ν̄₁) –ν₂– … –ν₀– a(ν₀) –ν̄₀– τ(ν̄₀)` in `G(P_π, P_G)`, whose vertices are axioms `a(·)` and guardian stars `τ(·)` and whose edges are leaves. Its edges are pairwise distinct leaves (the `ν`'s are distinct negative leaves, the `ν̄`'s their distinct partners), so it is a closed trail; for `k = 1` it is a double edge. A tree has none. ∎

**(S8) The strict pole.** The union satisfies H3 and its tree uses each star once, so `⚓` occurs once.

**(S9) Instantiation.** The closure tests of `Γ[v]` are balanced by (S1), so L1 applies. Soundness at `Γ[v]` for `V_{π[v]}`, by (S6)–(S8), transfers to `V_π ⊎ π_v(G)`.

**Conclusion.** `Pass_cl` is exactly the MLL nets, under both poles, and composition holds in I_cl unconditionally. ∎

**The exact closure, `GP(F) = Sw(F)^⊥⊥`** [hand: this report; checked by the coordinator]. Agent S's (S2) states that a guardian with fresh variables is at least as orthogonal as the original, that the closure is closed under moving `⚓` to another block, and a recursion for `GP`. The records do not prove these steps in detail, and soundness above does not use them. They follow from (S3) and (S4):
- `GP(F) ⊆ Sw(F^⊥)^⊥ = Sw(F)^⊥⊥` by (S3) and (S4).
- Conversely, let `P ∈ Sw(F)^⊥⊥` and let `gen_P` be the generic guardian with star partition `P`, `⚓` in any block. For `J ∈ 𝔗_cl(F)^⊥ = 𝔗_cl(F^⊥)`, `P_J ∈ Sw(F)^⊥ = Sw(F^⊥)^⊥⊥` by (S3) and (S4) for `F^⊥`, so `P ⊥ P_J`. Both unions `gen_P⁻ ⊎ J` and `J⁻ ⊎ gen_P` then have the tree `G(P, P_J)` as dependency graph (every leaf links, `gen_P` being generic), with solvable equations (a generic side), so each has one class, with one `⚓` and no free site ray. So `gen_P ∈ 𝔗_cl(F)`, whichever block holds `⚓`.
- The same argument gives: if `K ∈ 𝔗_cl(F)`, the guardian obtained from `K` by fresh variables lies in `𝔗_cl(F)`.

### A.13 The H3 results

The setting is PI⚓ with the strict pole and H3 dropped from every orthogonality (§7). Statuses as in §7.

**The tree lemma.** The unique class, being a correct saturated diagram, has no edge on a cycle (a loop and a parallel edge included), or `not_finiteClasses_of_onCycle` [Lean main], which needs no H3, gives infinitely many classes. So it is a finite tree.

**The root-block lemma.** Fix a switching `s` of `Γ`. The generated tests `G_{s,k}` (formula `k` keeps `⚓`) differ only in which formula's root block carries `⚓`. `⚓` never links and is never needed for saturation, so `D ⊎ G_{s,k}` has the same diagrams, classes and equations for every `k`. If `D ∈ Des(Γ)`, there is one class `𝒦_s`, the same for every `k`, and for each `k` it contains exactly one `⚓`, carried by formula `k`'s root block. So each root block occurs exactly once in `𝒦_s`.

**Free correctness.** Against a generic test, every equation of a variable design is between variables, so every saturated diagram is correct.

**Theorem A1 (atoms, R01).** At a positive leaf `λ` of atom `i`, with `g₁ = [+λ(X), ⚓]` and `g₂ = [+λ(i·Y), ⚓]`: `J ∈ gen^⊥` exactly when `J = [−λ(u), ⚓, padding] ⊎ Z` with `u` unifying with `i·Y` and every star of `Z` in no class of the four unions `g_k⁻ ⊎ J` and `J⁻ ⊎ g_k`.
- **(i) `g⁻ ⊎ J`,** `g⁻ = [+λ(X)]`. Its unique class `𝒦′` is a tree with the petiole `J₀` once. Suppose `𝒦′` has an *internal* edge `e`, between a positive and a negative ray of `J`. Removing `e` splits `𝒦′` into `T₊` and `T₋`. Reclose `T₋` by linking the freed negative port to a fresh copy of `g⁻`; the result is correct (the new equation has the fresh variable `X`) and saturated, so it is a class. If `J₀ ∈ T₊`, it is a class without `⚓`. If `J₀ ∈ T₋`, it is smaller than `𝒦′`, or the same size with `g⁻` in place of a one-ray star of `J`, so not isomorphic to `𝒦′`. Either way there are two classes, or the class lacks `⚓`. So `𝒦′` has no internal edge. Then `J₀` has no positive ray: it could link only to a negative ray of `J` (an internal edge) or stay free as a site ray. So `𝒦′` is `J₀` with one copy of `g⁻` per negative ray.
- **(ii) `J⁻ ⊎ g`.** Its unique class `𝒦` has exactly one `⚓`, so contains `g` once. An internal edge, cut and reclosed with a fresh `g`, gives either a class with one `⚓` and fewer vertices (if the old `g` lies on the positive side) or a class with two copies of `g` (if on the negative side); under the strict pole any second class is fatal, whatever its anchor count. So `𝒦` has no internal edge, and since `g` occurs once, `𝒦 = {g, J₀⁻}` with `J₀` holding a single negative ray. Indeed `J₀⁻` with one `g` per negative ray is a class, with as many `⚓` as negative rays.
- So `J₀ = [−λ(u), ⚓]` plus padding. Any other star found in a class would make a second class, so every star of `Z` is dead. `g₂` forces `u` to unify with `i·Y`. The converse is direct. ∎

**Dead stars exist.** Take `J = [−λ(i·Y′), ⚓] ⊎ γ` with `γ = [+λ(l·V), −λ(V)]`.
- `l·V` does not unify with `i·Y′` (index numerals are `r` or have head `·` with first argument `l·…`, never the constant `l`), and `g⁻`'s ray is positive. So `γ`'s positive ray can link only to negative rays of copies of `γ`.
- In a finite saturated diagram containing a copy of `γ`, each copy's positive port is linkable, hence used, by the negative port of a copy of `γ`; ray-injectivity makes this a permutation of the copies. Around each cycle the equations give `V = l·V`, which fails the occurs check. So no correct diagram contains `γ`: it is dead, and `J ∈ gen^⊥`.
- `g⁻`'s ray has two partners, `J`'s wire and `γ`'s negative ray, so the union violates H3. ∎

**Neutrality** [hand: agent S; written out here, this report; argument checked by the coordinator]. Let `D` be a polarised design that holds every leaf (every polarised member of `Des` does, by D3 below), and `G` a generated test whose atomic parts carry dead stars. Suppose a class `δ` of `D ⊎ G`, or of an instantiation union, contains a vertex over a dead star `ζ` of the atomic guardian at leaf `λ` (all of `ζ`'s rays sit at `λ`). Keep, from `δ`, the component of `ζ` in the subgraph of the edges at site `λ`. Relabel its vertices: each vertex over a star of `D` becomes one generic one-ray plug `[s(λ)λ(X)]` per ray used at `λ` (polarisation makes `s(λ)` the plug's sign, so the plugs are copies of `g⁻`); each vertex over the test star that holds the clean wire at `λ` becomes the wire itself. In an instantiation union, the side markers keep the rays coming from `λ·l` apart from those from `λ·r`, so the part from one side, with the marker stripped, lives at the atomic union of that sub-leaf.
- The result is a diagram of the atomic union `g⁻ ⊎ J`: every kept edge is a link there.
- It is correct: its equations are a subset of `δ`'s, with some payloads replaced by fresh variables.
- It is saturated: a port of `ζ` or of the wire that is linkable in `g⁻ ⊎ J` is linkable in the full union too (`D` holds `λ` with variable payloads of the member sign), so it was used in `δ`, by an edge at `λ`, which is kept; plug ports are used by construction.

So it is a class of `g⁻ ⊎ J` containing `ζ`, contradicting deadness. Hence garbage lies in no class, and saturation is unaffected for the same reason; a test with garbage has the same classes as the clean test. ∎ **[gap]** (minor): the case of dead stars in the superego `gen^⊥⊥` of a negative leaf, whose existence is itself Open, would need the same argument with the plug `[−λ(X)]` and deadness relative to the generic wire of `gen^⊥`; the records do not treat it.

**Lemma D1 (no absent blocks)** [hand: agent S; the coordinator checked the outline only]. Let `D` be a variable design in `Des` without H3. For every switching `s`, every block of the generic test `G_s` occurs in `𝒦_s`. The recorded argument:
- Let `Out` be the leaves of absent blocks. At `Out` leaves, consider the balance: member-sign occurrences equal test-sign occurrences plus block ports.
- *Case 1:* a nonnegative solution uses an absent block. Assemble it, plugging rays at other leaves with copies of half-trees of `𝒦_s`, to get a class containing an absent block: a contradiction.
- *Case 2:* otherwise Farkas's lemma gives weights `y` on `Out` with every star's weighted net holding `≥ 0` and every absent block's weight sum `≤ −1`. Take an absent block `B₀` of minimal depth and toggle the pars on its path, giving a switching `s′`. `B₀` joins a root block, other absent blocks stay blocks, and only present blocks are split. In `𝒦_{s′}`, the sum `Σ_{Out} y_ν·c_{s′}(block of ν)` is `≥ 0` from the star inequalities, but `≤ −c(root block) = −1` after regrouping by absent blocks: a contradiction.
- **[gap]** The records give only this outline. Missing: the precise linear system whose solutions are the balance conditions; how a nonnegative solution is assembled into a correct saturated diagram in Case 1; and the regrouping that yields the final inequality in Case 2. The coordinator checked the outline, not these steps, and this report does not supply them.

**Lemma D2 (no absent stars)** [hand: agent S]. Every star of `D` occurs in `𝒦_s`: graft half-trees of `𝒦_s` onto its rays, block sides onto member-sign rays and design sides onto test-sign rays, to build a class containing it, which by uniqueness is `𝒦_s`. **[gap]** The records state the grafting in one line; the construction of the grafted diagram and the proof that it is correct and saturated are not written out.

**Theorem D3 (polarised designs)** [hand: agent S; checked given D1 and D2; a reported result with an incomplete proof record, since D1, D2 and neutrality at negative leaves are not complete here]. A polarised design `D` lies in `Des` without H3 exactly when it lies in `Des` with H3.
- (⇒) Let `λ` be a leaf, and choose a switching `s` putting `λ` in its formula's root block `R`. By the root-block lemma `R` occurs exactly once in `𝒦_s`. `R`'s ray at `λ` must be linked (no site ray in the residual), and every ray of a `D`-vertex at `λ` must be linked; by polarisation these rays have the member sign, so they link only to `R`'s ray. Ray-injectivity makes these links a bijection, so `D`-rays at `λ` occur exactly once in `𝒦_s`, counted over vertices. By D2 every star of `D` occurs. So exactly one star of `D` holds `λ`, with one ray. Then `D` holds each leaf exactly once, the unions with clean generated tests satisfy H3, and Lemma A applies; typed tests change nothing.
- (⇐) Under H3, `D` holds each leaf once (B4). The tests without H3 are the clean generated tests plus dead stars (A1, and their compounds), which are neutral against polarised designs; against clean tests the unions satisfy H3 and the verdicts are those with H3. ∎

**The internal-link design** `D_int` on `⊢ X⊗Y, X^⊥, Y^⊥` (leaves `x`, `y`, `x̄`, `ȳ`) [computed; checked by the coordinator by hand]: `[+x(v)]` and `[−x(w), +y(w), −x̄(w), −ȳ(w)]`. Against a generic test (the fused star `B = [−x(Z₁), −y(Z₂)]`, the wires at `x̄` and `ȳ`, one of them keeping `⚓`):
- the ray `+x(v)` has two partners, the internal `−x(w)` and `B`'s `−x(Z₁)`;
- a saturated diagram containing the second star must use its `−x` port (a copy of `[+x]`) and `B`'s `−x` port (another copy of `[+x]`), and its `+y` port (`B`); a second copy of the second star would need a second `B`, and the two pairs could only be joined through a one-ray star, which is impossible. So the unique class is the six-vertex tree `{[−x,+y,−x̄,−ȳ], B, [+x], [+x], [+x̄], [+ȳ]}`, with solvable variable equations and one `⚓`.

So `D_int ∈ Des` (untyped, under both poles), with `x` held twice. It fails at `⅋⊗` and `⅋⅋` [computed].

**R11: outcome (A)** [hand: agent S; argument checked; computed; the design half uses D3, so this is a reported result with an incomplete proof record]. Role-assigned links join only the two objects of a union, never an object to itself. So no object has internal links, and a star like `γ` cannot link its own copies: its positive and negative rays belong to one role. Then case (i) of A1 leaves only the wire, so `gen^⊥ = Wu` and `gen^⊥⊥ = Wg` exactly; generated tests satisfy Lemma B; and a design's rays all take role 1, so every design is effectively polarised and D3 gives B4. So every test, and every design against its tests, satisfies H3. This concerns the formula interpretation; the instantiation unions permit reuse by design.

---

## Appendix B. Source provenance

### B.1 The records on #58

All on issue #58 of synthetic-research/transcendental-syntax. Where a record was corrected later, the correction is made in place with a dated note, and the correction wins.

| Record | Comment |
|---|---|
| Next-direction proposal (review 16's outline) | 7193803233 |
| Amended plan (reviews 17–18): seven conditions, switch rules | 7194262616 |
| Milestone 1 results | 7197397598 |
| Review 19 | 7197564656 |
| Proof records: T3, M2.9 (agent A's version), C1, C2 | 7197822935 |
| C-a4: the four regimes | 7198671844 |
| The linear-sector probe | 7199501107 |
| Review 20 | 7200304227 |
| D2 task 1: saturation | 7201121888 |
| M2.9's converse by hand | 7201175353 |
| D2 task 2: R11° against R11 | 7201271681 |
| D2 tasks 3–4: reuse, the H-PI⚓ candidate, P_basis, C1's residual case | 7201644126 |
| The forgetful map | 7201809465 |
| D2 task 5: Theorem P by hand | 7202004798 |
| M2.9 in Lean | 7202126526 |
| Review 21 | 7209054656 |
| P_inst Established (verification) | 7209521599 |
| The mechanism map and ablations (a), (b) | 7209633895 |
| Review 22 | 7209999813 |
| Composition, I_cl necessity, ablations (c)–(f) | 7210000101 |
| Review 23 | 7210318178 |
| Review 24 | 7210437939 |
| Proposition F, exact covers, single-atom steps | 7210638619 |
| I_cl's soundness | 7210890680 |
| Review 25 | 7211001331 |
| H3 under the strict pole; I_cl proof records; generalised calculi | 7211740014 |
| Phase report draft | 7211799276 |
| Review 26 | 7211902964 |
| The evidence branch | 7212008149 |

### B.2 Result by result

| Result | By | Records | Checked |
|---|---|---|---|
| κ-invariance, T1, T2, T3 | agent C | 7197397598, 7197822935 | the coordinator (T3 in full) |
| T8, T4(e), block-fusion composition | agent C | 7197397598 | — |
| M3 reference rows | agent A | 7197397598 | 174 declarations elaborated; the MIX counting argument checked |
| M2.1–M2.8, sub-sector calculi, grade profiles | agent A | 7197397598 | M2.1's mechanism; M2.4 |
| Theorem A, C1, C2 | agent D | 7197397598, 7197822935 | Theorem A's premises; C1 in full; C2's statement |
| H-PI refuted | verifier E | 7197397598 | the saturation lemma |
| M5 survey | agent B | 7197397598 | quotations spot-checked |
| C-a4 regimes | agent R | 7198671844 | the points marked in §2.5 |
| The linear-sector probe | agent L | 7199501107 | builds, axioms, an independent fibre script |
| Saturation, R11° vs R11, reuse, C1's residual case | agent S | 7201121888, 7201271681, 7201644126 | the points marked in §2.5 and §2.7 |
| M2.9 by hand and in Lean | agent M (agent S's test for case 1) | 7201175353, 7202126526 | the hand proof; the Lean build and axioms at cc00813 |
| The forgetful map | agent M | 7201809465 | composition, the fibre as an orthogonal, the non-surjectivity example |
| Theorem P | agent S; verifier V | 7202004798, 7209521599 | §4.2 |
| Lemma P2 | verifier V | 7209521599 | the coordinator |
| Mechanism map, ablations | agent S | 7209633895, 7210000101 | the coordinator |
| Composition | agent S, with agent M's path lemma | 7210000101 | the coordinator |
| Strict-anchor corollary | the coordinator; written up by agent S | 7210318178, 7210638619 | the coordinator |
| Proposition F, exact covers | agent S, from the coordinator's sketch | 7210318178, 7210638619 | the coordinator |
| Bounds, reduction, small values | review 24; agent S | 7210437939, 7210638619 | the coordinator and agent S |
| Single-atom steps | agent S | 7210638619 | the coordinator |
| I_cl | agent S | 7210000101, 7210890680, 7211740014 | necessity, (S4), (S7) |
| Generalised calculi (closure) | the coordinator's sketch; agent S | 7211001331, 7211740014 | agent S |
| H3 results | agent S | 7211740014 | §7 |

### B.3 External sources

Only texts that were read are quoted. "Read by" names who read the text; the coordinator checked the passages marked.

| Source | Version | Read by | Used for |
|---|---|---|---|
| J.-Y. Girard, *Transcendental Syntax I* (TS I) | revised 25 June 2016 | agents D and S; the coordinator checked §4.1 | §2.2 p. 7 (uniform stars); §2.3 p. 8 (normal form, reuse); §2.4 pp. 8–9; §4.1 pp. 11–12 (cancelling ordeals, quoted in §4.3) |
| J.-Y. Girard, *Transcendental Syntax IV* | author PDF, 24 January 2022 | agent D (renders of pp. 10–12) | フ and ヲ as self-dual behaviours |
| J.-Y. Girard, *ヲ, clef de voûte logique* | revision dated 24 novembre 2026, 43 pp.; review 19 notes an earlier public version of 19 June 2024 | agents R, S; the coordinator checked Déf. 1 | Déf. 1 (stars), Def 3 p. 10, Def 4 p. 11, Defs 7–9 and Prop 1 pp. 12–13, Def 11 p. 13, Def 12, §4.2 pp. 27–28, Prop 5 p. 28 |
| B. Eng and T. Seiller (ES2022), *Multiplicative linear logic from a resolution-based tile system* | arXiv 2207.08465v1 | agent S; the coordinator checked | Def 2.19 p. 13, Fig. 13(b) p. 13, Def 2.23 p. 15, Notation 2.26 and Def 2.27 p. 17, Def 5.1 p. 44 (⊥fin, ⊥1, ⊥R) |
| B. Eng and T. Seiller (ES2020), *Stellar resolution: multiplicatives* | arXiv 2007.16077v1 | agent S; the coordinator checked | Def 23 p. 5, Notation 26 p. 6, Examples 14 (p. 4) and 28 (p. 6) |
| B. Eng, *An exegesis of transcendental syntax* (thesis) | HAL tel-04179276v2 | agent S (agent B's copy) | §49.23 p. 237, §49.41–42 p. 244, §50.3–50.7 pp. 248–250, §51.6–51.9 pp. 252–253, Thm 51.16 p. 257, §51.19 p. 258, §52.6 p. 260 |
| M. Acclavio and R. Maieli, CSL 2020, LIPIcs 152, 6:1–6:16 | — | agent S, in full | Defs 2, 4, 26, 31, 35, 37, 40; Prop. 46; Thms 22, 23; pp. 6:2, 6:9–6:15 (§6.2) |
| R. Maieli, APAL 170(11), 2019 | — | **not read** (the repository refused automated access) | cited by Acclavio–Maieli for the duality |
| V. Danos and L. Regnier, 1989 | — | **not read** | the duality and Prop. 46, credited there |
| P. Frankl and A. Kupavskii, *Partition-free families of sets* | arXiv:1706.00215v1 | agent S, pp. 1–2 | definition, Theorem 1 (Kleitman, as stated), Example 1, Theorem 2 |
| D. J. Kleitman, J. Combin. Theory 5 (1968) 235–237 | — | **not read** | cited by Frankl–Kupavskii |
| P. Frankl, Period. Math. Hungar. 8 (1977) 29–31 | — | title only | — |
| L. T. D. Nguyễn | arXiv 1901.10247v4 | the M5 survey (agent B), as relayed in the records and in agent D's report | Thm 2.14 (Fleury–Retoré's criterion and sequentialisation, as stated there) |
| Fleury and Retoré | — | **not read directly** | through Nguyễn and Blute–Scott |
| R. Blute and P. Scott, *Linear Läuchli semantics* | — | agent M | §2.1 Thm 2.3, §2.2 |
| D. Hughes, *Simple free star-autonomous categories and full coherence* (2012) | — | agent M | §3.1, Props 1 and 3 |
| Ragot, Seiller and Tortora de Falco (RST) | arXiv 2411.17486v1 | agents B, D | P_basis's setting; M5 |
| Phase semantics, interaction graphs, Ludics, hypermaps | as cited in the multiplicative corrections note | agent B | M5 (§3.1, T8) |

---

## Appendix C. Computational evidence

### C.1 The branch

- **Branch:** `research/c3-foundational-evidence`, first pushed at 90acfeb (tree 30ba9a4), branched from `main` 02af312. At 3b58c28 (tree de6e969) one superseded row of the manifest was corrected ("pairwise coverage needed", now "sufficient, not necessary"). The scripts and outputs are the same at both commits. Not meant to be merged; nothing in it runs in CI.
- **Content:** 244 files, about 1.9 MB, under `evidence/foundational/`: the scripts, their recorded outputs, the Lean check files and the agents' relayed reports.
- **Manifest:** `evidence/foundational/README.md`. It gives how to run, the repository states, a folder table, the counterexamples that changed claims, and the limitations.
- **How to run:** standard-library Python 3 (the runs used 3.14.0), from the repository root, `python3 -I evidence/foundational/<folder>/<script>.py [arguments]`. Recorded outputs are the `.out` and `.txt` files next to each script. Lean check files run with `lake env lean <file>` in a worktree of `research/c3-linear-sector` after `lake build Probe`; the recorded output for cc00813 is `coordinator-checks/lean/axioms-cc00813.txt`.

**These are finite checks.** They can refute a claim, not establish one. Every result called Established rests on a hand proof or on Lean.

### C.2 Folders

| Folder | Who | Phase item |
|---|---|---|
| `agentA/` | agent A | M3 reference rows; M2 sub-sectors (separation, closure, sub-sector checks) |
| `agentB/scripts/` | agent B | M5 survey checks |
| `agentC/` | agent C | M1: census of poles and local sets, T1–T3, T8, block fusion |
| `agentD/` | agent D | M4: one Lean scratch check |
| `agentE/` | verifier E | the refutation of H-PI |
| `agentL/` | agent L | the probe's check files, axiom list, fibre computations |
| `agentM/` | agent M | M2.9 by hand (evaluator validated against Lean), the forgetful map, the Lean phase |
| `agentR/` | agent R | the regimes: approved definitions, checks, final report |
| `agentS/` | agent S | saturation, R11°, reuse, Theorem P, mechanism map and ablations, Proposition F, exact covers, single-atom steps, I_cl, H3 |
| `agentV/` | verifier V | an independent model (`vmodel.py`, `vformulas.py`, `vcheck.py`) and its probes |
| `coordinator-checks/` | the coordinator | Lean verification of the probe and M2.9; fibre checks; families; anchor multiplicity; the extremal brute force |
| `reports/` | relayed reports | agents A, C, D (with addendum), verifier E |

### C.3 Runs behind the claims of this report

| Claim | Script and output | Scope |
|---|---|---|
| T3 | `agentC/` (core `regcore.py`) | 0 disagreements for tree and forest up to 7 leaves |
| M2.8 closure | `agentA/subsector_check.py`, `lin_closure.py` | about 14 million cut pairs |
| Probe fibres | `agentL/fibres.py`; `coordinator-checks/fibres-check/check.py` | three families: 3007, 6741 and 5709 linkings |
| M2.9 case (b) gap | `coordinator-checks/fibres-check/caseb.py` | 2,316 of 13,392 fibre-mate pairs uncovered by agent A's case (b) |
| M2.9 separation | `agentM/m29.py`, `run_m29.py`, `m29_s.py`, outputs `all*.out`, `s_all*.out`; validation `validate.py`, `v123.out`, `v4.out`, `v5.out` | about 8.7 million pairs; evaluator validated on 169,924 and 179,972 checks against Lean |
| The forgetful map | `agentM/phase2.py`, `p2_comp*.out`, `p2_char*.out` | about 1.7 million composites |
| H-PI refuted | `agentE/hpi_check.py`, `hpi_general.py` | exhaustive on the cases reported |
| Theorem P | `agentV/vcheck.py`, `vl1.py`, `vcycle.py`, `vuntyped.py`, `vrand.py`, `run_*.txt`; `agentS/hpi_anchor*.py` | pass set = MLL nets on 19 sequents; untyped on 15 |
| Lemma T's gap | `agentV/vprobe1.py` | the witness `Φ₀` |
| Ablations | `agentS/abl_ab.py`, `abl_cde.py`, `abl_c*.py`, `abl_cd_strict.py`, `abl_c_strict2.py` | as stated in §4.7 |
| Anchor multiplicity | `coordinator-checks/scripts/anc.py` | 6 sequents |
| Families | `coordinator-checks/scripts/fam.py` (`rows3`, `typed2`, `typed2.out`); `agentS/fam_uniform.py`, `fam_extra.py` | 13 sequents (typed two-instantiation); 6 untyped families |
| Proposition F | `agentS/fam_propF.py`, `propF_typed.out`, `propF_untyped.out`, `undecided_diag.py` | 21 sequents; 426 bound-hit unions, all with a cyclic class |
| `f(1..4)` | `coordinator-checks/scripts/extremal.py`; agent S's independent brute force | exhaustive |
| Single-atom steps | `agentS/single_atom.py`, `single_*.out` | 13 sequents |
| I_cl duality | `agentS/icl_dual_check.py`, `icl_dual_check.out`; `icl_parts*.py` | 1,619, 275 and 137 shapes; 0 failures |
| H3 | `agentS/h3_atoms.py`, `h3_garbage_diag.py`, `h3_designs.py`, `h3_ilink.py`, `h3_mirror.py`, `h3_swap_pass.py`, `h3_r11.py` | bounds as in §7; some 5-ray searches unfinished |

### C.4 Limitations

- **Bounds.** Every computation is bounded (leaves, stars, rays, atoms, sequents, diagram search). "Undecided" means the search bound was hit.
- **Re-implementations.** The Python models re-implement the model's diagrams, classes and static saturation for these unions; they are not the Lean library. Verifier V's model counted a class as anchored when `⚓` occurred at least once (the repeated-anchor pole). Agreement with the library was spot-checked: agent M validated its evaluator against Lean.
- **Interrupted runs.** Some long runs were stopped and rerun with smaller bounds; only the reported bounds count.
- **Superseded claims.** Early reports contain claims corrected later (Appendix E).

---

## Appendix D. Lean declarations

### D.1 The research branch `research/c3-linear-sector`

Never merged; no PR. Namespace `TranscendentalSyntax.MLL.ProbeLinear`, files under `Probe/`. Branched from `main` 4f3b71d.

| Commits | Content |
|---|---|
| d8911b0 | items 1–2: definitions; closure under `~E`; the colour trees; M2.4 |
| d39a3ad | item 3: closure under the wired cut |
| d59c04f | item 4: the five composition entries |
| 0d9e531 | item 5: pairings, image and fibres |
| 3e6b510 (tree 16de64d) | item 6: G_lin; the probe's head |
| e5572a3 | M2.9, Lemma 2.1 |
| 2efe78b | M2.9, case 1 |
| cc00813 (tree 0d0409a) | M2.9, case 2 and the headline |

**Gates at cc00813** (checked by the coordinator in a separate worktree): `lake build Probe` (370 jobs), no `sorry`, `decide` or `native_decide`, and the headlines printed with axioms. All 57 headlines of `Probe/LinearAxioms.lean` use at most `propext`, `Classical.choice` and `Quot.sound`. Seven use only `propext` and `Quot.sound`: `LinClasses.of_presentationEquivalent`, `no_output_class_of_all_ends`, `linClasses_of_wireShaped`, `pairPart_splitStars`, `linEntries_congr`, `blocks_lin_iff_glin`, `pairPart_presentationEquivalent`.

**Headlines cited in this report.**

| Declaration | File:line | Statement, in words |
|---|---|---|
| `LinClasses`, `LinMember` | LinearSector.lean:44, :52 | each variable of a star exactly once of each sign; sign-tested with linear classes |
| `linNet_iff_linMember` | LinearSector.lean:134 | linear G-nets are the linear members |
| `orthogonal_colourTreeTest_iff_split` | LinearTests.lean:378 | `blank ⊎ colourTree` accepts a sign-tested member iff some class is split |
| `colourTreeTest_universe` | LinearTests.lean:396 | that test lies in the universe |
| `linMember_eq_neg` | LinearTests.lean:781 | `LinMember Θ = neg (placedSites Θ) (linAllTests Θ)` |
| `linMember_biorthogonal` | LinearTests.lean:794 | Lin is biorthogonally closed |
| `linMember_wiredCut` | LinearCut.lean:646 | Lin is closed under the wired cut (with `hMGU`) |
| `no_output_class_of_all_ends` | LinearCut.lean:515 | a class all of whose entries are wire ends gives no output |
| `linNet_fuse`, `linNet_act`, `linNet_identity` | LinearComposition.lean:137, :173, :179 | closure under fusion (`hMGU`), relocation, identities |
| `linP_rightStarUnits` | LinearComposition.lean:221 | Shulman's Def 7.2 with units, on the linear sector |
| `linCompP_eq_netCompE` | LinearComposition.lean:273 | C = E restricts to the sector |
| `tree_iff_forest_count` | LinearPairings.lean:279 | Euler for two partitions: tree iff forest, nonempty, and `edges + 1 = blocks` |
| `pairPart` | LinearPairings.lean:296 | the class (pairing) partition |
| `pairPart_le_starPartition`, `pairPart_linking` | LinearPairings.lean:309, :318 | the pairing refines the grouping and is a linking |
| `linMember_pairing_forest` | LinearPairings.lean:341 | a linear member's pairing is a forest with every dual witness partition |
| `linMember_iff_forest_count` | LinearPairings.lean:372 | the fibre criterion: forest with every `W` and `k⊗ + 1` blocks |
| `starCount_eq_one_of_noTensor` | LinearPairings.lean:427 | with no tensor, a sign-tested member has one star |
| `review19_example` | LinearPairings.lean:586 | the fused star is a linear member, the split stars are not members, same pairing |
| `linNet_gnetStatic`, `exists_glin_net` | LinearCalculus.lean:243, :250 | linear G-nets are the nets of cut-free G_lin derivations |
| `gLinAxiom_fuse`, `GLinProvCF.mix` | LinearCalculus.lean:314, :359 | MIX by axiom fusion |
| `gLinProvCF_iff` | LinearCalculus.lean:506 | cut-free G_lin proves exactly what MLL+MIX proves |
| `pairPart_presentationEquivalent` | ErasedSeparation.lean:74 | presentation equivalence keeps the pairing |
| `presentationEquivalent_of_partitions` | ErasedSeparation.lean:300 | equal star and class partitions give a presentation equivalence |
| `erasedEquivalent_iff_partitions` | ErasedSeparation.lean:314 | Lemma 2.1 |
| `tree_tqPart` | ErasedSeparation.lean:596 | the star partition is a tree with `tqPart` |
| `exists_test_of_starPartition` | ErasedSeparation.lean:740 | case 1 of M2.9 |
| `exists_test_of_pairPart` | ErasedSeparation.lean:785 | case 2 of M2.9 |
| `erasedEquivalent_iff_orthogonal` | ErasedSeparation.lean:823 | M2.9 (statement in §3.3) |

**The M2.9 statements, as printed.**

```
ProbeLinear.erasedEquivalent_iff_partitions : ∀ {Θ : Placement} (N N' : GNet Θ),
  ErasedEquivalent N.stars N'.stars ↔
    starPartition N.stars (placedSign Θ) = starPartition N'.stars (placedSign Θ) ∧
      ProbeLinear.pairPart N.stars = ProbeLinear.pairPart N'.stars
ProbeLinear.exists_test_of_starPartition : PlacedApart Θ → SignTested Θ Φ₁ → SignTested Θ Φ₂ →
  ∀ {a b}, starPartition (erasePlain Φ₂) (placedSign Θ) a b →
    ¬starPartition (erasePlain Φ₁) (placedSign Θ) a b →
    ∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T Φ₁ ∧ ¬Orthogonal (placedSites Θ) T Φ₂
ProbeLinear.exists_test_of_pairPart : PlacedApart Θ → SignTested Θ Φ₁ → SignTested Θ Φ₂ →
  ∀ {x y}, pairPart (erasePlain Φ₂) x y → ¬pairPart (erasePlain Φ₁) x y →
    ∃ T, Universe (placedSites Θ) T ∧ ¬Orthogonal (placedSites Θ) T Φ₁ ∧ Orthogonal (placedSites Θ) T Φ₂
```

The hypothesis `Θ ≠ []` of `erasedEquivalent_iff_orthogonal` is written `_hne`: it follows from sign-testedness (`not_signTested_nil`) and is kept so that M2.9 reads as fixed in review 19.

### D.2 Library facts on `main` (02af312)

| Declaration | File:line | What it says, with its hypotheses |
|---|---|---|
| `indexTerm` | Experiments/LocalisedStellar/Core.lean:315 | the index numerals `r`, `l·r`, … |
| `RawConstellation.not_finiteClasses_of_onCycle` | TranscendentalSyntax/CyclicCovers.lean:711 | a correct, ray-injective, saturated diagram with an edge on a cycle gives infinitely many classes; no H3 |
| `OnCycle` | TranscendentalSyntax/CyclicCovers.lean:149 | an edge lies on a cycle; a loop does |
| `rayInjectiveSaturated_iff_not_linkable` | TranscendentalSyntax/RayInjectiveSaturation.lean:954 | saturation is the absence of a linkable free port; no H3 |
| `singleClass_of_solvedTreeBySubstitutions` | TranscendentalSyntax/ExecutionLinkPaths.lean:325 | bounded support, at most one partner, an acyclic connected dependency graph and star substitutions solving the links give exactly one class |
| `RawConstellation.AtMostOnePartner.classes_components_of_linksSolvedBySubstitutions` | TranscendentalSyntax/ExecutionLinkPaths.lean:297 | under bounded support, at most one partner, no cycle and solving substitutions, classes are components |
| `RawConstellation.singleClass_iff_of_noLink` | TranscendentalSyntax/ExecutionLinkPaths.lean:403 | with no link, one class iff one star occurrence |
| `RawConstellation.not_finiteClasses_of_closedWalk_of_diagramsCorrect` | TranscendentalSyntax/DependencyCycles.lean:378 | bounded support, unique partners and correct diagrams: a closed walk without backtracking gives infinitely many classes |
| `tree_of_compose`, `forest_of_singletons` | TranscendentalSyntax/PartitionOrthogonality.lean:1025; PartitionGluing.lean:162 | partition gluing |
| `SitePartition.switchPart_wit` | TranscendentalSyntax/SwitchingPartitionWitnesses.lean:58 | switching partitions are witness partitions |
| `VariablePermutation.exists_extending` | TranscendentalSyntax/Syntax.lean:230 | an injective matching of variables extends to a permutation |
| `orthogonal_erasedEquivalent_iff` | Experiments/LocalisedStellar/ErasureCongruence.lean:751 | orthogonality does not see what `~E` erases |
| `orthogonal_placedTest_iff` | Experiments/LocalisedStellar/ColourTests.lean:886 | for an admissible arrow at an apart placement: passes the colour test iff payloads unify with colours and every star has a conflict |
| `blank_union_singleClass_iff` | Experiments/LocalisedStellar/ColourTests.lean:251 | one class beside the blank iff no class in the rest |
| `colourTest_universe` | Experiments/LocalisedStellar/DefinabilityBehaviour.lean:182 | colour tests lie in the universe |
| `member_count` | Experiments/LocalisedStellar/MemberCount.lean:323 | `m + d = k⊗ + 1` for members of a nonempty apart placement |
| `defect_eq_starSum`, `defect_nonneg` | Experiments/LocalisedStellar/DefectGrading.lean:238, :265 | for a member passing a colour test: `δ = Σ(held − 2)`, each star holding two leaves in conflict |
| `adaptedTest_mem_tests` | Experiments/LocalisedStellar/Completeness.lean:234 | the generic adapted test is a test of the formula |
| `GNet.ofSignTested` | Experiments/LocalisedStellar/GNets.lean:110 | a sign-tested member's erased form is a G-net |
| `GNet.presentationEquivalent_iff_erasedEquivalent` | Experiments/LocalisedStellar/CompositionAgreement.lean:325 | on G-nets, `~E` is presentation equivalence |
| `starPartition_presentationEquivalent` | Experiments/LocalisedStellar/GNetConditions.lean:186 | presentation equivalence keeps the star partition |
| `wiredCut_assoc` | Experiments/LocalisedStellar/WiredCut.lean:233 | associativity of R00's wired cut up to presentation, under `hMGU`, for `placed` operands at an apart placement (not applicable to `Pass_V`, A.11) |
| `admissible_biorthogonal_ne`, `comp_identity_iff` | AdmissibilityTests.lean:443; UnitLaws.lean:155 | the admissible sector is not a behaviour; units exactly at admissible entries (E8) |
| `coveringArrow_isAdmissibleArrow` | AdmissibilityTests.lean:394 | an admissible arrow with a unary star at degree 0 |
| `OrthogonalRootsClasses` | TranscendentalSyntax/Orthogonality.lean:252 | ES2022's ⊥R counted by classes; agrees with the anchored pole on padding-free objects given `hMGU` |

---

### D.3 Promoted to `main` (review 26)

The probe's headlines and their essential closure were promoted after this report was drafted. Statements and proofs are unchanged apart from namespaces, the renames below, and one proof that now calls a general library lemma.

| PR | Merged as (tree) | Library and modules | Content |
|---|---|---|---|
| #445 | b57e927 (c99cfa5) | generic library: `TranscendentalSyntax/PartitionForestCount.lean`, namespace `TranscendentalSyntax.MLL.SitePartition` | `forest_count_le`, `connected_of_forest_count`, `tree_iff_forest_count` and their helpers, 7 declarations (the probe's section `Euler`; `ForestHyp` renamed `ForestCountHyp`) |
| #446 | 0525104 (4df7cb8) | experimental library: `Experiments/LocalisedStellar/` `LinearSector`, `LinearTests`, `LinearCut`, `LinearComposition`, `LinearPairings`, `LinearCalculus`, `ErasedSeparation`, namespace `TranscendentalSyntax.MLL.LocalisedStellar` | 196 declarations: the essential closure of 20 headlines, M2.9 (`erasedEquivalent_iff_orthogonal`) among them |

**Renames in #446:**
- `review19_example` → `fusedStar_splitStars_same_pairPart`;
- `tqSites`, `tqPart` → `transversalSites`, `oneBlockPart`, with their lemmas renamed accordingly;
- `compEntries_eq` → `compEntries_eq_compAll`;
- `blocks_ax` → `blocks_ax_eq_axBlock`, which clashed with the model's name.

**Kept with the promotion** (review 26), and stated in the modules' headers:
- static composition closure takes `hMGU`;
- the switching step and the ⊇ direction of the image theorem are by hand;
- the forgetful map's compositional correspondence is not formalised.

**Not promoted, because no promoted result uses them:** ten probe declarations and `Probe/LinearAxioms.lean`. They are listed on #58 (issuecomment-7212998056) and stay on the research branch.

## Appendix E. Correction history

### E.1 Corrections made on #58 during the phase

Each was made in place, with a dated note, in the record cited.

| Correction | Record |
|---|---|
| Before the phase: "associativity holds whenever closure does" was wrong; the linear sub-sector is strictly smaller than the charge-0, even-degree part (review 17's counterexample) | 7193803233, 7194262616 |
| C1's headline was stronger than its proof; tightened, and the residual case later closed | 7197822935, 7200304227 |
| "The pole sees it" overstated what the tree condition shows | 7199501107 |
| Agent L's label: the step through T3 in the image inclusion is [hand], not [Lean] | 7199501107 |
| The D2 summary omitted R11's cost at atoms | 7198671844, 7200304227 |
| The coordinator did not pass agent R's approved definitions to agent S (a slip; S's reconstruction agreed) | 7201271681 |
| Complete saturation is degenerate, which reversed task 1's claim that it keeps the failure-based benchmarks, and withdrew S's hypothesis that it is the source-faithful alternative | 7201121888, 7201644126 |
| "S's variant makes M2.9 independent of saturation" overstated it | 7201121888 |
| Agent A's note H9 ("a component with a cycle has no finite saturated diagram") is false as stated; agent A's evaluator missed classes of solvable cycles, without effect on its separations; agent A's written case (b) covered one configuration only | 7201175353, 7200304227 |
| "Exactly one anchored class", the coordinator's shorthand, could be read as the weak pole | 7202004798, 7209054656 |
| Lemma T's wording (one constant), repaired by verifier V | 7209521599 |
| Verifier V's wording corrections: Lemma 0's generator carries `Xᵢ`'s sign; Lemma G's "iff" holds left to right only; "each star occurs at most twice" only for passing objects | 7209521599 |
| P2 credited to Girard | 7209521599, 7209999813 |
| "Exactly two ingredients" overstated the ablations | 7209633895 |
| "H3 in the interpretation is load-bearing" holds under the repeated-anchor pole only | 7209521599, 7210000101 |
| "(a)–(d) are unaffected by the strict pole" is wrong for (c) | 7210318178, plus two pointers |
| "Still open" for the uncovered extremal cases; also the coordinator's summary calling them open in the literature | 7210638619, 7211001331 |
| S's first I_cl payload argument was too quick; replaced by (S7) | 7210000101, 7210890680 |
| S's count "518 unions" should be 426 | 7210890680 |
| Found while writing this report: review 24's list of the k where the lower bound on m(k) is not attained missed k = 5–7 (and, with the later values, 21–31) | 7210437939 |
| Found while writing this report: the transfer of associativity to R11 from `wiredCut_assoc` is conditional on H-corr | 7201271681 |
| Found while writing this report: in (S7), T_ν̄ may contain variables other than the w's, which constrain nothing | 7211740014 |

### E.2 Corrections from review 26, made in this report

| Point | Where |
|---|---|
| Self-duality claims, positive and negative, qualified by the regimes investigated | §0.1, §2.5 |
| **Seven** condition dimensions; test generation separate from quantification over tests (the draft said six) | §1.2 |
| Binarity distinguished from local dual typing; colour-tested members satisfy degree-0 binarity | §2.3, §3.1 |
| The forgetful map: grouping information needs MIX, but a linking that needs MIX can have a one-point fibre (`⊢ X, X^⊥, Y, Y^⊥`) | §3.4, A.5 |
| The anchored tests enforce generalised switching correctness; binary cells then give MLL correctness | §4.5, §8.2 |
| The generalised calculi require a nonempty family | §5.4, A.11 |
| H3 recovery in R11 concerns the formula interpretation, relative to a substrate that forbids internal links | §7.4 |
| Each theorem's own scope | §2.9 and each section |
| P_basis's mechanisms are the current analysis, not a proved exhaustive list | §1.3, §9.4 |
| The generalised calculi as a headline, with the laws stated explicitly | §0.1, §5.4, A.11 |

### E.4 Corrections from the review of this report's PR

Made on 2026-11-27, before merging, at the request of the review of #447:
- the H3 results of §7.3–7.4 (R11's recovery of H3, and the unchanged pass sets on polarised R01 designs) are marked as reported results with incomplete proof records, everywhere they are stated. They rest on D3, hence on D1, D2 and neutrality at negative leaves. The R01 counterexamples and Theorem P with H3 imposed are unaffected;
- C2 is marked as a reported refutation, whose proof record is incomplete at case (β). Its historical scoped switch outcome is kept;
- Appendix A is titled "Hand proofs and proof records";
- §3.3: the class-partition separator (step 3) uses acceptance by failure, and the star-partition test (step 2) does not;
- §4.5 and §8.4: avoiding the pair-selection obstruction is distinguished from survival, which also needs the par obstruction and Proposition F's other hypotheses;
- §5.2 and §0.1: the characterisation by 𝒜_V alone holds with untyped atomic tests;
- §4.2: the inhabited grades are taken across nonempty sequents;
- A.11: a relocation is an isomorphism of formula forests, and padding is a separate quotient;
- Appendix C: the evidence manifest's superseded row is corrected at 3b58c28, and both commits are cited.

### E.3 What this report adds, and what it leaves open

**Added** ([hand: this report; checked by the coordinator before publication]):
- Lemma L (A.0) and its use for joint typeability in (S7) (A.12);
- the gluing lemma's second half in the case where a failing component absorbs the merged star (A.12);
- the observation that I_cl's soundness does not use agent S's (S2), and a proof of `GP(F) = Sw(F)^⊥⊥` from (S3) and (S4) (A.12);
- the generalised calculi's laws: identities, sequential associativity, interchange, relocation, and why `wiredCut_assoc` does not apply (A.11);
- the precision that the record's transfer of associativity to R11 from `wiredCut_assoc` (issuecomment-7201271681, §5) needs the R11 designs to be R00 members, which is part of H-corr (§2.5);
- why the family must be nonempty (§5.4);
- hand proofs of `f(1..4)`, which the records give by computation only, and a recount of where the lower bound on `m(k)` is attained (§5.3, A.8);
- the remark that condition (i) of the exact-cover theorem is contained in (ii) for a nonempty family (§5.2);
- the examples of generalised calculi for `{all-⊗}` and `{all-⊗, all-⅋}` (§5.4);
- written-out versions of steps the records state in one line: the tree count in Proposition F (⇐), the product lemma's characterisation, neutrality's restriction, and the uniqueness of `D_int`'s class.

**[gap]s** marked in Appendix A:
- C2's case (β), recorded but not reconstructed (A.3);
- neutrality for dead stars in `gen^⊥⊥` at negative leaves, whose existence is itself Open (A.13);
- Lemma D1's Farkas argument, recorded in outline only (A.13);
- Lemma D2's grafting construction, recorded in one line (A.13).
