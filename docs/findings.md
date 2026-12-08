# Findings: what is established, obstructed and open, by foundational question

**Status.** A dated research view, as of 2026-12-08, main [`30a17c6e`](https://github.com/synthetic-research/transcendental-syntax/tree/30a17c6e): #58's checkpoint of 2026-12-04, and #58 records up to [7522065264](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7522065264). The index itself landed in [#579](https://github.com/synthetic-research/transcendental-syntax/pull/579), as 715c631c, and [#580](https://github.com/synthetic-research/transcendental-syntax/pull/580) to [#584](https://github.com/synthetic-research/transcendental-syntax/pull/584) and [#588](https://github.com/synthetic-research/transcendental-syntax/pull/588) have landed since its previous snapshot, `04bbb5fb`, so no result here rests on an open PR. #588 proves in Lean counterexamples that the coordinator had checked by hand (I.3, I.4 and I.19). It is stage 1 of the restructuring proposal, a scientific reclassification, and changes no code.

**Direction.** Paper first, since 2026-12-08 ([record 7521314106](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7521314106)), when the user agreed to "pausing P4, P2 and the stream of unchecked hand studies", with "On the Compositionality of Stellar Resolution" as the first paper's working title. The user's decisions later that day ([records 7524947836](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7524947836) and [7525354140](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7525354140)) title it "Compositionality and Information Loss in Stellar Resolution", and make enriched execution, which keeps what plain execution discards so that execution composes, its provisional principal contribution. Whether hiding keeps enriched execution compositional is the open question that decides that contribution's reach. The findings below stop at record 7522065264: the hand results behind this direction ([record 7523996610](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7523996610), corrected in the two records above) are not yet indexed.

**Updates.** The coordinator updates the index at each landing that changes a finding and at each #58 record that adds one, and moves the date and the snapshot with it. Between updates, #58 and the open PRs may hold newer results.

**What this is.** The entry point for results. Each finding is stated in its exact scope, with its evidence and what it rests on. Two ledgers sit behind it:
- `docs/module-ownership-blueprint.md` stays the declaration and provenance ledger: source claim → declarations → status;
- `docs/case-typed-ledger.tsv` stays the supplied/generated ledger of the case-typed regime.

**One dependency to keep in mind.** CaseTyped is downstream of LocalisedStellar: at `e4b29ddb`, 229 of its 243 modules depended on LocalisedStellar transitively (#58 [record 7412380775](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7412380775)). Results in the two models are related developments, not independent evidence.

**Related work (agent PLW).** This is a survey of the sources PLW searched, not a proof of novelty ([record 7522065264](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7522065264)). In the surveyed sources, the published failures are unrestricted ones, outside the printed premises: "ES2022 Figs 20 and 32, thesis Figs 64.1 and 69.2", and, for interaction graphs, p. 8 of Seiller's "Interaction graphs: multiplicatives". Counterexamples that meet the printed premises, and Lean proofs of them, were not found in the surveyed sources. The authors diagnosed competition between two parties themselves: on ES2022 p. 27, "stars from two disjoint constellations can alter a same variable", which is "reminiscent of the idea of mutual exclusion in concurrent programming"; in thesis §64.1, "stars from two distinct constellations want to access the same ray". Girard's explicit forms (TS I §2.4) are a precursor of the "enriched compositional execution" that the direction investigates ([record 7521314106](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7521314106)): "If the additional stars ⟦x, mg(x)⟧, ⟦x, gr(x)⟧, … are systematically added to coloured stars, the normal forms thus obtained, the explicit forms, enjoy a full Church-Rosser property. Usual normal forms are just what remains of explicit forms when we remove all stars making use of the extra symbols gr, mg, …". The coordinator checked these passages against the PDF: they address confluence by colour stages within one constellation, not binary execution, and "Whether they carry over is open". The coordinator also checked the ES2022 p. 27 and thesis §64.1 quotations against the source texts; the list of earlier figures is PLW's. No other mechanised formalisation of stellar resolution was found, only executable prototypes: Large Star Collider, Stellogen and engboris/transcendental-syntax.

## The five questions: established, obstructed, unknown
For each question: what is established, what is obstructed, and what is unknown. The findings below are the evidence.
- **Labels:** [Lean], a Lean theorem at the snapshot; [Lean, open PR #N], a Lean theorem in an open PR, after the snapshot, with the checks the PR reports; [checked by hand by the coordinator], a hand result whose check by the coordinator is recorded on #58; [reported hand proof] or [reported hand result], and [reported script check], known from a #58 record and not checked by the coordinator unless the finding says so; [reported comparison], an agent's comparative conclusion drawn from published sources, known from a #58 record: the sources' statements are published, the comparison is not; [published], a published source's statement.

### I. Interaction: is the mechanism sufficient, and what makes it compositional?
- **Established:**
  - the contraction theorem and execution, in the objective, ray-injective fragment (I.11, I.16) [Lean];
  - repairs under stated premises: partial pre-execution and confluence (I.12), associativity and the adjunction for linear pairs (I.13), behaviours relative to a universe (I.14) [Lean];
  - the 2026 Isbell-nuclei paper's trefoil identity wherever a triple's two bracketings are presentation-equivalent, as on colour-separated linear pairs with finitely many classes: a transfer lemma under D3 (I.20) [Lean];
  - recursion from execution through one private internal site, relative to P4's primitives (I.1) [reported script check, reported hand proof].
- **Obstructed:**
  - as printed, in our ray-injective reconstruction, ES2022's execution is not compositional: Lemma 3.17 and Thm 3.18 fail, as do Lemmas 5.2 and 5.12, Thms 5.20–5.21 under the printed variable-sharing premise, Cor 5.22 and Lemmas 6.5–6.6 (I.2–I.5) [Lean]. Some of these failures come from constellations that compete for a ray; others, with no competition, from a stuck star that drops out or from an instantiation that removes a link (I.4);
  - the thesis's Lemma 64.9 and Thm 64.10 fail at `Φ′ = ∅`, where their shared-ray condition holds trivially (I.2) [Lean]. Its §§69.8 and 69.31 fail under §64.8's single-link reading of §64.7, not under walk or path readings (I.3) [reported hand result (PSR)];
  - thesis §69.43 fails as printed, under its own premise in all readings of §64.7 examined (I.19): on #582's triples the two bracketings differ, on our reconstruction [Lean], and the triples meet §64.7's premise by hand, since §64.7 is not formalised [reported hand proof];
  - thesis §69.44 fails as printed too, in the thesis's count and for each orthogonality, on triples whose third party is inert or empty (I.19) [checked by hand by the coordinator; Lean]; and §69.46 fails if §64.7's unbound `Φ` is read as the sum of the constellations its premise names (I.19) [Lean for the failure; reported hand result for the premise];
  - in the base regime at N, case analysis cannot iterate: parity and doubling are computed by no case-defined arrow, class or member (I.7, I.10) [Lean];
  - in P4's recursive extension `M^rec`, and separately in PM, `Y^X` exists only when `X` is finite or `Y` has one closed value. In `M^rec` this is Lawvere's diagonal under its enumerations from N and its closure under the diagonal composite, not an obstruction for recursion in general (I.8) [reported hand proof, verified].
- **Unknown:**
  - B1.4's positive theorem beyond #341's linear pairs. The thesis's form, which fails as printed (I.19), is no longer its target: when #582 landed, "The negative half is accepted, and the unconditional thesis target retired", and "A wider claim per bracketing is conjectural sufficiency" ([record 7416422222](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7416422222)). D3S's bridge, a condition on locations alone, fails too (V.6). Conditions per bracketing are a hand sketch;
  - recursion in Lean, and whether other mechanisms derive it (I.1, I.18).

### II. Meaning: which observations determine substitutability?
- **Established:**
  - the direct tests' observations, exactly (II.10) [Lean];
  - the guarded partition is a congruence for the wired cut, a law about the interface (II.11) [Lean];
  - observational soundness, a separate theorem: over finite well-typed sequential chains of actual cuts, at tests of `SplitOrVarPointTestClass`, arrows of one guarded partition agree in class multiplicity, `⊥1` counting classes, `⊥R` in both readings and `⊥fin` counting classes. Soundness needs no `HMGU`; the existence of fillings and transitivity do. Exit B1 is met for this fragment, interface and observation family (II.11) [Lean];
  - entries are preserved under cut by the sharing, which is the constellation up to identity (II.11) [Lean];
  - in R00, interaction generates an extensional identity (II.1) [Lean].
- **Obstructed:**
  - interfaces that read one ray at a time, or only the function, cannot determine the observations (II.3, II.5) [Lean];
  - the direct-test kernels are no congruence, and entry support is not preserved under cut contexts (II.11) [Lean];
  - all five observations are blind to the swap of `2` in those cut chains, so #575's soundness has no converse. Class multiplicity alone separates every other fully split permutation of three or more values, and finiteness is constant; entry support separates the swap (II.8) [Lean]. Pairing separates it, by hand only;
  - with recursion, the test equality becomes intensional (II.7) [reported script check, reported hand proof].
- **Unknown:**
  - the coarsest interface for each observation, for counting and for entries (II.15);
  - the contextual relation's own stability under further contexts;
  - one fixed observation under richer contexts, such as pairing (II.8, by hand).

### III. Judgment: when does finite evidence justify all tests?
- **Established:**
  - MLL's stellar correctness criterion (III.4) [Lean];
  - in R_c⁺, membership is a finite syntactic shape, and finite types have a finite set of tests that certifies it (III.1, III.10) [Lean].
- **Obstructed:**
  - in R00, admissibility is not a behaviour (III.7) [Lean];
  - at N → 1, under `P_sh`, no finite family of placed sequent tests certifies membership (III.10) [Lean];
  - with recursion, membership is Π₂-complete, so certificates are supplied, sound and incomplete (III.10) [reported hand proof].
- **Unknown:**
  - conjecture FG in general: the other infinite input types, and tests outside the placed sequent tests, object-dependent tests, other observations or compound tests (III.10);
  - C3's printed theorems (III.9).

### IV. Dependence and higher identity: what structures can emerge?
- **Established:**
  - the finite generated types form `FinSet_{≠∅}`, with products, coproducts and distributivity (IV.10, IV.14) [Lean]. This is a representation, not an emergence;
  - one nonconstant family with uniform, stable comprehension (IV.12) [Lean];
  - nontrivial symmetry of execution witnesses, with nontrivial transport on later witness classes: the cover of the loop with `k + 1` levels has automorphism group exactly `ℤ/(k + 1)`, and its shift moves a later class (IV.1) [Lean]. The two classes moved have the same execution entry, so no observation invariant under the output family sees the action;
  - every output ray of an execution is an instance of an input ray (IV.7) [reported hand proof];
  - K1 in its natural reading, with the selection closed under `op` and a signature with a constant `a` and a binary symbol `p`: natural witnesses between constellations are exactly presentation equivalences, under entries for all constellations and under class multiplicity when every ray is coloured; where they are more, supplied structure makes them so. So W2 is retired as a source of identifications, and W5 (#581) is the remaining candidate (IV.15) [checked by hand by the coordinator, with reported script checks].
- **Obstructed:**
  - in the inhabited case-defined quotient, the distinct-point diagonal is not an admitted display map, since no admitted family there has an empty fibre (IV.5) [Lean];
  - adding the empty type meets a trilemma: at the specified wired cut, with the pole unchanged, the located arrow `∅` out of `0`, the identity law at it up to `≃_c` and the closure principle (B2) cannot all hold (IV.6) [Lean]; for every located arrow out of 0 that passes some test, by VET's extension (IV.6) [reported hand proof]. It is not a no-go theorem for empty fibres;
  - in R00, only constant families have comprehension (IV.3) [Lean];
  - R_c⁺ is set-level by construction, and for the specified cube action substituting a dimension does not commute with execution (IV.8) [reported hand proof].
- **Unknown:**
  - whether interaction supplies coherent higher identities or Kan operations. The Kan obstruction drawn from the ray-instance invariant is conjectural (IV.7), and no independently justified observation is known to see the diagrams' symmetries (IV.1);
  - K1's other readings: the per-class reading of naturality beyond the scale searched, and the weakest, vertex labels only (IV.15);
  - whether P2's empty type removes the empty-fibre obstruction and then supports identity families. Its specification is on main, with two comparisons, steps 1 and 2 and the trilemma at `∅` proved (#577, #584); VET's version of the trilemma, the two-blank counterexample and `emptyFibrePullbacks` are stated, not proved (IV.6, IV.17).

### V. Comparative foundations: which computational foundations are adequate?
- **Established:**
  - the exponential obstruction's classical part is Lawvere's diagonal, so it holds wherever its hypotheses do, whatever the substrate (V.1) [reported hand proof];
  - every framework compared supplies compositionality by a two-party rule, and none derives it (V.6) [reported comparison (D3S); the rules quoted are published];
  - the empty-type trilemma looks specific to stellar resolution (V.6) [reported comparison].
- **Obstructed:**
  - D3S's bridge, associativity when no ray location is shared by three constellations, fails as stated (V.6) [Lean]; the missing condition is per bracketing, not per location [reported hand proof].
- **Unknown:**
  - whether conditions per bracketing give associativity beyond the linear case (V.6);
  - what the other frameworks need for recursion and for witnessed equivalence (V.5).

**How each finding is described.**
- **Owner:** where the proof lives today: stellar resolution (the main library), CaseTyped, LocalisedStellar, generic mathematics, Calibration, the bridge, or records only.
- **Contribution:** every role that applies (Derivation, Obstruction, Characterisation, Representation, Repair, Calibration, Infrastructure, Hypothesis). An obstruction names its target: a published claim, or the regime.
- **Evidence:**
  - *Lean theorem at snapshot:* a module and declaration, each found by `git grep`: #588's at `30a17c6e`, the others at `2824cf53`, to which #588 added only its module and an import. That checks that the declaration exists there, not its statement.
  - *Checked by hand by the coordinator:* a hand result whose check by the coordinator is recorded on #58, in a linked record. It is not in Lean unless the finding says so.
  - *Reported hand proof* or *reported hand result*, and *reported script check*: known from a #58 record, which is linked, and which this index read; it did not re-derive the proof or rerun the script. The agent is named, and so is a verification recorded on #58.
  - *Conjectural:* a hypothesis, stated as one.
- **Significance:** central, supporting, or exploratory. "Central" carries one clause: what the finding settles or constrains, and what would change if it were false.
- **The last line:** the assumptions, what is supplied and what is derived, and what is open.
- **Derivation, relative to the primitives.** A structure counts as derived when the supplied structure does not already contain the property claimed. When it does, the finding is a representation.

**Vocabulary.**
- *ES2022*: Eng–Seiller, arXiv:2207.08465v1. *The thesis*: Eng, HAL tel-04179276v2.
- *#58's checkpoint of 2026-12-04*: the body of [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58) as rewritten on that date. The body is mutable, so quotations from it are dated by the checkpoint, not located by line. *Record N*: #58's comment N, linked at each citation.
- *The blueprint*: `docs/module-ownership-blueprint.md`, cited by line at the snapshot. *PR #N's body*: its description, read on 2026-12-04, and #583's and #584's on 2026-12-08.
- *R00*: the localised stellar model ((V0), `Experiments/LocalisedStellar`). *R_c⁺*: the case-typed regime (`Experiments/CaseTyped`), with generated types `τ ::= 1 | τ+τ | τ×τ` over a sort signature.
- `HMGU`/`hMGU`: every solvable single equation over a finite scope has a principal unifier. The bridge proves it, and every library takes it as a hypothesis (I.17).
- `⊥fin`, `⊥1`, `⊥R`: ES2022 Def 5.1's orthogonalities, each read on sets of entries or counting classes.
- `≃_c`: R_c⁺'s equality, the same verdicts under its pole `P_sh` against the typed tests at a location. `~E`: equality up to plain rays.
- *Z2*: no variable of an uninhabited sort.
- `M_c^gen`, `M_c^N`: the case-defined arrows over the generated types, and over N. *PM*: maps definable by finite pattern matching. `M^rec`: P4's recursive extension.

## Start here: the five findings that matter most

1. **I.4 with I.3: as printed, ES2022's execution is not compositional, in our ray-injective reconstruction, under the printed variable-sharing premise.** Associativity, the trefoil, the adjunction and typing's invariance under execution fail. Two constellations that compete for one ray break each of them; a stuck star that drops out, or an instantiation that removes a link, breaks some of them with no competition (I.4). The repairs need their stated hypotheses (I.13): triples whose union is a colour-separated linear pair, with selections closed under `op`, for associativity, the trefoil and the adjunction; a recolouring that splits the links, for the adjunction on sets of entries. Separately, the thesis's §69.43 fails as printed under its own premise, in all readings of §64.7 examined (I.19): Lean proves that the two bracketings of #582's triples differ on our reconstruction, and that they meet §64.7's premise is argued by hand, "a source-qualified obstruction" ([record 7416422222](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7416422222)). The thesis's trefoil, §69.44, fails as printed too, by hand, and so does its adjunction, §69.46, under one reading of §64.7 (I.19).
2. **II.5, II.11 and II.8: ES2022's own observations see more than the function an arrow computes; the guarded partition is sound for five of them over finite chains of cuts, but not complete.** On R_c⁺'s case-defined arrows, function-only interfaces fail. The guarded partition is a congruence for the wired cut (#572), a law about the interface. Observational soundness is a separate theorem (#575): over finite well-typed sequential cut contexts, at tests of `SplitOrVarPointTestClass`, arrows of one guarded partition agree in class multiplicity, `⊥1` counting classes, `⊥R` in both readings, and `⊥fin` counting classes. Entry support is not preserved, and `⊥1` on sets of entries is not included. Exit B1 is recorded as met for this fragment, interface and observation family only, not for ES2022's observations or contexts in general. The converse fails: all five are blind to the swap of `2` in those contexts (#578).
3. **I.7, I.8, I.1 and II.7: two regimes, two obstructions.** In the base regime at N, finite pattern matching cannot compute parity or doubling: no case-defined arrow, class or member does (I.7). In P4's recursive extension `M^rec`, of total deterministic SCT members up to function equality, every generated type is enumerated from N and the arrows are closed under the diagonal composite, so by Lawvere's diagonal there is no `2^N`, not even a weak one; PM has the same exponentials, for a different reason (I.8). That is an obstruction under those hypotheses, not one to exponentials for recursion in general. One hidden self-interacting site gives parity and doubling by actual runs, by script and by hand, not yet in Lean (I.1); but the regime's test equality then becomes intensional (II.7).
4. **IV.5 and IV.6, with IV.3: in the inhabited case-defined quotient, the distinct-point diagonal is not an admitted display map.** Its fibre over two distinct closed values is empty, and every admitted family there has inhabited fibres. Admitting empty fibres is necessary for that model's identity family, not sufficient for identity elimination or higher identity, and #576 does not rule out identity types in general. Adding an empty type meets a trilemma (IV.6). At the empty arrow it is a Lean theorem (#584): at the specified wired cut, with the pole unchanged, the located arrow `∅` out of `0`, the identity law at it up to `≃_c` and the closure principle (B2) cannot all hold. It is not a no-go theorem for empty fibres, and P2's resolution is not chosen. In R00, only constant families have comprehension (IV.3).
5. **IV.1, IV.7 and IV.15: nontrivial symmetries occur in execution diagrams; whether interaction supplies coherent higher identities or Kan operations remains open.** The covers of the loop `[+b(X), −b(X)]` have automorphism groups `ℤ/(k + 1)`, and the shift moves a later witness class (#581), but the two classes it moves have the same execution entry. That every output ray is an instance of an input ray is a scoped finding; the Kan obstruction drawn from it is conjectural. K1 holds in its natural reading, by a hand proof the coordinator checked, with the selection closed under `op` and a signature with a constant `a` and a binary symbol `p`: under entries for all constellations, and under class multiplicity when every ray is coloured, witnesses between constellations create no identification beyond presentation equivalence. With uncoloured rays it fails under multiplicity, as for `[a] ⇝ [b]`, and supplied structure makes the extra identification. So the diagrams' own symmetries are the remaining candidate (IV.15). That constrains this regime and this notion of witness only.

## 0. The question

**H0 · #58's foundational question.** "Can syntactic interaction support compositional observations from which logical judgments and mathematical meaning can be justified, rather than merely implementing a preselected term-rewriting calculus?" (#58's checkpoint of 2026-12-04).
- *Contribution* Hypothesis. *Evidence* conjectural. *Significance* central: every finding below constrains it.
- #58 also says: "Formal correctness of stellar resolution is a calibration step" (#58's checkpoint of 2026-12-04).

## I. Interaction: is the mechanism sufficient? (What makes interaction compositional?)

**Research continuations, not indexed one by one.** Of the hand studies posted on #58 as research continuations, records 7416903774–7421268559, those whose titles name I up to record 7418380643 were checked by hand by the coordinator, who found no false claim and one gap ([records 7418155062](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7418155062) and [7520622014](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7520622014)), and the later ones are reported hand results, not checked.

### Derivation

**I.1 · Recursion arises from interaction through one private internal site (agent FS).**
- **The statement.** In P4's extension, `fold(2, a, not)` and `fold(N, 0, ss)` compute parity and `n ↦ 2n` by actual execution: finite constellations of two-ray stars, each with one private site `k`. At each closed input there is exactly one correct saturated diagram, the run through `n` steps. Both compose with case-defined arrows by the cut-union. "Result: yes, in P4's extension, with one supplied ingredient, a private internal site." ([record 7411227784](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411227784))
- *Owner* records only. A Lean slice under `CaseTyped/Recursion/` is estimated at 5,400–9,250 lines and has not started.
- *Contribution* Derivation, relative to E-rec's primitives (the private site contains no recursion); Representation of two folds.
- *Significance* central: it is the only evidence that iteration can come from execution itself, by reusing copies of finitely many stars. Were the two folds' runs not as claimed, that would invalidate this construction, not every mechanism: it would not imply that recursion must be supplied as an operator.
- *Evidence* reported script check for `n ≤ 12`: three executors agree on 1,040 pairs, and 22 composites pass 532 closed sequent tests. Reported hand proof for every `n`: the run at `n + 1` is the run at `n` with one more step, and a cycle would need `y = s s y`. The coordinator reran `fs_runs.py` and walked both runs by hand. [[record 7411227784](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411227784); [`evidence/recursion-FS/`](https://github.com/synthetic-research/transcendental-syntax/tree/63c0243b/evidence/recursion-FS) at 63c0243b, as the record states]
- *Assumes* P4's B_rec, a closed-point form of CIR and the cut-union; not SCT, the general fold or the pruned partial execution.
- *Supplied* the site and each member's stars. *Derived*: "Iteration, termination and the output are derived from execution."
- *Open* the general fold; Lean; the comparison with the geometry of interaction's trace (V.5). Cross-listed under IV.

### Obstruction: published claims

**I.2 · ES2022 Lemma 3.17 and Thm 3.18 (partial pre-execution, confluence) fail as printed.**
- **The statement.** Thm 3.18 fails for two one-ray stars that are dual only for `A ∪ B` (#175), but only on one reading of the selections: the stars need signed selections that are not closed under `op`, `A = {+a}` and `B = {−a}`, or internal colours, outside the p. 9 fragment. Op-closed selections, the reading the library adopted for Def 2.11, save Thm 3.18 from it: "So within the prefix-only fragment, with such selections, this obstruction disappears; whether Thm 3.18 then holds is not formalised here" (`Calibration/ConfluenceCounterexample.lean` ll. 73–75). #180 is the robust refutation of Thm 3.18: inside the head-coloured objective fragment, with op-closed selections, Lemma 3.17 with `Φ′ = ∅` and Thm 3.18 fail, by `[+a(X), +b(X)] + [−b(0)] + [−a(Y), +c(Y)] + [−c(1)]`. With `A = B`, Lemma 3.17 fails on sets of entries. Under separation and normalisation, "ES2022 Lemma 3.17 fails with multiplicities" (`Calibration/MultiplicityCounterexample.lean` ll. 1914–1918).
- **The thesis's Lemma 64.9 and Thm 64.10.** The thesis states Lemma 3.17 and Thm 3.18 again, "with a condition on shared rays that also holds trivially for `Φ′ = ∅`", and #180 refutes both there: "This module refutes both with `Φ′ = ∅`, inside the fragment both sources use" (`Calibration/PreExecutionCounterexample.lean` ll. 12–15). So does #192, counting classes as the thesis does: "So ES2022 Lemma 3.17 with `Φ′ = ∅` and thesis Lemma 64.9 fail in this reading even in the fragment and under H1 and H2 for both selections, and so do ES2022 Thm 3.18's and thesis Thm 64.10's `Ex_A(Ex_B(Φ)) = Ex_{A∪B}(Φ)`" (`Calibration/MultiplicityCounterexample.lean` ll. 66–69). #194 does not refute them, since its ray `+c` is shared: "So thesis §64.7's set of shared rays, the condition of the thesis's Lemma 64.9, is not empty, and the thesis's statement is not refuted here" (`Calibration/SharedRayCounterexample.lean` ll. 22–23). These docstrings read §64.7 by hand, since it is not formalised.
- **The literal Def 2.16 domain (agent PSR).** ES2022 Def 2.16 asks only for a simple ray-linking graph, which allows three literal readings, and PSR settles all three by hand: with occurrences as vertices, no diagram with an edge saturates (`PermissiveSaturation.not_structurallySaturated_of_edge`), so execution keeps only the isolated stars; with template vertices and a set of edges, the condition is vacuous, with the same outcome; with template vertices and simple links, every execution is finite. "This excludes the paper's own Fig. 11(c), Example 4.21's "Σ_{i=1}^∞ []" (p. 38), and the cyclic case of Cor 4.32 (p. 43)", and "All three readings contradict the paper's own examples" ([record 7522064441](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7522064441)). Under all three, "Lemma 3.17, Thm 3.18, Lemma 5.2 and Thms 5.20–5.22 fail", while "Lemmas 6.5–6.6 for ⊥fin hold there only because every execution is finite" (same record).
- *Owner* Calibration. *Contribution* Obstruction (published claim). *Significance* supporting: it bounds gate B0 and fixes the hypotheses of I.12. "**equality of sets of entries does not establish multiplicity-preserving equality**" (#58's checkpoint of 2026-12-04).
- *Evidence* Lean theorem at snapshot (#175, #178, #180, #192, #194):
  - `Calibration.ConfluenceCounterexample`: `theorem3_18_fails`;
  - `Calibration.PreExecutionCounterexample`: `lemma3_17_fails`, `theorem3_18_fails`;
  - `Calibration.SharedRayCounterexample`: `lemma3_17_fails`;
  - `Calibration.MultiplicityCounterexample`: `lemma3_17_fails`, `theorem3_18_fails`.

  The literal Def 2.16 domain: reported hand result (PSR), not checked by the coordinator ([record 7522064441](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7522064441)), with one Lean fact, `TranscendentalSyntax.PermissiveSaturation` (`not_structurallySaturated_of_edge`).
- *Assumes* the ray-injective reconstruction, not literal Def 2.16; every `hMGU`; Def 2.11 read as `Dual` reads it, and, for #175, signed selections not closed under `op` or internal colours.
- *Supplied* the constellations and selections; the failures are derived by execution.
- *Open* none for the printed forms; the literal Def 2.16 domain is settled by hand (above), not in Lean.

**I.3 · ES2022 Lemmas 5.2 and 5.12 fail as printed: orthogonality and typing are not invariant under execution.**
- **The statement.** Lemma 5.2 fails for `⊥1` on sets of entries (`[+c] + [−c]` beside `[−c]`, #194). It fails for `⊥fin` through a stuck star inside a located universe: "Hence Lemma 5.2, on the ray-injective reconstruction, fails for `⊥^fin` on sets of entries, and counting classes" (blueprint l. 166). Lemma 5.12 fails on sets of entries (#194), counting classes for `⊥fin` and `⊥1` (#278), and for the stuck-star pair (#291).
- **`⊥R`, and `⊥1` counting classes (agent PSR).** `⊥R` is `OrthogonalRoots`: exactly one entry, the star of uncoloured rays. On sets of entries, Lemma 5.2 fails for `⊥R` with #194's fixture, `{[]}` on the union against `{[], [−c]}` staged, and with #278's, `{[]}` against `{[−c]}`. Counting classes, it fails for `⊥1` and `⊥R` with `Φ = K + [d]` and `Φ′ = [−e]`, where `K = [−c, +c, +c, +e]` is #291's stuck star and `d` an uncoloured ray: "The union has one class, [d]; staged, [d] + [−e] has two" ([record 7522064441](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7522064441)). Together with #194 and #291, these make Lemma 5.2 fail for every orthogonality in each count, under Def 3.15's premise, since every fixture is ground; the evidence below says which parts are in Lean.
- **The thesis's §§69.8 and 69.31.** They add §64.7's premise, "⋒_C(Φ, Φ′) = ∅", to Lemmas 5.2 and 5.12 (same record). They are not refuted under walk or path readings of §64.7, where the premise forbids any link between the two parties (PSR's Fact G1): "§69.8 then holds but is idle" (same record). Under §64.8's single-link reading, where a ray is shared only if it is linked to both parties, #291 meets the premise (`links_split`) and refutes them, as its docstring says of §69.8: "On a reading of §64.7 that narrow, this pair would meet the premise and refute Lemma 69.8 as well" (`Calibration/StuckStarCounterexample.lean` ll. 80–81).
- *Owner* Calibration. *Contribution* Obstruction (published claim).
- *Significance* central: in this reconstruction, behaviours are not closed under execution without a premise, and H2 cannot be dropped. Were it false, Lemmas 5.2 and 5.12 would hold as printed here, with no premise beyond the printed ones.
- *Evidence* Lean theorem at snapshot (#194, #278, #291):
  - `Calibration.SharedRayCounterexample`: `lemma5_2_fails`;
  - `Calibration.StuckStarCounterexample`: `lemma5_2_fails`, `lemma5_2_fails_classes`, `lemma5_12_fails`, `links_split`;
  - `Calibration.BehavioursExamples`: `sharedRay_lemma5_12_fails`;
  - `Calibration.BehavioursClassesExamples`: `finClasses_lemma5_12_fails`.

  Checked by hand by the coordinator ([record 7522064441](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7522064441)): PSR's `⊥R` failures on sets, and its `(K + [d], [−e])` for `⊥1` and `⊥R` counting classes, proved in Lean at the snapshot, in [#588](https://github.com/synthetic-research/transcendental-syntax/pull/588) (`Calibration.TrefoilCounterexample`: `lemma5_2_roots_fails_holds`, `lemma5_2_roots_fails_twoColour_holds`, `lemma5_2_oneClasses_fails_holds`, `lemma5_2_rootsClasses_fails_holds`, `lemma5_2_dropOut_sets`). Reported hand result (PSR), not checked by the coordinator (same record): the thesis's §§69.8 and 69.31 under the readings of §64.7.
- *Assumes* the ray-injective reconstruction. Def 3.15 is read as printed, and is not formalised; so is §64.7, read by hand. #194 meets Def 3.15's premise but not the thesis's shared-ray premise, so it does not refute the thesis's Lemma 64.9; #180 and #192 do, at `Φ′ = ∅` (I.2).
- *Open* none for the printed forms; the repairs are I.13 and I.14.

**I.4 · ES2022 Thms 5.20–5.21 (associativity, trefoil) and Cor 5.22 (adjunction) fail as printed, in our ray-injective reconstruction, under the printed variable-sharing premise.**
- **The statement.** Take `Φ₁ = [+c]` and `Φ₂ = Φ₃ = [−c]`. There is no variable, so Def 3.15's premise holds. Yet `Ex(Φ₁ ⊎ Ex(Φ₂ ⊎ Φ₃))` has only the entry `[]`, while `Ex(Ex(Φ₁ ⊎ Φ₂) ⊎ Φ₃)` has `[]` and `[−c]`. "ES2022 Thm 5.20 fails, read on the sets of entries" (`Calibration/AssociativityCounterexample.lean` ll. 213–215).
- **The adjunction.** It fails because `Φa` and `Φb` do not interact yet compete for a ray of `Φf`. #290 refutes it even "with no competition for a ray" (`Calibration/LocatedBehavioursExamples.lean` ll. 759–762).
- **Counting classes (agent PSR).** Thm 5.21 fails for each orthogonality, with I.3's stuck star `K = [−c, +c, +c, +e]`: for `⊥1` with `([−e], K, G)`, #582's triple B, where `G = [+b, +b′]`; for `⊥R` with `([−e], K, [d])`, `d` an uncoloured ray; and for `⊥fin` with `(W, K, ∅)`, where `W = [+f, −f, −e]`. "In each, the left side fails and the right side holds. K drops out of Ex(Φ2 ⊎ Φ3). But in Φ1 ⊎ Φ2, K's +e still obliges Φ1's −e, so Φ1's stars drop out too" ([record 7522064441](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7522064441)). For Cor 5.22, "#290's classes are all single, so it refutes Cor 5.22 for ⊥1 and ⊥R in both counts" (same record).
- *Owner* Calibration. *Contribution* Obstruction (published claim).
- *Significance* central: in our ray-injective reconstruction, under the printed variable-sharing premise, it locates what breaks compositionality, and competition for one ray is not the only cause. Competition breaks associativity, the trefoil and the adjunction here (#282, #283). A stuck star that drops out takes with it the stars its rays oblige, and breaks the trefoil counting classes (above) and associativity (#582's B, I.19) with no competition, as it breaks Lemma 5.2 (#291, I.3). An instantiation that removes a link breaks the adjunction with no competition (#290), as it breaks pre-execution (#180, I.2). Were it false, the two bracketings of these variable-free triples would agree, as Thm 5.20 prints.
- *Evidence* Lean theorem at snapshot (#282, #283, #290):
  - `Calibration.AssociativityCounterexample`: `associativity_fails`, `trefoil_fails`;
  - `Calibration.AdjunctionCounterexample`: `Sets.adjunction_fails`, `Classes.adjunction_fails_fin`, `Classes.adjunction_fails_one`;
  - `Calibration.LocatedBehavioursExamples`: `adjunction_fails`.

  Checked by hand by the coordinator ([record 7522064441](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7522064441)): PSR's three triples for Thm 5.21 counting classes, proved in Lean, in both counts, at the snapshot, in [#588](https://github.com/synthetic-research/transcendental-syntax/pull/588) (`Calibration.TrefoilCounterexample`: `trefoil_one_fails_holds`, `trefoil_roots_fails_holds`, `trefoil_fin_fails_holds`). Reported hand result (PSR), same record: #290 for Cor 5.22, counting classes and for `⊥R`.
- *Assumes* the ray-injective reconstruction; Def 3.15 read as printed, and not formalised; every `hMGU`; sets of entries, with Thm 5.21 for `⊥1`. Counting classes, Thm 5.21 fails too, by hand (above). The thesis's §§69.43, 69.44 and 69.46, under §64.7's shared-ray premise, are separate statements and a separate finding (I.19), with that premise read by hand.
- *Open* B1.4's positive theorem (I.18).

**I.5 · ES2022 Lemmas 6.5–6.6 fail as printed.**
- **The statement.** For `⊥fin` in both readings, and for `⊥1`, a singleton's orthogonal can be a behaviour with no member, not even `∅`, and `∅^⊥` contains #278's `U` and the loop `V`. "Fail as printed, for `⊥^fin`, which both sources fix here" (blueprint l. 234).
- *Owner* Calibration. *Contribution* Obstruction (published claim). *Significance* supporting: it blocks Thm 6.7's MIX case and Lemma 6.8's proof as printed (gate C3), and led to I.14.
- *Evidence* Lean theorem at snapshot: `Calibration.BehaviourNormalisationCounterexample` (`finClasses_lemma6_5_fails`, `finClasses_lemma6_6_fails`) (#286).
- *Assumes* the ray-injective reconstruction. *Open* Thms 6.7, 6.11 and 6.12 as printed, which are not formalised.

**I.6 · Other printed statements fail when read literally.**
- **The statement.**
  - Prop 5.9's (⇐) fails with any sequent and adapters (Figure 29): "Read literally, with any sequent and any adapters (Def 5.6 allows any star of two rays whose opposites occur), the (⇐) fails" (blueprint l. 326).
  - Thms 4.25–4.26 as printed fail with cuts or for the empty structure.
  - Def 3.8's "or equivalently" fails on sets of entries: "The loop's star lies in infinitely many correct saturated classes" (`Calibration/CyclicCoversExamples.lean` ll. 167–168), while the loop has one entry. This is an artefact of reading Def 2.27 as a set: "Counting classes makes the equivalence hold by definition, and ES2022 itself writes "Σ_{i=1}^∞ []" (p. 38)" (agent PSR, [record 7522064441](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7522064441)).
  - Lemma 3.13's printed equality is refuted (blueprint l. 143).
  - α-equivalence read literally is not symmetric.
  - Def 6.1's adapter condition read literally has no instance among indexed behaviours.
- *Owner* Calibration, and rows of the main library. *Contribution* Obstruction (published claims), Calibration. *Significance* supporting: each fixes a reading the library had to choose.
- *Evidence* Lean theorem at snapshot (#244, #250, #336):
  - `Calibration.LogicalCorrectnessExamples`: `prop5_9_literal_fails`;
  - `Calibration.CertifiabilityExamples`;
  - `Calibration.CyclicCoversExamples`: `loop_not_finiteClasses`, `loop_singleEntry`;
  - `Calibration.AlphaCounterexamples`;
  - `TranscendentalSyntax.LocatedBasis`: `not_printedAdapter`.

  That Def 3.8's failure is an artefact of the set reading: reported hand result (PSR), not checked by the coordinator ([record 7522064441](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7522064441)).
- *Assumes* the readings recorded row by row in the blueprint. *Open* A5, ES2020 Example 24's ring obstruction.

**I.19 · Thesis §§69.43 and 69.44 (associativity, trefoil) fail as printed, under their own premise in all readings of §64.7 examined, and §69.46 (the adjunction) under one reading of it (agents B14S and PSR).**
- **The statement.** §69.43's one premise is `⋒_C(Φ1, Φ2, Φ3) = ∅`, from §64.7: "a ray is shared when it is reachable, for each of the three, from one of its rays" ([record 7413578980](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7413578980)). B14S's triples:
  - **A:** `Φ1 = [−c]`, `Φ2 = [+c] + [−c]`, `Φ3 = [+b, +b′]`;
  - **B:** `Φ1 = [−e]`, `Φ2 = [−c, +c, +c, +e]` (#291's stuck star), `Φ3 = [+b, +b′]`.

  In both, the premise holds in the three readings of §64.7 examined, by walks, single links and locations: "under every reading of §64.7, whether by walks, single links or locations", and "The two sides differ already as sets of stars, so the failure does not depend on counting classes". The printed proof breaks where it assumes no ray is shared: "saturating `Φ2 ⊎ Φ3` uses up the `+c` that `Φ1` needed (A), and a part that never saturates drops out (B)". §69.44's trefoil assumes the same premise, and its proof rests on §69.43, so that proof fails too. This is a different statement from ES2022's Thm 5.20, whose failure under Def 3.15's premise is I.4, in Lean.
- **§69.44's statement fails too (agent PSR).** In the thesis's count, which counts classes, I.4's triples refute it for each orthogonality: B, `([−e], K, G)`, for `⊥1`; `([−e], K, [d])` for `⊥R`; and `(W, K, ∅)` for `⊥fin`. In each, the third party is inert or empty, so the premise holds in each reading of §64.7 examined, by walks, paths or single links: "in each of these triples, Φ3 is inert or empty. So the three-party premise holds under every path reading, and the same triples refute the statement in the thesis's count" (the coordinator, [record 7522064441](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7522064441)).
- **§69.46, the adjunction (agent PSR).** It is Cor 5.22 under the premise "⋒_C(Φa, Φb) = ∅", and the interaction map in §64.7's definition, "IM_C(Φ)", leaves `Φ` unbound (PSR, same record). Read `Φ` as `Φa ⊎ Φb`, the sum of the constellations the premise names. Then #283's two triples, one of them #282's, meet the premise, since nothing links in `Φa ⊎ Φb`, as `AdjunctionCounterexample`'s docstring reads it: "This module gives two triples that meet both premises, read as printed, and fail the conclusion" (`Calibration/AdjunctionCounterexample.lean` ll. 14–15). So does #290's triple (PSR). In the thesis's count, counting classes, #283's second triple fails the conclusion in Lean: "ES2022 Cor 5.22 and thesis §69.46 fail for `⊥^fin`, counting classes" (same file, l. 157), and they fail for `⊥1` too. #282's and #290's triples fail it on sets of entries, for `⊥1`, in Lean, and #290's counting classes too, by hand (I.4). "Only evaluating the premise over Φf ⊎ Φa ⊎ Φb, with walks, would exclude them" ([record 7522064441](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7522064441)).
- *Owner* Calibration, for the counterexamples (#582 for §69.43; #283 and #290 for §69.46); records, for their application to the thesis. *Contribution* Obstruction (published claim: the thesis's).
- *Significance* central: B1.4's gate named the thesis's form, §§69.43–69.44, as its positive target, and both statements are false as printed; B1.4 has since been re-scoped (I.18). Were it false, §69.43's premise would make the two bracketings of A and of B agree.
- *Evidence* Lean theorem at snapshot (#582): `Calibration.AssociativityWithoutSharingCounterexample` (`competitionNotAssoc_holds`, `competitionClassesNotAssoc_holds`, `stuckNotAssoc_holds`, `notD3Bridge_holds`). A, a second triple that keeps the entries but not the class count, and B each meet every premise of D3S's bridge, with an inert third constellation, for every `hMGU`, and their two bracketings differ. That `⋒_C` is then empty under each reading of §64.7 examined is by hand, in its docstring, since §64.7 is not formalised: a reported hand proof, [hand] in the record, "checked by me against the thesis text" by the coordinator. So #582 gives "a source-qualified obstruction to thesis §69.43, argued by hand" ([record 7416422222](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7416422222)).

  §69.44: checked by hand by the coordinator ([record 7522064441](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7522064441)), with PSR's triples, proved in Lean at the snapshot, in [#588](https://github.com/synthetic-research/transcendental-syntax/pull/588) (the theorems of I.4). There, §69.46's failure with no link across `Φa` and `Φb` is `adjunction69_46_fails_holds`. §69.46: Lean theorem at snapshot for the failure (#283, #290): `Calibration.AdjunctionCounterexample` (`Sets.adjunction_fails`, `Classes.adjunction_fails_fin`, `Classes.adjunction_fails_one`) and `Calibration.LocatedBehavioursExamples` (`adjunction_fails`). That the triples meet its premise, under that reading of §64.7, is a reported hand result: `AdjunctionCounterexample`'s docstring for #283's, and PSR for #290's (same record), as is #290's failure counting classes.
- *Assumes* the thesis's text as the records read it, and its count, counting classes, for §69.44. #582's triples are located, variable-free and colour-separated, with finitely many classes on both sides; PSR's other triples for §69.44 are variable-free. For §69.46, §64.7's unbound `Φ` is read as `Φa ⊎ Φb`.
- *Open* §69.46 under the reading of §64.7 over `Φf ⊎ Φa ⊎ Φb`, with walks, which would exclude these triples; B1.4 beyond #341 (I.18).

### Obstruction: the regime

**I.7 · In the base regime at N, case analysis cannot iterate: nothing computes parity or doubling.**
- **The statement.** In R_c⁺ at N, with no recursion: "the relation of a member of `⊢ N^⊥, 2`, R_c-admissible or not, is never parity's graph" (`Experiments/CaseTyped/Naturals/Parity.lean` ll. 191–200). Parity, doubling and halving are not PM functions, nor is addition at `N × N`. "Like parity, doubling is computed by no case-defined arrow, no class and no member." (PR #576 body)
- *Owner* CaseTyped. *Contribution* Obstruction (the regime).
- *Significance* central: in the base regime, finite pattern matching with typed duality cannot iterate the successor, so recursion there needs a new ingredient (I.1). Were it false, some case-defined arrow, class or member at N would compute parity or doubling.
- *Evidence* Lean theorem at snapshot (#525, #531, #576):
  - `Experiments.CaseTyped.Naturals.Parity`: `parityNoMember_holds`, `parity_no_caseArrow`;
  - `Experiments.CaseTyped.Naturals.PMCalibration`: `not_isPMFunction_doublingGraph`, `not_isPMFunction_additionGraph`, `Fixtures.fixtureNotPM_holds`;
  - `Experiments.CaseTyped.Naturals.DoublingObstructionProofs`: `doublingNotUnaryNormalForm_holds`, `doublingNoCaseArrow_holds`, `doublingNoMember_holds`.
- *Assumes* N's sorts and constructors (S3.N), which are supplied, and `Classical.choice`. The route is semantic, through D1-a at N, semantic determinacy and A2's normal form.
- *Open* closure under iterating the successor, as an independent target (P3).

**I.8 · Exponentials in P4's `M^rec`, and separately in PM: `Y^X` exists only when `X` is finite or `Y` has one closed value.**
- **The statement.** In `M^rec`, Lawvere's diagonal over enumerations of every generated type by arrows from N gives this: "M^rec has no exponential 2^N, not even a weak one". Moreover, "In M^rec, Y^X exists iff X is finite or Y has one closed value"; and "PM (M_c^N) has the same exponentials, for a different reason: its evaluations stabilise uniformly." ([record 7283809000](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7283809000))
- *Owner* records only. Lean states the PM half as the target `CaseTyped.Naturals.pmExponentials` (`Experiments/CaseTyped/Naturals/Targets.lean` l. 1407), not proved.
- *Contribution* Characterisation; Obstruction (the regime).
- *Significance* central: it bounds function objects in `M^rec` and in PM, by different mechanisms. In `M^rec`, Lawvere's diagonal applies under its hypotheses, the enumerations of the generated types from N and the closure under the diagonal composite; it is no obstruction to exponentials for recursion in general, and DG's §4 lists the ways out, partial function objects among them. Were it false, `M^rec` would have a `2^N`, at least a weak one at `X = 1`.
- *Evidence* reported hand proof by DG, with DG's script checks, verified by VDG: "every result of DG's record stands" ([record 7284614656](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7284614656)). Lean: "nothing here is formalised" ([7283809000](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7283809000)).
- *Assumes* `M^rec` as P4 fixed it: total, deterministic SCT members of B_rec, up to function equality, composed by the cut-union. Either convention.
- *Supplied* N, the SCT class and the folds as syntax. *Derived* products by parametrised runs (Lemma P).
- *Open* Lean (P3 item 10; P4 item 11). Cross-listed under IV; for its classical part see V.1.

**I.9 · No initial object at N, and no initial generated type.**
- **The statement.** "`M_c^N` has no initial object" (`Experiments/CaseTyped/Naturals/Targets.lean` ll. 1127–1132): every type has a closed value, and constant arrows at two values differ. The same holds among the inhabited generated types.
- *Owner* CaseTyped. *Contribution* Obstruction (the regime). *Significance* supporting: it follows from every type being inhabited (Z2), so 0 has to be added (IV.6).
- *Evidence* Lean theorem at snapshot (#534, #538): `Experiments.CaseTyped.Naturals.NoInitialObject` (`noInitialObject_holds`); `Experiments.CaseTyped.ConstantArrowsAt` (`noInitialType_at`).
- *Supplied* inhabited sorts. *Derived* the separation of constant arrows.

### Representation and characterisation

**I.10 · What case analysis computes at N is PM.**
- **The statement.** "*PM ⊆ image*: every function of `PM(A, B)` is the relation of a case-defined arrow" (`Experiments/CaseTyped/Naturals/Targets.lean` ll. 799–810). The converse holds too, so `M_c^N ≅ PM`.
  - A relation is a PM function exactly when some functional member has it.
  - PM is a category with no hypothesis on unifiers.
  - `NatHom` → PM is fully faithful under `HMGU`.
  - The generated types embed fully and faithfully, but not essentially surjectively, and with no retraction onto the image.
- *Owner* CaseTyped, partly as a comparison. *Contribution* Representation, Characterisation. *Significance* supporting: it gives I.7's boundary its exact form, a constant or a translation on boxes.
- *Evidence* Lean theorem at snapshot (#531, #538, #547, #558):
  - `Experiments.CaseTyped.Naturals.PM`: `pmAdequacy_holds`;
  - `Experiments.CaseTyped.Naturals.PMMembers`: `isPMFunction_iff_functionalMember`;
  - `Experiments.CaseTyped.Naturals.PMCategory`: `natHomPMComparison_holds`;
  - `Experiments.CaseTyped.Naturals.GeneratedEmbeddingImage`: `generatedEmbeddingFiniteSorts_holds`;
  - `Experiments.CaseTyped.Naturals.GeneratedEmbeddingRetractionProofs`: `generatedEmbeddingNoRetraction_holds`.
- *Supplied* N, `z`, `s`, and determinacy (functional members). *Derived* the comparison's image. Cross-listed under IV.

### Repair

**I.11 · The contraction theorem, ES2022 Thm 2.25 and thesis §49.38, in the objective, ray-injective fragment.**
- **The statement.** "Every sequence of steps that removes every edge, in any order, has one step per edge and ends at one vertex, whose free rays are the actualisation up to equivalence along the composite free-port bijection." (blueprint l. 140) Such a sequence exists under `SingleEquationMGUExists`, and for every signature through the bridge.
- *Owner* stellar resolution; the bridge. *Contribution* Repair, Calibration. *Significance* supporting: gates A2–A4.
- *Evidence* Lean theorem at snapshot (#139, #140, #141, #147, #148, #153, #161):
  - `TranscendentalSyntax.ContractionSequence`: `ContractionStage.contraction_reaches_actualisation`;
  - `TranscendentalSyntax.BinaryUnifierCorrespondence`: `ContractionStage.contraction_reaches_actualisation_certified`;
  - `Calibration.TwoPlusTwo`: `figure14_ends_at_four`.
- *Assumes* ES2022's nondeleting `Φ+φ` on correct, ray-injective diagrams with objective links, and principal unifiers. It is not the unrestricted thesis contraction.
- *Open* A5; thesis §50.7 at the source level.

**I.12 · Partial pre-execution and confluence, repaired.**
- **The statement.** Take the objective fragment with disjoint selections closed under `op`, under `hMGU`. With separation (H1′) and normalisation (H2), `Ex_{A∪B}(Ex_B(Φ))` and `Ex_{A∪B}(Φ)` have the same sets of entries. Over tree components with unique partners and renaming links, they are equivalent presentations, multiplicities included (blueprint ll. 180, 189).
- *Owner* stellar resolution. *Contribution* Repair. *Significance* supporting: B0's exit, with I.2 as its boundary.
- *Evidence* Lean theorem at snapshot (#184, #191, #195, #197, #199, #220): `TranscendentalSyntax.PartialExecutionSets` (`rayInjectiveExecutionEntries_confluence`); `TranscendentalSyntax.PartialExecutionTrees` (`rayInjectiveExecutionRaw_expansion_ofTrees`).
- *Open* whether H1′ and H2 are necessary.

**I.13 · Associativity and the adjunction, repaired for linear pairs.**
- **The statement.** On sets of entries, the adjunction holds when a recolouring splits the links (#284). Take triples whose union is a colour-separated linear pair, with at most one partner per ray. Then Thms 5.20–5.21 and Cor 5.22 hold in the stated readings, "a further restriction (#58's evidence label 6), not the printed premises" (blueprint l. 169).
- *Owner* stellar resolution. *Contribution* Repair. *Significance* supporting: it is the positive side of I.4. Its hypotheses, a colour-separated linear pair with selections closed under `op`, under `hMGU`, or a recolouring that splits the links, are sufficient, not shown necessary; "at most one partner per ray" alone is not the stated condition.
- *Evidence* Lean theorem at snapshot (#284, #292, #341):
  - `TranscendentalSyntax.ExecutionAdjunction`: `orthogonalOne_adjunction`;
  - `TranscendentalSyntax.LinearTrefoil`: `Locations.LinearPair.executionAssoc_entries`, `Locations.LinearPair.trefoil_orthogonalFin`, `adjunction_of_seesExecution`.
- *Assumes* `hMGU`; colours separated; selections closed under `op`. *Open* B1.4's positive half: the thesis's form fails as printed (I.19), and conditions per bracketing are a hand sketch (I.18).

**I.14 · Behaviours relative to a universe repair Lemmas 6.5–6.6, Prop 5.23 and Lemma 6.4.**
- **The statement.**
  - Relative to the normalising constellations, Lemmas 6.5–6.6 hold in both readings (#287).
  - Relative to a universe that is the pole of the relation, Prop 5.23, the tensor's associativity and Lemma 6.4 hold for behaviours whose pre-tensors lie in it (#288).
  - Located universes, linear located universes, colouring by address and stable sites carry this towards MLL (#290–#294).

  "A proposed repair, not the sources' semantics" (blueprint l. 235).
- *Owner* stellar resolution. *Contribution* Repair, Infrastructure. *Significance* supporting: C3's chosen route (option 1).
- *Evidence* Lean theorem at snapshot (#287, #288, #290–#294): `TranscendentalSyntax.RelativeBehaviours` (`PreBehaviour.lemma6_5_in`, `PreBehaviour.lemma6_6_in`); `TranscendentalSyntax.RelativeConnectives` (`PreBehaviour.IsPole.prop5_23_in`).
- *Assumes* the universe as a parameter. For behaviours, Prop 5.23's pre-tensor hypothesis amounts to `A ⊆ B`. *Open* the Def 6.1 basis and Thm 6.7 (C3).

### Calibration

**I.15 · ES2022's worked executions, and Prop 5.17(2).**
- **The statement.** ES2022 Example 2.9 has one correct saturated class, with entry `[4]`. The thesis's §52.3 example has two classes with one output `[X]`, so execution counts classes. #289 proves ES2022 Prop 5.17(2) "for `⊥^fin` and `⊥^1` in both readings, by currying with no execution" (#58's checkpoint of 2026-12-04).
- *Owner* Calibration; stellar resolution. *Contribution* Calibration. *Significance* supporting.
- *Evidence* Lean theorem at snapshot (#141, #153, #289): `Calibration.TwoPlusTwo` (`figure14_ends_at_four`); `TranscendentalSyntax.BehaviourConnectives` (`tensor_assoc_orthogonalFinClasses`).

**I.20 · IN's trefoil identity holds wherever a triple's two bracketings are presentation-equivalent (#583).**
- **The statement.** The 2026 Isbell-nuclei paper (IN) derives its trefoil identity, Prop. 12, from an associative execution product (V.6). #583 transfers it triple by triple, since the library's execution is not associative on all constellations (I.4, I.19):
  - "IN's trefoil identity holds for every integer measurement that does not see presentations, wherever a triple's two bracketings are equivalent presentations" ([record 7416891857](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7416891857));
  - so it holds "on colour-separated linear pairs with finitely many classes, under exactly `executionAssoc_presentationEquivalent`'s hypotheses" (same record), the associativity theorem of `TranscendentalSyntax.LinearTrefoil` (I.13);
  - its one measurement is minus `finiteClassCountOrZero`, "which is the finite class count, and `0` both for no class and for infinitely many. So it is a totalised measurement, not a cardinality", and "the measurement cannot recover the finiteness observation" (same record).
- *Owner* stellar resolution; Calibration, for the regression. *Contribution* Calibration: "a transfer lemma, recorded as a calibration under D3, not foundational progress" (same record). *Significance* supporting: "IN's Prop. 12 is a consequence of associativity and a chosen measurement, not a test of associativity" (same record).
- *Evidence* Lean theorem at snapshot (#583): `TranscendentalSyntax.TrefoilMeasurement` (`trefoilIdentity_of_presentationEquivalent`, `Locations.LinearPair.trefoilIdentity`, `measureRespectsPresentation_neg_finiteClassCountOrZero`); `Calibration.TrefoilMeasurementExamples` (`finiteClasses_not_recovered`).
- *Supplied* "IN's definitions, integer values, and the product of `X` and `Y` read as `ex(X ⊎ Y)`" (#583's body).
- *Open* "neither IN's Def. 11 nor B1.4's positive theorem beyond #341 is established, and neither B1.4 nor D3 is closed"; IN's later results; and, queued for D3, "a fixed, independently motivated measurement on #582's non-associative fixtures, and which interference it sees or misses" (same record).

### Infrastructure

**I.16 · Execution, indexed by ray-injective diagram classes.**
- **The statement.** `Execution` indexes outputs by ray-injective correct saturated diagram classes, B1.0's choice. It is invariant under presentation and reified as a constellation. "Counting classes implies counting entries, not conversely." (blueprint l. 229)
- *Owner* stellar resolution. *Contribution* Infrastructure. *Significance* supporting: every result above names its reading of `|Ex|`.
- *Evidence* Lean theorem at snapshot (#135, #136, #146, #171): `TranscendentalSyntax.Execution` (`rayInjectiveExecution_ofClosed`); `TranscendentalSyntax.ExecutionConstellation`; `TranscendentalSyntax.PresentationExecution`.
- *Open* none here. The literal Def 2.16 domain, the alternative to this indexing, is settled by hand: each literal reading trivialises execution or makes every execution finite (I.2).

**I.17 · `HMGU` is proved by the bridge and assumed by the libraries.**
- **The statement.** `ScopedEquation.singleMGUExists_fin_certified` proves principal unifiers for every signature, from the 18 retained `FiniteModel` modules. No library imports the bridge, so `HMGU` stays a hypothesis wherever it is used.
- *Owner* the bridge; generic mathematics (`FiniteModel`). *Contribution* Infrastructure. *Significance* supporting: "`Integration`, the `HMGU` discharge" is held (#58's checkpoint of 2026-12-04).
- *Evidence* Lean theorem at snapshot: `TranscendentalSyntax.BinaryUnifierCorrespondence` (`ScopedEquation.singleMGUExists_fin_certified`).
- *Open* `Integration`: approved on 2026-12-04 under constraints, and held.

### Hypothesis and open

**I.18 · Open at I.**
- B1.4's positive theorem. #58's gate named the thesis's form, §§69.43–69.44 under §64.7's shared-ray premise: "The target is open" (#58's checkpoint of 2026-12-04). That form fails as printed (I.19): §69.43 on #582's Lean counterexamples, and §69.44 by hand, with §64.7's premise read by hand in both. When #582 landed, B1.4 was re-scoped in #58's body, as #582's review decided: "The negative half is accepted, and the unconditional thesis target retired"; "#341's `LinearTrefoil` is the restricted positive theorem" (I.13); "A wider claim per bracketing is conjectural sufficiency" ([record 7416422222](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7416422222)). Conditions per bracketing, (Sep) and (H2′), are a hand sketch ([record 7413578980](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7413578980)).
- A5.
- FS's recursion in Lean.
- `≃_in`'s pole for members with internal sites, which is unstated ([record 7411227784](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411227784)).
- Lean targets stated, not proved: `CaseTyped.dEqualsDc` (`D = D_c` on the admissible wired-cut domain), `CaseTyped.interpDualC` and `CaseTyped.testsDualC`, P3's Kleene and fold targets, and P1b's 36 sliced targets (`docs/case-typed-ledger.tsv`).
- *Contribution* Hypothesis. *Significance* supporting.

## II. Meaning: which observations determine substitutability? (What determines mathematical meaning?)

**Research continuations, not indexed one by one.** Of the hand studies posted on #58 as research continuations, records 7416903774–7421268559, those whose titles name II up to record 7418380643 were checked by hand by the coordinator, who found no false claim and one gap ([records 7418155062](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7418155062) and [7520622014](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7520622014)), and the later ones are reported hand results, not checked.

### Characterisation and derivation

**II.1 · In R00, interaction generates an extensional identity (Theorem D2).**
- **The statement.** Over any placement, two admissible-shaped constellations are `~E` "exactly when every test of `𝒰ᵒ_L` is orthogonal to both or to neither" (`Experiments/LocalisedStellar/AdmissibleSeparation.lean` ll. 1042–1043). When they differ, they are separated in both directions. Off the admissible sector, disputes keep information that no verdict reaches (the shadow lemma, by hand).
- *Owner* LocalisedStellar. *Contribution* Characterisation; Derivation, relative to R00's primitives.
- *Significance* central: "In R00, interaction generates an extensional identity (D2)" ([record 7236462179](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7236462179)). Were it false, the verdicts of `𝒰ᵒ_L`'s tests would not determine `~E` on admissible-shaped constellations.
- *Evidence* Lean theorem at snapshot: `Experiments.LocalisedStellar.AdmissibleSeparation` (`erasedEquivalent_iff_orthogonal_shaped`, `separated_both_ways`); `Experiments.LocalisedStellar.ErasedSeparation` (`erasedEquivalent_iff_partitions`, M2.9). Reported hand proof, and script check on 4,780 pairs [[record 7224838632](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7224838632)].
- *Assumes* R00's items and H1–H4; MLL without units.
- *Supplied* formulas, addresses, basis generators and admissibility. *Derived* the pass/fail identity and its characterisation.
- *Open* members off 𝐀 that only disputes separate.

**II.2 · In R_c⁺, `≃_c` is equality of closed-point relations.**
- **The statement.** "two non-empty R_c-shaped candidates at `{i : A, o : B}`, between generated types, are `≃_c` exactly when their closed-point relations `R_f` are equal" (`Experiments/CaseTyped/Targets.lean` ll. 515–518). Points are `≃_c` exactly when their instance sets are equal.
- *Owner* CaseTyped. *Contribution* Characterisation. *Significance* supporting: under the regime's pole, the meaning of an arrow is its relation; contrast II.5 and II.7.
- *Evidence* Lean theorem at snapshot (#487, #488): `Experiments.CaseTyped.ArrowRelations` (`equivCIffRel_holds`); `Experiments.CaseTyped.PointBiorthogonals` (`equivC_point_iff`).
- *Supplied* S0.*: typed duality, H3_c, `P_sh` and the interface tests. *Derived* the identity.
- *Open* arrows off the candidates.

### Obstruction

**II.3 · Interfaces that read each ray on its own cannot determine `⊥1` (B1.5's negative half).**
- **The statement.** Take `[+p(X), +q(X), c]` and `[+p(X), +q(Y), c]`, "two centres that differ only in a shared variable" (PR #281 body). Beside `[−p(a)] + [−q(b)]` they have no class and exactly one. No per-ray interface tells them apart, and `⊥fin` does not separate them.
- *Owner* Calibration; Experiments. *Contribution* Obstruction against per-ray interfaces.
- *Significance* central: observation is not local to rays, since sharing a variable across rays is observable. Were it false, some interface reading each ray on its own would determine `⊥1` here.
- *Evidence* Lean theorem at snapshot (#281): `Calibration.ContextualSharingCensus` (`sharing_decides_orthogonalOne`, `not_orthogonalOneClasses_shared`); `Experiments.PortwiseShape` (`orthogonalOneClasses_not_perRayAlpha`).
- *Assumes* both colours selected; counting classes, and on sets of entries for every `hMGU`.
- *Open* B1.5's positive half for ES2022's own calculus.

**II.4 · `⊥R` reads presentations (B1.6).**
- **The statement.** `[f(X)]+[f(X)]` and `[f(X)]+[f(Y)]` present one constellation, yet their `Roots` differ. `⊥R` is therefore read on presentations, option (c), and does not descend to the α-quotient.
- *Owner* Calibration; stellar resolution. *Contribution* Obstruction (published definition: Def 5.1's `⊥R` on the quotient). *Significance* supporting.
- *Evidence* Lean theorem at snapshot (#135; [comment 6361655605](https://github.com/synthetic-research/transcendental-syntax/issues/135#issuecomment-6361655605)): `Calibration.OrthogonalityExamples` (`roots_depends_on_presentation`); `Calibration.RootsOrthogonalityExamples`; `TranscendentalSyntax.RootsOrthogonality`.

**II.5 · Function-only interfaces fail B1.5's contract over the sequent's own tests.**
- **The statement.** The constant and its ground split compute one function. Yet raw `⊥1` (both readings), class multiplicity and `⊥R` separate them; `⊥fin` does not. With admissibility by B18's typing rule proved, "no interface that sees only the arrow's function meets B1.5's contract over the sequent's own tests" (PR #561 body).
- *Owner* CaseTyped. *Contribution* Obstruction against function-only interfaces.
- *Significance* central: ES2022's raw observations, run in R_c⁺, see more than the extension. Were it false, some interface that sees only the arrow's function would meet B1.5's contract over the sequent's own tests.
- *Evidence* Lean theorem at snapshot (#557, #561): `Experiments.CaseTyped.ConstantSplitCensusProofs` (`inputPointContractFails_holds`, `rawEmptyTestContractFails_holds`); `Experiments.CaseTyped.BoundaryTestCensusProofs` (`inputEvaluationContractFails_holds`, `rawDomainContractFails_holds`).
- *Assumes* every closed value of every generated type; both boundary colours selected; B1.5's own execution.
- *Supplied* the test class, B18. *Open* the single two-ray star's census, which is stated but not proved.

**II.6 · Beyond composition, the supplied universal constructions fail up to the contextual equalities.**
- **The statement.** Copairing respects contexts and β holds, but "η and uniqueness fail at the smallest example" ([plan 7284732686](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7284732686), l. 564). No generated type is terminal for the case-defined arrows up to `ContextEquiv` or `PairingContextEquiv`, while `1` is terminal up to `≃_c`. Contexts that also pair are strictly finer than `ContextEquiv` on two ill-split arrows.
- *Owner* CaseTyped. *Contribution* Obstruction (the regime). *Significance* supporting.
- *Evidence* Lean theorem at snapshot (#532–#534, #546, #550):
  - `Experiments.CaseTyped.CoproductContextProofs`: `copairBetaContext_holds`;
  - `Experiments.CaseTyped.CoproductContextCalibration`: `copairEtaNotContextual_holds`;
  - `Experiments.CaseTyped.CoproductEtaProofs`: `etaCriterionJointHitting_holds`;
  - `Experiments.CaseTyped.CaseArrowContextProofs`: `noTerminalCaseArrow_holds`, `unitTerminalOnlyUpToEquivC_holds`;
  - `Experiments.CaseTyped.PairingContextProofs`: `jointHittingSeparation_holds`.
- *Assumes* per-star arrows; `HMGU` where composites must exist. *Supplied* the injections, copairing and pairing, as syntax.
- *Open* whether the contextual quotient has any terminal object.

**II.7 · Once recursion is present, the regime's test equality is intensional.**
- **The statement.** One generic test, `[−i(v)] ⊎ ([+o(0)] + [+o(2)])`, separates two presentations of doubling, while equality of observed outputs (`≃_in`) is preserved by cuts. "So once recursion is present, the regime's test equality is intensional, and the equality for functions must be chosen (`≃_in`), not read off `≃_c`." ([record 7411227784](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411227784))
- *Owner* records only. *Contribution* Obstruction (the regime).
- *Significance* central: with recursion, function extensionality is not derived from the observations. Were it false, `≃_c` would not separate these two presentations of doubling.
- *Evidence* reported script check and reported hand proof [[record 7411227784](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411227784); [`evidence/recursion-FS/`](https://github.com/synthetic-research/transcendental-syntax/tree/63c0243b/evidence/recursion-FS) at 63c0243b, as recorded].
- *Supplied* `≃_in` (S2.in). *Open* `≃_in`'s pole with internal sites. Cross-listed under I.

**II.8 · In #575's cut chains, the five observations are blind to the swap of `2`, and class multiplicity alone sees every other fully split permutation of three or more values.**
- **The statement.** #578, in the scope of its review:
  - **At `2`** (`swapTwoContextual`): every two fully split permutations of `2` are contextually equivalent in all five observations of #575, at every cut context, every two fillings, every test of `SplitOrVarPointTestClass` and every selection of both boundary sites' colours. "The split identity and the swap have different guarded partitions, so the guarded partition is not the contextual equivalence's kernel, and #575's soundness has no converse here" ([record 7413476070](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7413476070)). This is a counterexample to the converse of #575's soundness (II.11).
  - **From three closed values** (`permutationVisible`): class multiplicity alone separates every fully split permutation `σ` other than the identity from the identity. With `i : 2 → X` before the hole and the indicator of `b = σ(a)` after it, every filling by `σ` has 2 classes against the split test and every filling by the identity 3; with `HMGU`, the two are not contextually equivalent. The other observations' kernels at three or more values are not characterised, and finiteness relates every two arrows of the fragment (#575's `contextualFin`).
  - **Entry support** separates the swap of `2` in a one-step context, under `HMGU`: the lone consumer differs (`entrySwapSeparator`).
  - **Pairing** separates the swap, by hand only. After `⟨hole, id⟩` and a `q : 2 × 2 → 2`, "the identity's composite is the identity of `2`, 2 classes, and the swap's is a constant, 3 classes" ([record 7411236719](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411236719)). So the blindness belongs to linear contexts.
  - By script, counting also identifies all the global points of `2` in chain contexts (same record).
- *Owner* CaseTyped; records for pairing. *Contribution* Obstruction (the observations' faithfulness, in linear cut contexts); Characterisation (class multiplicity, from three values).
- *Significance* central: #575's soundness has no converse for these five observations, and the result "refutes faithfulness of these observations on the supplied automorphisms in these linear contexts" ([record 7413476070](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7413476070)). Were it false, one of the five would separate the swap of `2` from the identity in some cut chain. It is a negative constraint on using these observations to represent equivalence witnesses, not an impossibility result for identifications derived from interaction: a coarse contextual equality of arrows is not a witnessed identification.
- *Evidence* Lean theorem at snapshot (#578): `Experiments.CaseTyped.ContextualPermutationsProofs` (`swapTwoContextual_holds`, `permutationVisible_holds`); `Experiments.CaseTyped.ContextualPermutationsCalibration` (`entrySwapSeparator_holds`). Before it, at the split tests alone: `Experiments.CaseTyped.ContextualSufficiencyFullProofs` (`splitMultiplicityStated_holds`, #570). Reported script check: the swap "is invisible in all 14,952 chain contexts with one or two holes", every nontrivial permutation of 3 or 4 values is separated, and the global points of `2` [[record 7411236719](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411236719); [`evidence/higher-structure-HS/claims_check.py`](https://github.com/synthetic-research/transcendental-syntax/blob/63c0243b/evidence/higher-structure-HS/claims_check.py) at 63c0243b, as recorded]. Reported hand proof, checked by the coordinator: the pairing context.
- *Open* one fixed observation under a genuinely enlarged class of contexts, such as pairing, in Lean; which smaller interface keeps the automorphisms' distinctions.

**II.9 · Branch multiplicity and provenance escape `≃_c` (the H-track).**
- **The statement.** Ill-split constellations are `≃_c`, since each fails every test, yet they differ in branch multiplicity (HD4a). Whether a composite is admissible depends on its bracketing (HD3d). What a composite records depends on the presentation of a `≃_c` second factor (HD3e). So `≃_c` is no congruence on non-functional members.
- *Owner* CaseTyped. *Contribution* Obstruction (the regime). *Significance* supporting.
- *Evidence* Lean theorem at snapshot (#501, #502, #505): `Experiments.CaseTyped.AnchoredProbes` (`equivC_of_not_splitsWellShaped`); `Experiments.CaseTyped.ProvenanceCalibration` (`calBracketing`, `calCollapse_not_equivC`).
- *Assumes* `HMGU` for existence.

### Characterisation: B1.5's positive results and contexts

**II.10 · The direct tests' observations, exactly (B1.5's positive half).**
- **The statement.** Over case-defined arrows between generated types:
  - at closed points with `∅` or `ε`, class multiplicity agrees exactly when the star counts do, so the star count is its minimal interface. One-star reads `⊥1` and `⊥R`, and `⊥fin` is constant;
  - at split co-points and typed points, the guarded partition meets the contract for class multiplicity, `⊥1` counting classes and `⊥R`. Every interface meets it for `⊥fin`, and the sharing does for the entries;
  - at mixed tests, "The classes at a mixed test are indexed by a type." (PR #573 body) The guarded partition meets the contract for class multiplicity there; no converse and no minimum are claimed, and the count is the repository's ray-injective reconstruction, not literal ES2020 correctness.
- *Owner* CaseTyped. *Contribution* Characterisation. *Significance* supporting: the exact content of ES2022's observations on the fragment. The regime's pole `P_sh` is constant there.
- *Evidence* Lean theorem at snapshot (#564, #566, #570, #571, #573):
  - `Experiments.CaseTyped.ContextualSufficiencyProofs`: `multiplicityKernel_holds`;
  - `Experiments.CaseTyped.ContextualSufficiencyKernels`: `orthogonalOneKernel_holds`, `rootsKernel_holds`, `finConstant_holds`, `entriesKernel_holds`;
  - `Experiments.CaseTyped.ContextualSufficiencyFullTable`: `splitOrVarPointMultiplicity_holds`, `splitOrVarPointEntries_holds`;
  - `Experiments.CaseTyped.ContextualSufficiencyMixedProofs`: `jointForkSemantic_holds`, `mixedCensus_holds`, `mixedMultiplicity_holds`, `mixedPoleConstant_holds`.
- *Assumes* #564's fragment and `SplitOrVarPointTestClass`. *Open* interfaces strictly between a constellation and its function.

**II.11 · Over finite chains of actual cuts, the guarded partition is sound for five observations: Exit B1, for this fragment, interface and observation family.**
- **The wired-cut partition law (#572), a law about the interface.**
  - "An interface meets B1.5's contract for class multiplicity exactly when it refines the star count" (`Experiments/CaseTyped/ContextualCuts.lean` ll. 197–208).
  - The guarded partition is a congruence for the wired cut, with "Not claimed: the converse, nor any quotient by it." (ll. 322–329)
  - The direct-test kernels are no congruence.
  - The sharing is preserved by cut: "invariance of the representation under cut, not a compression" (PR #574 body).
- **Observational soundness (#575), a separate theorem.** The contextual equivalence is defined from contexts, tests and observations alone, and mentions no interface:
  - *contexts:* finite well-typed sequential chains of actual cuts on both sides, each factor an arrow of #564's fragment, at every cut atom, execution, relocation, presentation and order of the cuts;
  - *tests:* `SplitOrVarPointTestClass` at the far types, with both boundary sites' colours selected (`MatchesBoth`);
  - *observations:* class multiplicity, `⊥1` counting classes, `⊥R` in both readings (each at every `hMGU`), and `⊥fin` counting classes, which relates every two arrows of the fragment (`contextualFin`).

  `contextualSoundness`: arrows of one guarded partition are related in each of the five. "No `HMGU`: soundness asserts no existence" (`Experiments/CaseTyped/ContextualCutContexts.lean` ll. 417–418). The existence of fillings (`fillingExists`) and transitivity (`contextualSymmTrans`) use `HMGU`, and the relation holds vacuously at a context with no filling.
- **Not preserved, or not included.** Entry support is refuted: a one-step context separates two arrows of one guarded partition (`entryContextSeparator`). `⊥1` on sets of entries is not among the five; #575's body reports a separator by hand. The observations are read at the fillings, not transported to raw composites, and they are not the regime's pole `P_sh`.
- *Owner* CaseTyped. *Contribution* Characterisation (soundness, one direction); Obstruction (the direct kernels; entry support).
- *Significance* central: Exit B1 is recorded as met "for the role-X R_c⁺ case-defined arrow fragment between generated types, guarded-partition interface, finite well-typed sequential actual pre-/post-cut contexts, SplitOrVarPointTestClass at the far types, and MatchesBoth selections", for these five observations, and "This is a positive contextual sufficiency result, not unrestricted stellar compositionality or full abstraction" ([record 7413018045](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7413018045)). Were it false, this candidate interface would require refinement or replacement.
- *Evidence* Lean theorem at snapshot:
  - #572: `Experiments.CaseTyped.ContextualCutsProofs` (`multiplicityContract_holds`, `guardedPartitionCongruence_holds`); `Experiments.CaseTyped.ContextualCutsCalibration` (`splitCutSeparator_holds`, `entryCutSeparator_holds`);
  - #574: `Experiments.CaseTyped.ContextualSharingProofs` (`sharingCongruence_holds`, `compositesEquivalent_holds`);
  - #575: `Experiments.CaseTyped.ContextualCutContextsProofs` (`contextGuardedLaw_holds`, `contextCongruence_holds`, `contextualSoundness_holds`, `fillingExists_holds`, `contextualFin_holds`, `contextualSymmTrans_holds`); `Experiments.CaseTyped.ContextualCutContextsCalibration` (`entryContextSeparator_holds`).
- *Assumes* `HMGU` for fillings and transitivity only; "the relation holds vacuously where no filling exists" (#58's checkpoint of 2026-12-04). Reflexivity is invariance across the fillings of one initial presentation, not descent to a quotient.
- *Open* the converse, which fails for all five observations (II.8); the relation's own stability under further contexts, since `contextCongruence` concerns guarded-partition equality; B1.4.

**II.12 · Context equivalence is the capped hitting function.**
- **The statement.** On per-star arrows between generated types, "two arrows are interchangeable in every context exactly when they have the same capped hitting function" (PR #526 body). The iff needs `HMGU` and an atom of sort `1`. With contexts that also pair, `SameJointHitting` "refines `SameHitting`, strictly" (PR #537 body), and it is the greatest such relation. With contexts whose fixed arrows are case-defined, the case-defined arrows get exactly `≃_c`.
- *Owner* CaseTyped. *Contribution* Characterisation. *Significance* supporting: substitutability for the supplied context grammars.
- *Evidence* Lean theorem at snapshot (#526, #537, #541, #554):
  - `Experiments.CaseTyped.ContextualCongruenceProofs`: `contextEquiv_iff_sameHitting`;
  - `Experiments.CaseTyped.PairingContextProofs`: `jointHittingGreatest_holds`;
  - `Experiments.CaseTyped.PairingContextReadingProofs`: `pairingContextCompletenessClosedEndpoints_holds`;
  - `Experiments.CaseTyped.CaseDefinedContextProofs`: `restrictedContextEquivIsEquivC_holds`.
- *Supplied* the selected execution (#512), the contexts and the formers.

**II.13 · When a composite is a function (relative determinacy).**
- **The statement.** A composite is `≃_c` to a case-defined arrow exactly when `ContextOK ∧ ReachablyFunctional`. Reachable totality with reachable functionality holds exactly when some case-defined arrow has the composite's relation.
- *Owner* CaseTyped. *Contribution* Characterisation. *Significance* supporting.
- *Evidence* Lean theorem at snapshot (#510, #516, #523): `Experiments.CaseTyped.ContextDeterminacy` (`composite_equivC_caseArrow_iff`); `Experiments.CaseTyped.ContextRepair` (`exists_caseArrow_compositeRel_iff`).
- *Supplied* `ContextOK`, an experimental predicate.

### Infrastructure

**II.14 · The regime's proof base: grounding, relational invariance and the tree lemma.**
- **The statement.**
  - F1, grounding: a diagram is correct exactly when it has a sorted ground solution.
  - F2, RIT: a skeleton correspondence that keeps partners and ground port relations keeps the verdict.
  - F3: the tree lemma and the single shadow need `BundleRaysApart` and `BundleRaysReached` at R00 sites, where they fail in general (CE1, CE2).
- *Owner* CaseTyped. *Contribution* Infrastructure; Obstruction (CE1 and CE2, against the records' unqualified T2). *Significance* supporting.
- *Evidence* Lean theorem at snapshot (#480–#483; [record 7295017810](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7295017810)):
  - `Experiments.CaseTyped.Grounding`: `pairDiagram_correct_iff_groundCorrect`;
  - `Experiments.CaseTyped.RelationalInvariance`: `RelationalCorrespondence.psh_iff`;
  - `Experiments.CaseTyped.TreeComponents`: `shadowClassCount_one_iff_covers`;
  - `Experiments.CaseTyped.TreeCalibration`: `Fixtures.fixtureCE1_holds`, `Fixtures.fixtureCE2_holds`.
- *Assumes* F1's (⇒) needs only the typing (Z2): neither inhabited bases nor `hMGU`. *Open* cycles (C1).

### Hypothesis and open

**II.15 · Open at II.**
- One fixed observation under a genuinely enlarged class of contexts, such as pairing, or the smaller interface that keeps the automorphisms' distinctions (II.8).
- Interfaces strictly between a constellation and its function.
- A complete observational semantics: II.11's converse fails for its five observations (II.8), and their contextual kernels are not characterised.
- The contextual relation's own stability under further contexts (II.11).
- B1.5 for ES2022's calculus beyond R_c⁺'s fragment.
- *Contribution* Hypothesis.

## III. Judgment: when does finite evidence justify all tests?

**Research continuations, not indexed one by one.** Of the hand studies posted on #58 as research continuations, records 7416903774–7421268559, those whose titles name III up to record 7418380643 were checked by hand by the coordinator, who found no false claim and one gap ([records 7418155062](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7418155062) and [7520622014](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7520622014)), and the later ones are reported hand results, not checked.

### Characterisation

**III.1 · In R_c⁺, membership is a finite syntactic shape (internal completeness).**
- **The statement.**
  - The co-points of a generated type are `∅` and the exhaustive disjoint families; up to `≃_c` exactly two remain.
  - A type's members are its typed one-star points, "generic, partial and correlated points included" (`Experiments/CaseTyped/Targets.lean` ll. 419–429).
  - `X^⊥⊥` is given by instance sets.
  - "an R_c-admissible arrow `A → B` between generated types is a member of `⊢ A^⊥, B` exactly when it is exhaustive at its input" (ll. 444–455).
  - Every member of `⊢ A^⊥, B` is an exhaustive R_c-shaped arrow (D1-a).
  - With P2's empty sort (#584), "an RA arrow is a member exactly when it is exhaustive at its input, in all cases" (#584's body), but at an uninhabited input the sequent has no test, so every constellation of the universe is a member: there "the classification of arrows rests on the supplied RA (S2) with Z2 (S1), not on membership" (same body; IV.6).
- *Owner* CaseTyped. *Contribution* Characterisation; Derivation, relative to R_c⁺'s supplied regime.
- *Significance* central: #58's III finding. Passing every test is decided by a finite check. Were it false, membership would not be this shape check: some member would not be an exhaustive R_c-shaped arrow, or some exhaustive one would not be a member.
- *Evidence* Lean theorem at snapshot (#484, #487, #494):
  - `Experiments.CaseTyped.ConsumerTests`: `lemmaB_holds`;
  - `Experiments.CaseTyped.CoPoints`: `copoints_holds`;
  - `Experiments.CaseTyped.InternalCompleteness`: `coPoints_two_classes`, `typeMembers_holds`, `memberIffExhaustive_holds`;
  - `Experiments.CaseTyped.PointBiorthogonals`: `biorthogonalFormula_holds`;
  - `Experiments.CaseTyped.Members`: `arrowMembersRcShaped_holds`;
  - `Experiments.CaseTyped.Empty.HomSetProofs`: `relaxedMemberIffExhaustive_holds` (#584).
- *Assumes* inhabited generated types, Z2, and R00's sequent convention transported (B18); the empty sort's case, the supplied RA (IV.6).
- *Supplied* typed duality, the pole, interface tests, and H3_c, which imposes disjoint guards (II.9). *Derived* exhaustiveness and the single-leaf shape, from the tests `∅` and `ε`.
- *Open* membership beyond the interface.

**III.2 · Exactness: when instance sets describe the closure.**
- **The statement.** "(iii) no `t ∈ T_τ` repeats a variable of an infinite sort" is equivalent to Theorem 2's formula at `τ` (`Experiments/CaseTyped/Targets.lean` ll. 499–508).
  - So N, N + N, 1 + N, 2 × N, lists over 2 and every finite sort are exact.
  - N × N is not, because of `pair(x, x)`.
  - With an uninhabited base, the unrestricted formula fails.
- *Owner* CaseTyped. *Contribution* Characterisation; Obstruction (the regime, at N × N). *Significance* supporting.
- *Evidence* Lean theorem at snapshot (#489, #509, #531):
  - `Experiments.CaseTyped.Exactness`: `exactness_holds`;
  - `Experiments.CaseTyped.Naturals.ExactSorts`: `exactNaturalSorts_holds`;
  - `Experiments.CaseTyped.Naturals.Exactness`: `notExactNatPair_holds`;
  - `Experiments.CaseTyped.EmptySortCalibration`: `not_theorem2Formula_emptyBase`.
- *Assumes* a finite sort signature, inhabited bases, Z2, and Ramsey's theorem (`Experiments.CaseTyped.Ramsey`).

**III.3 · Copy and discard decide functionhood (D4).**
- **The statement.** For a non-empty R_c-shaped `f`, copy holds exactly when every fibre of `R_f` has at most one element, and discard exactly when `f` is exhaustive. These give "DT's D4, the four-way equivalence, with its second arm as VDT repairs it" (`Experiments/CaseTyped/DeterminacyCriterion.lean` ll. 541–558).
- *Owner* CaseTyped. *Contribution* Characterisation. *Significance* supporting: in R_c⁺, "determinacy stays supplied" ([record 7236462179](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7236462179)).
- *Evidence* Lean theorem at snapshot (#486, #490, #492, #499, #507): `Experiments.CaseTyped.CopyLaw` (`copyLaw_holds`); `Experiments.CaseTyped.DeterminacyCriterion` (`copyLaw_tfae`).
- *Assumes* `HMGU`, and every execution. *Supplied* δ, ε, `Diag` and pairing, as syntax (S1.syntax).

**III.4 · MLL's stellar correctness criterion (ES2022 Thm 4.31), with Thm 4.19.**
- **The statement.** "Thm 4.31 holds in both readings" (blueprint l. 324) for well-formed, well-typed, cut-free proof-structures. With its printed left-hand side, MLL-certifiability, it holds under `hMGU`. Cut elimination is simulated by execution, as sets of entries. Every MLL+MIX proof-net reaches a correct cut-free normal form.
- *Owner* stellar resolution; Calibration. *Contribution* Repair, Calibration.
- *Significance* supporting: it reproduces a known criterion through ES2022's encoding. Recovering MLL "does **not** show logical judgment formation without preexisting syntax" (#58's checkpoint of 2026-12-04).
- *Evidence* Lean theorem at snapshot (#214, #240, #242–#244, #336, #343, #346):
  - `TranscendentalSyntax.StellarCorrectness`: `ProofStructure.forest_connected_iff_orthogonalOneClasses`;
  - `TranscendentalSyntax.Certifiability`: `ProofStructure.thm4_31_certifiable`, `ProofStructure.thm4_25`;
  - `TranscendentalSyntax.ProofStructureCutElimination`: `executionEntries_cutElimination`;
  - `TranscendentalSyntax.ProofStructureCorrectReduction`: `ProofStructure.correctMIX_iff_multiForest`.
- *Assumes* atomic axioms (#250); stated exceptions on sets of entries.
- *Open* Figure 24's cut and compound-axiom cases.

**III.5 · A located reconstruction of ES2022 §6.**
- **The statement.** In the linear base, counting classes:
  - a well-formed, well-typed, cut-free structure is `CorrectMIX` "exactly when orthogonal to every located switching test, unconditionally" (blueprint l. 259);
  - it is `CorrectMLL` exactly when its vehicle is in `StrictOne`;
  - the stable vehicle of every `CorrectMIX` structure lies in the sequent's interpretation.
- *Owner* stellar resolution, as a reconstruction inside the main library. *Contribution* Characterisation, Repair.
- *Significance* supporting: "None of these is the printed Thm 6.7, 6.11, 6.12 or 6.14." (`README.md` at `2824cf53`)
- *Evidence* Lean theorem at snapshot (#319, #327, #328, #335, #337): `TranscendentalSyntax.LocatedSwitchingConverse` (`correctMIX_iff_orthogonalLinearAt`); `TranscendentalSyntax.LocatedOneClassCertification` (`strictOne_of_mem_of_oriented`); `TranscendentalSyntax.SwitchingTestExecution` (`ProofStructure.stableTest_execution`).
- *Assumes* #58's evidence label 6, a reconstruction; located bases. *Open* §6 as printed.

**III.6 · R00's soundness and completeness.**
- **The statement.** Every MIX-free derivation's polarised vehicle is a member of its sequent. For a polarised linking, membership holds exactly when the linking joins dual atoms and is `CorrectMLL`: "Typing is not stipulated: the tests detect it" (blueprint l. 370). On balanced sequents, the tests recover polarity. The unrestricted cut rule fails.
- *Owner* LocalisedStellar. *Contribution* Characterisation. *Significance* supporting.
- *Evidence* Lean theorem at snapshot: `Experiments.LocalisedStellar.Completeness` (`oneLinkingVehicle_mem_sequent_iff`); `Experiments.LocalisedStellar.BalancedCompleteness` (`completeness_balanced`); `Experiments.LocalisedStellar.Cut` (`naive_cut_fails`).

### Obstruction

**III.7 · In R00, admissibility is not a behaviour.**
- **The statement.** "No family of tests that all the admissible arrows pass has them as its members" (`Experiments/LocalisedStellar/AdmissibilityTests.lean` ll. 427–429), and the admissible arrows are not closed under their biorthogonal. The padded axiom vehicle is admissible and not definable, and it and the axiom vehicle "are orthogonal to the same tests at every location" (blueprint l. 457).
- *Owner* LocalisedStellar. *Contribution* Obstruction (the regime).
- *Significance* central: R00's category needs a syntactic judgment, admissibility, that no family of tests justifies. Were it false, some family of tests would have exactly the admissible arrows as its members.
- *Evidence* Lean theorem at snapshot: `Experiments.LocalisedStellar.AdmissibilityTests` (`not_exists_tests`, `admissible_biorthogonal_ne`); `Experiments.LocalisedStellar.PaddedVehicle` (`paddedVehicle_not_definable`).
- *Open* whether disputes, a richer observation, capture it.

### Representation

**III.8 · In R00, definability is decidable, and the G-nets are the sign-tested arrows.**
- **The statement.** A computable recogniser decides definability up to `~E` below a support bound; it does not decide membership. G proves what MLL + MIX + atomic weakening prove. Up to `~E`, the G-nets are isomorphic, as a `∗`-polycategory with units, to the sign-tested arrows.
- *Owner* LocalisedStellar. *Contribution* Representation, Characterisation. *Significance* supporting.
- *Evidence* Lean theorem at snapshot:
  - `Experiments.LocalisedStellar.DefinableConditions`: `definable_iff_oneVehicle`;
  - `Experiments.LocalisedStellar.Recognition`: `recognise_iff_definableUpToErased`;
  - `Experiments.LocalisedStellar.GeneralisedAxiomProvability`: `gProv_iff`;
  - `Experiments.LocalisedStellar.GNetStarPolycategory`: `gnetIso`.

### Hypothesis and open

**III.9 · Open at III.**
- Certificates, their completeness and their limits (agent FC): now III.10.
- C3's printed Thms 6.7, 6.11 and 6.12.
- C4's limit claim.
- *Contribution* Hypothesis.

**III.10 · Finite certification: finite tests at finite types, a shape check at N, no finite family of placed sequent tests at N → 1 under `P_sh` (#580), and, by hand, no complete certificate with recursion (agent FC).**
- **The statement.**
  - At the finite generated types, a finite set of `2|V_A|` sequent tests certifies membership.
  - At N, membership is III.1's decidable shape check.
  - **At N → 1 (#580),** the direction of FC's conjecture FG at N is proved in this scope: "under P_sh, no finite family of placed sequent tests certifies membership at N→1; a finite family suffices between the original generated types" (the review of #580). The hole arrow `f_m`, which maps every numeral to `⋆` except `m`, is R_c-shaped and not a member, and passes exactly the tests that avoid `m`: "No single admissible sequent test detects every hole; the closed-point test at m detects the hole at m" (same review). "FG's general iff over A,B in M_c^N is not established. Nor does the theorem exclude a finite family of raw tests outside placedTestsC, an object-dependent testing procedure, a different observation, or a new compound test language" (same review). Instead of a fixed battery of tests, "the existing RcShaped ∧ ExhaustiveAt characterization gives a candidate symbolic certificate" (same review). Nothing is claimed about RJ's counting convention, under which one generic test would see every hole, or about P4's extension (#580's body).
  - With P4's recursion, membership is Π₂-complete (by hand), so every decidable sound certificate is incomplete. Size-change termination is one, supplied ([record 7411803118](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411803118)).
  - Conjecture FG: some finite family of sequent tests certifies membership exactly when the input type is finite.
- *Owner* CaseTyped, for the finite tests and for N → 1 (#580); records. *Contribution* Characterisation (finite types); Obstruction (N → 1, for placed sequent tests under `P_sh`; recursion, by hand); Hypothesis (FG in general).
- *Significance* central: it locates where finite evidence can justify usage here. Were FG false, given its proved half at the finite generated types, some infinite input type would have a finite family of sequent tests that certifies membership; #580 excludes that at N → 1, for placed sequent tests under `P_sh`.
- *Evidence* Lean theorem at snapshot: `Experiments/CaseTyped/Members.lean` (`arrowSequent_iff_pointTests`) and `Experiments/CaseTyped/Naturals/Members.lean` (`arrowSequent_iff_rcShaped_exhaustiveAt_nat`). Reported hand proof: Π₂-completeness, still to check against B_rec's final clauses [[record 7411803118](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411803118); [`evidence/certification-FC/certification.md`](https://github.com/synthetic-research/transcendental-syntax/blob/37800462/evidence/certification-FC/certification.md) at 37800462]. Lean theorem at snapshot, for N → 1 (#580): `Experiments.CaseTyped.Naturals.FiniteTestsProofs` (`holeArrowNonMember_holds`, `holeArrowVerdict_holds`, `noFiniteGabaritNat_holds`, `finiteGabaritGen_holds`), which prove the targets of `Experiments.CaseTyped.Naturals.FiniteTests` (`holeArrowNonMember`, `holeArrowVerdict`, `noFiniteGabaritNat`, `finiteGabaritGen`).
- *Open* FG in general: the other infinite input types, and the finite types of the extended signature; the coverage certificate for the finite guard language; whether a universal-instance or compound test detects the holes, and at what cost (the review of #580).

## IV. Dependence and higher identity (What mathematical structures can emerge?)

**Research continuations, not indexed one by one.** Of the hand studies posted on #58 as research continuations, records 7416903774–7421268559, those whose titles name IV all come after record 7418380643, so they are reported hand results, not checked: the coordinator checked records 7416903774–7418380643 only ([records 7418155062](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7418155062) and [7520622014](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7520622014)).

Cross-listed from I: I.1 (recursion through a private site), I.7 (case analysis cannot iterate), I.8 (exponentials), I.10 (PM).

### Derivation

**IV.1 · Nontrivial symmetry of execution witnesses, with nontrivial transport on later witness classes.**
- **The statement.** The star `Φloop = [+b(X), −b(X)]` has a correct saturated class through two copies of itself, and an automorphism exchanges the copies ([record 7411236719](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411236719)). #581 proves in Lean, for every `k`:
  - the diagram isomorphisms are data, not a truncation: they form a groupoid whose components are exactly the execution's classes (`isoEqIff`, `witnessComponents`), so "the classes are the quotient that forgets the automorphisms" (#581's body);
  - `Φloop` is rigid (`loopStarRigid`): every self-equivalence of its presentation fixes its occurrence, both rays and `X`;
  - its cover with `k + 1` levels has automorphism group exactly `ℤ/(k + 1)` (`loopCoverAutCyclic`); with two levels, the identity and one involution (`loopCoverAutTwo`);
  - the shift moves a class downstream: for `Φ⁺ = [+b(X), −b(X), +e(X)]`, it induces the swap of the entry `[+e(X), +e(X)]`'s two rays (`plusShiftOnEntry`), and against the test `[−e(a)] + [−e(a), f]` that swap exchanges the two mixed classes among four exhibited correct saturated classes, with no census stated (`entrySwapExchanges`, `shiftActsNontrivially`).

  The review of #581 calls this "nontrivial symmetry of execution witnesses, with nontrivial transport on later witness classes".
- **Its limit.** The two classes moved have the same execution entry, by the library's `rayInjectiveExecution_transport`, under `hMGU`: "Corresponding classes have equal entries in the execution" (`TranscendentalSyntax/PresentationExecution.lean` l. 98). So no observation invariant under the output family sees the action: the permutation is nontrivial on class identities, not on the entry, entry support or class cardinality. A nontrivial automorphism of a representative is an automorphism in its presentation groupoid, not by itself a path in the execution's output carrier, which quotients those automorphisms away. This is not a derivation of an identity type or of a higher-dimensional semantics.
- *Owner* Calibration for the class; Experiments for the groups and the transport (#581, `Experiments.WitnessSymmetry`, role X). *Contribution* Derivation of the groups, relative to the library's diagram isomorphisms, supplied as morphisms (`Φloop` has no symmetry; `ℤ/(k + 1)` comes from its covers); Hypothesis that such symmetries can serve as identifications.
- *Significance* central: the first candidate for identifications that execution's own witnesses carry. Had the automorphisms been trivial, only this candidate would have been excluded; that would not have shown that all higher structure must be supplied.
- *Evidence* Lean theorem at snapshot for the class: `Calibration.CyclicCoversExamples` (`loopCover_one`: "With two levels, the cover is #207's cycle through two copies", l. 153). Lean theorem at snapshot for the rest (#581): `Experiments.WitnessSymmetryProofs` (`isoEqIff_holds`, `witnessComponents_holds`, `loopStarRigid_holds`, `loopCoverAutCyclic_holds`, `loopCoverAutTwo_holds`, `plusShiftOnEntry_holds`, `entrySwapExchanges_holds`, `shiftActsNontrivially_holds`), which prove the targets of `Experiments.WitnessSymmetry` named above. HS's claim that these are "The only self-identifications execution produces" is labelled [hand] in the record. K1S's classification supports it for witnesses between constellations, in K1's natural reading only: they create no identification beyond presentation equivalence, and "W5 (#581) is the remaining candidate" (IV.15). Beyond that reading it stays conjectural.
- *Supplied* the morphisms, the objects (representatives), and the reading of the induced action on free ports in level order (#581). *Derived* the groups and the class exchange, relative to those.
- *Open* an independently justified observation that sees the action; 2-cells; the control W1, `Aut(2)` in the class category, which #581 skipped; K1's other readings (IV.15).

**IV.2 · In R00, a reusable (cartesian) layer emerges.**
- **The statement.** A formula carries one counit law and cocommutativity up to `~E`, or a commutative `⅋`-comonoid, "exactly when `A` is a `⅋` of negative literals" (`Experiments/LocalisedStellar/ReusableUniqueness.lean` ll. 518–522). The structure is then unique. In the category of these comonoids, `A ⅋ B` is a product (Fox), each half of the universal property needing one law.
- *Owner* LocalisedStellar. *Contribution* Derivation, relative to R00's primitives; Characterisation.
- *Significance* central: the only cartesian structure that emerges without supplied copy syntax. Were it false, R00's own laws would not single out this comonoid structure, and this source of copying would be lost; that alone would not show that copying must be supplied, as it is in R_c⁺ (III.3).
- *Evidence* Lean theorem at snapshot: `Experiments.LocalisedStellar.ReusableUniqueness` (`comonoid_classification`); `Experiments.LocalisedStellar.FoxTheorem` (`Cotensor.fox`).
- *Supplied* admissibility, the restriction to comonoid morphisms, and the universal properties as quantification over cones. *Derived* the comonoid laws, their uniqueness, and Fox's product.

### Obstruction

**IV.3 · In R00, only constant families have comprehension.**
- **The statement.** "`p` has a pullback along every `σ` exactly when `p` is isomorphic over `Γ` to a product projection" (`Experiments/LocalisedStellar/TermCategoryCarrable.lean` ll. 466–468), or is an isomorphism. A formal empty object adds nonconstant carrable families, but each is a proposition times a constant. "only constant families have comprehension, and a formal empty object adds only propositional ones" ([record 7225925637](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7225925637)).
- *Owner* LocalisedStellar; stellar resolution (Lemma U). *Contribution* Obstruction (the regime).
- *Significance* central: in R00, varying proof-relevant dependency does not emerge through comprehension. Were it false, some family that is neither an isomorphism nor isomorphic to a product projection would have a pullback along every `σ` in R00; that alone would not give dependent types.
- *Evidence* Lean theorem at snapshot: `Experiments.LocalisedStellar.TermCategoryCarrable` (`TermCategory.carrable_iff_projection`); `Experiments.LocalisedStellar.TermCategoryZero` (`TermCategory.sections_of_carrableZero`); `TranscendentalSyntax.FreeTermLifts` (`lifts_bijection`). Reported hand proof and script check [records [7225524588](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7225524588), [7225925637](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7225925637)].
- *Assumes* `hMGU`. The C⁰ results are abstract and do not transport to R00's C.
- *Open* Lemma U with input patterns; Π, which was not investigated.

**IV.4 · In R00: no terminal object, no self-products in the sign-tested sector, no uniform duplicator.**
- **The statement.**
  - Theorem T: "the two projections of `T ⅋ T` differ for every object `T` of R00's `C`" (blueprint l. 530).
  - Q's Theorem 1: "there are fewer arrows `Γ_N → P` than pairs of arrows `Γ_N → A`" (`Experiments/LocalisedStellar/NoBinaryProducts.lean` ll. 919–922).
  - N2: a duplicator with at most one site ray per site duplicates at most one admissible member, up to `~E`.
- *Owner* LocalisedStellar. *Contribution* Obstruction (the regime). *Significance* supporting.
- *Evidence* Lean theorem at snapshot:
  - `Experiments.LocalisedStellar.NoTerminal`: `admCotensor_noTerminal`;
  - `Experiments.LocalisedStellar.FoxTheorem`: `Cotensor.no_terminal`;
  - `Experiments.LocalisedStellar.NoBinaryProducts`: `not_injective_pairing_testObject`, `no_binary_product`;
  - `Experiments.LocalisedStellar.UniformDuplicator`: `no_uniform_duplicator`.
- *Open* weak products, and `A × B` with `A ≠ B`.

**IV.5 · In the inhabited case-defined quotient, the distinct-point diagonal is not an admitted display map.**
- **The statement.** At the quotient owner, over any sort signature with a closed value of each sort:
  - "classes with disjoint images have no cone, so no pullback" (`Experiments/CaseTyped/FibreComprehension.lean` ll. 427–440), so every admitted family has inhabited fibres;
  - `ι₁ : 1 → 2` "is not admitted" (PR #562 body);
  - "the injections `ι₁, ι₂ : 1 → 2` have no equaliser, no cone and no pullback, in this inhabited owner" (`Experiments/CaseTyped/ArrowQuotientDistributive.lean` ll. 376–395);
  - "the diagonal of a type with two distinct closed values is not admitted" (`Experiments/CaseTyped/IdentityFamilyObstruction.lean` l. 171), nor carrable: its fibre over `pair(a, b)` is empty, and its reindexing along the point `(a, b)` has no cone and no pullback (#576).
  - Removing this obstruction, as P2's empty type would, does not establish identity families; it removes one necessary obstruction.
- *Owner* CaseTyped. *Contribution* Obstruction (the regime).
- *Significance* central: it is the base's obstruction to the ordinary discrete identity display map. Admitting empty fibres is necessary for that model's identity family, not sufficient for identity elimination or higher identity, and #576 does not rule out identity types in general. Were it false, the distinct-point diagonal would be an admitted display map in this owner.
- *Evidence* Lean theorem at snapshot (#559, #562, #576): `Experiments.CaseTyped.FibreComprehensionProofs` (`noConeDisjoint_holds`, `admittedFibres_holds`); `Experiments.CaseTyped.ArrowQuotientDistributiveProofs` (`noEqualiser_holds`); `Experiments.CaseTyped.IdentityFamilyObstructionProofs` (`diagonalMap_holds`, `diagonalNotAdmitted_holds`, `identityFamilyTwo_holds`).
- *Supplied* admission: a display map with chosen pullbacks.
- *Open* P2's empty type, which "removes the empty-fibre obstruction, not the question of identity types" (#58's checkpoint of 2026-12-04). Its re-test, #577's `emptyFibrePullbacks`, states pullback existence only, and is unproved (IV.6).

**IV.6 · Adding the empty type meets a trilemma.**
- **The statement.** At the empty arrow out of 0, "these three cannot all hold": the identity law at `∅`, even only up to `≃_c`; a located arrow out of 0; and the closure principle (B2) with the pole unchanged ([record 7237443079](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7237443079)). "The trilemma at the empty arrow extends to every located arrow out of 0 that passes some test; the one escape, two blank stars, fails every observation" ([record 7238094827](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7238094827)).
- **In Lean, in the base regime.** `T_Z` is empty. `∅` and the blank star are both members at an uninhabited input, and they are not `≃_c`. No case-defined arrow has an empty source.
- **P2's specification, on main (#577).** R_c⁰'s supplied items from ET's record (the sort `0`, relaxed admissibility, concealing at case-typed cut sites, the empty wiring, and `≃_in` as `EquivIn`, with `EquivInBy` parameterised by the pole and each member's locations), M⁰ as category data, and the targets, each a `def … : Prop`, among them `trilemmaAtEmpty`, VET's `trilemmaPassingArrows`, `blankPairMeetsAll` and `emptyFibrePullbacks`. Its review merges it "as a statement-first experimental specification, not as a completed P2 theorem or an exit from Question IV" ([record 7413253737](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7413253737)). #577 proved two comparisons, and nothing else:
  - `equivCImpliesEquivIn_holds`: probe inclusion, `EquivC → EquivIn` at distinct well-typed sites; neither the converse nor preservation under cuts;
  - `conservativity_holds`: for 0-free lifted types and the stated inhabited identities and case-arrow composites; not a fully faithful equivalence of the whole inhabited subcategory.

  The relaxed admissibility and Z2 do essential work: a strict initial object would be a derived property of the extended regime, not a discovery that interaction alone generates a zero type (same record).
- **P2's proofs, steps 1 and 2 and the trilemma at `∅` (#584).** "The trilemma at `∅` is a theorem: at the specified ordinary wired cut, with `P_sh` unchanged, the located arrow `∅` out of `0`, the identity law at it up to `≃_c`, and the closure principle (B2) cannot all hold" (#584's body). Its landing record gives its scope: "it is not a no-go theorem for empty fibres, for all stellar regimes or for all located arrows", and "what fails is the B2-based justification of composition, not the category laws: Ex⁰ may still give a category under `≃_c` without B2 at `0`" ([record 7418257751](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7418257751)). Steps 1 and 2 are proved too: the normalised-context comparison under inhabited contexts, with a regression showing that its premise cannot be dropped, and the arrows at `0`. At an uninhabited input, "membership is vacuous, and the supplied RA (with Z2) carries M⁰'s hom-sets; `strictness` holds for all members, not only RA arrows" (same record). VET's version for every passing arrow, `trilemmaPassingArrows`, and the two-blank counterexample, `blankPairMeetsAll`, are not proved at the snapshot; #586, open, takes both on, and "No resolution among A, B and C is chosen" (same record).
- *Owner* CaseTyped for the calibration and P2's specification; records. *Contribution* Obstruction (the regime).
- *Significance* central: 0 cannot be added without choosing a supplied repair, since Resolutions A–C each keep two of the three requirements. Were it false, the identity law at `∅`, a located arrow out of 0 and B2 with the pole unchanged could hold together; that alone would not make the extension conservative.
- *Evidence* reported hand proof and script check, ET's verified by VET [records [7237443079](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7237443079), [7238094827](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7238094827); scripts [`evidence/judgment-P1/ET/e5_closure.py`](https://github.com/synthetic-research/transcendental-syntax/blob/934b2761/evidence/judgment-P1/ET/e5_closure.py) and [`evidence/judgment-P1/VET/`](https://github.com/synthetic-research/transcendental-syntax/tree/934b2761/evidence/judgment-P1/VET) at 934b2761]. Lean theorem at snapshot, for the base: `Experiments.CaseTyped.EmptyTypeCalibration` (`noCaseArrowEmptySource_holds`, `emptyBlankArrowMembersDistinct_holds`) (#500). Lean theorem at snapshot, for P2's two comparisons (#577): `Experiments.CaseTyped.InputEquality.ProbeInclusion` (`equivCImpliesEquivIn_holds`); `Experiments.CaseTyped.Empty.Conservativity` (`conservativity_holds`). Lean theorem at snapshot, for P2's steps 1 and 2 and the trilemma at `∅` (#584): `Experiments.CaseTyped.Empty.ConventionProofs` (`contextComparison_holds`, `normalisedInstances_holds`); `Experiments.CaseTyped.Empty.ContextCalibration` (`contextComparisonNeedsInhabited_holds`), the regression; `Experiments.CaseTyped.Empty.HomSetProofs` (`zeroTypeEmpty_holds`, `noTestOutOfEmpty_holds`, `relaxedMemberIffExhaustive_holds`, `homSets_holds`, `strictness_holds`); `Experiments.CaseTyped.Empty.TrilemmaProofs` (`trilemmaAtEmpty_holds`). Stated targets, unproved: `Experiments.CaseTyped.Empty.Targets` (`trilemmaPassingArrows`, `blankPairMeetsAll`, `emptyFibrePullbacks`).
- *Supplied* R_c⁰'s items (S1)–(S5). *Open* P2's resolution, A, B or C, which neither #577 nor #584 chooses; the rest of step 3 of #577's review, VET's version and the two-blank counterexample (#586, open); `emptyFibrePullbacks` and identity types ([records 7413253737](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7413253737), [7418257751](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7418257751)).

**IV.7 · Every output ray is an instance of an input ray; the Kan obstruction drawn from it is conjectural.**
- **The statement.** "Execution never builds new terms: every output ray is an instance of an input ray" ([record 7411236719](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411236719)), "a basic property of resolution" by the coordinator's check there. This invariant is a scoped finding. From it HS infers that the interior of a Kan filler is either the cap made constant, which works only for discrete types, or an instance of a supplied formal composite, and concludes that the calculus is insufficient for higher structure, a conclusion the record labels [hypothesis].
- **Why the Kan conclusion is conjectural** (the review of #579):
  - an instance of an input template can still be a new composite term, since a variable is already a template for arbitrary terms;
  - a uniform filler is an operation on compatible boundary data, not necessarily a new primitive constructor. Cohen–Coquand–Huber–Mörtberg (§4.4) derive filling from composition and connections, so the test is whether an operation satisfying the boundary and substitution or naturality laws exists, not whether an output term is an instance;
  - a no-go theorem would have to fix the cube action, the admissible inputs, the candidate fillers, the observation or equality, and the obstruction. Stellar boundaries and fillers have no precise definition yet, and IV.8's counterexample concerns the specified cube action only.
- *Owner* records only. *Contribution* Characterisation, scoped (the invariant); Hypothesis (the Kan obstruction, and that diagram symmetries are the only self-identifications, IV.1).
- *Significance* central, as a conjecture. Were it to hold for some fixed specification of the above, no filler operation of that specification would come from this execution; were it to fail there, such fillers could come from interaction. The invariant alone constrains only fillers that must be new primitive terms.
- *Evidence* reported hand proof for the invariant [[record 7411236719](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411236719); [`evidence/higher-structure-HS/design-study.md`](https://github.com/synthetic-research/transcendental-syntax/blob/63c0243b/evidence/higher-structure-HS/design-study.md) at 63c0243b, as recorded]; conjectural for the Kan conclusion.
- *Open* the specification above; HS's reduction layer (IV.16).

**IV.8 · R_c⁺ is set-level by construction, and for the specified cube action substituting a dimension does not commute with execution.**
- **The statement.** Disjoint guards exclude repeated stars and the overlapping faces that Kan systems need, and `≃_c` makes any interval sort isomorphic to `2`. In `[+a(y), +c(y)] + [−a(1)] + [−c(x)]`, setting `x := 1` turns a failing diagram into a correct one with output `[]` ([record 7411236719](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411236719)). This is evidence against the specified cube action, substitution of a dimension name, not against every possible action (the review of #579).
- *Owner* records only. *Contribution* Obstruction (the regime). *Significance* supporting.
- *Evidence* reported hand proof; the coordinator checked the counterexample by hand [[record 7411236719](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411236719)].
- *Open* injective cube maps, where substitution does commute (by hand).

**IV.9 · Cut orders give only thin coherence.**
- **The statement.** "Cut orders give a canonical, coherent bijection between classes, but a thin one" ([record 7411236719](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411236719)): presentations in the fragment have no nontrivial automorphisms.
- *Owner* records only. *Contribution* Characterisation. *Significance* exploratory.
- *Evidence* reported hand proof [[record 7411236719](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411236719)]. *Open* K1's other readings (IV.15).

### Representation

**IV.10 · `M_c^gen ≃ FinSet_{≠∅}`.**
- **The statement.** The bundled category `CaseHom` is case-defined representatives up to `≃_c`, composed by execution under explicit `HMGU`. Its `CaseHom.toFun` to functions is injective and surjective on homs, and essentially surjective. "Composites exist. `HMGU` enters here only." (PR #498 body)
- *Owner* CaseTyped. *Contribution* Representation.
- *Significance* supporting: #58 records that much of the work "checked the structure of a category that our own records identify with the nonempty finite sets" (#58's checkpoint of 2026-12-04).
- *Evidence* Lean theorem at snapshot (#498): `Experiments.CaseTyped.ArrowCategory` (`arrowCategoryEquivFinSet_holds`, `CaseHom`, `CaseHom.toFun_injective`).
- *Supplied* types, constructors and determinacy, which already contain the property.

**IV.11 · In R00, `C ≃ Fam_×^{≠∅}(M)` (K3).**
- **The statement.** Between negative `⅋`-products, the comonoid morphisms are exactly the typed unary term maps. `famF` is fully faithful and essentially surjective from the term category on nonempty families.
- *Owner* LocalisedStellar. *Contribution* Representation. *Significance* supporting.
- *Evidence* Lean theorem at snapshot: `Experiments.LocalisedStellar.FamilyFunctor` (`famF_fullyFaithful`); `Experiments.LocalisedStellar.TermCategoryBridge` (`famF_isEquivalence`) [records [7230482761](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7230482761), [7231409837](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7231409837)].
- *Open* one equivalence record; it is stated as a conjunction.

**IV.12 · One nonconstant family with uniform, stable comprehension, and a natural model on `M_c^gen`.**
- **The statement.** TS's family `p = [const_a, const_b] : (1 + 1) + 1 → 1 + 1` has pullbacks along every arrow, uniformly in `σ`: "So `p` is admitted in #562's sense, and carrable" (PR #568 body). Comprehension is stable for any admitted family. `M_c^gen` carries a natural model whose closed types are exactly `a` and `b`, with strict reindexing.
- *Owner* CaseTyped. *Contribution* Representation. *Significance* supporting: "one family has uniform comprehension" (#58's checkpoint of 2026-12-04).
- *Evidence* Lean theorem at snapshot (#562, #568): `Experiments.CaseTyped.FibreComprehensionUniformProofs` (`uniformPullback_holds`, `stableComprehension_holds`, `naturalModel_holds`).
- *Supplied* the family and the recogniser `D`. *Open* a general category with families; N; identity types (IV.5).

**IV.13 · H8: supplied higher structure decodes as pseudofunctors.**
- **The statement.** Checked central tables with `Z/m` coefficients decode to normal-unit, factorisation-normal pseudofunctors into `B²(Z/m)`, with both inverse laws and no choice. Normalisation by an invertible icon and strict base change are proved. The seven central law families are generated as well-scoped systems from supplied tables.
- *Owner* CaseTyped. *Contribution* Representation. *Significance* supporting: "H8's higher structure is supplied." (#58's checkpoint of 2026-12-04)
- *Evidence* Lean theorem at snapshot (#540, #563, #567, #569):
  - `Experiments.CaseTyped.CentralComparisonProofs`: `centralComparison_equivalence_holds`;
  - `Experiments.CaseTyped.CentralComparisonGate`: `centralComparison_normalisation_holds`;
  - `Experiments.CaseTyped.CentralLawProofs`: `centralLaws_system_holds`.
- *Supplied* the tables, equations and strict 2-groupoids. *Derived* nothing from interaction.
- *Open* the operational bridge, which is held.

### Calibration

**IV.14 · Finite products, binary coproducts, a terminal object and distributivity, re-verified.**
- **The statement.** At the quotient owner, over any sort signature: a terminal object, binary coproducts and binary products, with β and η on classes by actual cuts, and distributivity with an explicit inverse. "Finite products and binary coproducts, not bicartesian or cartesian closed" ([plan 7284732686](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7284732686), l. 539).
- *Owner* CaseTyped. *Contribution* Calibration, Infrastructure. *Significance* supporting: it re-verifies FinSet's structure (IV.10).
- *Evidence* Lean theorem at snapshot (#519, #555, #559, #560): `Experiments.CaseTyped.ArrowQuotientUniversalProofs` (`terminalObject_holds`, `products_holds`, `coproducts_holds`); `Experiments.CaseTyped.ArrowQuotientDistributiveProofs` (`distributive_holds`).

### Hypothesis

**IV.15 · K1: does interaction create identifications beyond its diagrams' symmetries? In K1's natural reading, no (agent K1S).**
- **The statement.** "Is every natural witness of program equivalence induced by a presentation equivalence?" ([record 7411236719](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411236719)) If so, in this regime and for this notion of witness, interaction certifies identifications but creates none beyond those symmetries. K1 concerns witnesses between constellations (HS's W2), not the automorphisms of one diagram, which IV.1 studies (#581's body).
- **K1S's answer.** "conjecture K1 holds in its natural reading. Natural witnesses between constellations are exactly presentation equivalences; where they are more, supplied structure makes them so" ([record 7415364878](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7415364878)). The natural reading: the tests are every finite constellation; the observation is entries (E) or class multiplicity (M); and naturality is "one relabelling `(π, ρ)`, the same at every test". With the selection closed under `op` and a signature with a constant `a` and a binary symbol `p`:
  - "**K1 holds under entries, for all constellations.**" (E);
  - "K1 holds when every ray is coloured. It fails with uncoloured rays: `[a] ⇝ [b]`, and `[+c(x), x] ⇝ [+c(x), y]`" (M).

  Where K1 fails, supplied structure makes the extra identification: the η-laws of the supplied sorts `1` and `×` in #564's typed fragment, R00's partner condition H3, and uncoloured rays under multiplicity. "So W2 is retired as a source of identifications made by interaction, and W5 (#581) is the remaining candidate" (same record).
- *Contribution* Characterisation of K1 in its natural reading, by hand; Hypothesis in its other readings. *Significance* central for this regime: either answer constrains this regime and this notion of witness. Neither answer settles higher identity in general: "This does not show that all higher structure must be supplied, and it does not settle higher identity in general" (same record).
- *Evidence* checked by hand by the coordinator: the theorem is "[hand, with script checks; checked by me]", and "I checked the proof and the scripts' summaries myself" ([record 7415364878](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7415364878)). Reported script checks: the searches over star triples, and, with hand arguments, the failures with supplied structure ("[script; hand]"). "The evidence: the note `k1.md` and its 22 scripts and outputs are in the session's notes folder, not yet on a branch" (same record). Not in Lean: "A Lean statement is possible but not started" (same record).
- *Open* K1's other readings: "the per-class reading of (N2), which holds at the whole scale but is open beyond it"; "the weakest reading, vertex labels only, where no counterexample was found [hypothesis]"; and "any R00 claim about W2, which must exclude constellations that no admissible test can touch" (same record). W5's first experiment is #581 (IV.1). #58's checkpoint of 2026-12-04 says: "No Lean until an operational experiment is identified."

**IV.16 · HS's smallest addition for higher structure.**
- **The statement.** A reduction layer above constellations, with:
  - rigid dimension names;
  - dimension-dependent constructors whose stars reduce at the boundaries;
  - one formal composite per type former.

  It must be coherent under every cube map, compatible on overlaps, and have no case analysis at dimension sites. Identity types and univalence would also need an empty sort and V-type data ([record 7411236719](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411236719)).
- *Contribution* Hypothesis, a design. *Evidence* conjectural. *Significance* exploratory.

**IV.17 · Open at IV.**
- The identity family: the base's obstruction is in Lean (IV.5, #576); it is to be tested again with P2's empty type.
- P2's empty type: its specification is on main, with two comparisons, steps 1 and 2 and the trilemma at `∅` proved (#577, #584, IV.6). VET's version of the trilemma, the two-blank counterexample and `emptyFibrePullbacks`, which states pullback existence only, are unproved targets, and no resolution among A, B and C is chosen.
- Witnesses of identification: K1's other readings (IV.15), and whether the diagrams' own symmetries, W5, serve as identifications (IV.1).
- D2's subjective-colour gate.
- *Contribution* Hypothesis.

## V. Comparative foundations, gate D3 (Which computational foundations are adequate?)

**Research continuations, not indexed one by one.** Of the hand studies posted on #58 as research continuations, records 7416903774–7421268559, those whose titles name V all come after record 7418380643, so they are reported hand results, not checked: the coordinator checked records 7416903774–7418380643 only ([records 7418155062](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7418155062) and [7520622014](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7520622014)).

**V.1 · The exponential obstruction's classical part is Lawvere's diagonal, so it needs its hypotheses, not the substrate.**
- **The statement.** "Its classical part, Lawvere's theorem in finite-product form, is substrate-independent." ([plan 7284732686](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7284732686), l. 743 as of 2026-12-04) What is specific to `M^rec` is that an arrow from N enumerates every generated type, and closure under the diagonal composite ([record 7283809000](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7283809000)).
- *Owner* records only. *Contribution* Characterisation. *Significance* supporting: any framework with finite products, an enumeration of every object from N by an arrow, closure under the diagonal composite, and a `2` with an endomap that fixes no global point has no `2^N`. Partial points, among others, escape it (I.8).
- *Evidence* reported hand proof, verified by VDG [records [7283809000](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7283809000), [7284614656](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7284614656)].

**V.2 · In ludics, dependency is indexed externally, and identity is a subsingleton.**
- **The statement.** In Sironi's ludics, "Π and Σ are indexed externally", Σ is not principal in the thesis, and "The identity type is a subsingleton." ([record 7356056186](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7356056186)) Pavaux's purity is unrelated to Theorem D.
- *Owner* records only. *Contribution* Calibration against published results.
- *Significance* supporting: IV.3 concerns comprehension inside the system, which those results do not provide either.
- *Evidence* a source reading [[record 7356056186](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7356056186)].

**V.3 · R00 as known categorical structure.**
- **The statement.** R00's admissible arrows form Shulman's `∗`-polycategory for right-sided sequents with a cotensor, and a coloured cyclic operad. Up to `~E`, the G-nets are the sign-tested arrows (III.8).
- *Owner* LocalisedStellar. *Contribution* Representation. *Significance* supporting.
- *Evidence* Lean theorem at snapshot: `Experiments.LocalisedStellar.GNetStarPolycategory` (`gnetIso`); modules `Experiments.LocalisedStellar.ArrowStarPolycategory` and `Experiments.LocalisedStellar.ArrowOperad`.

**V.4 · Partition orthogonality and Acclavio–Maieli's organisations.**
- **The statement.** `W(C)` and the organisations of `C` (CSL 2020, Def 37) have the same orthogonal. This "was checked by computation for every formula with at most six leaves and argued by hand, outside the library, and is not proved here" (blueprint l. 276).
- *Owner* stellar resolution, for the partition theorems. *Contribution* Hypothesis, Calibration. *Significance* exploratory.
- *Evidence* a script check up to six leaves and a hand argument, both reported by the blueprint (l. 276); not in Lean.

**V.5 · The comparative matrix (agent D3S): see V.6.**
- **The statement.** For each constraint above: what geometry of interaction, linear realisability, ludics, realizability, Isbell closure and computational higher type theory need to obtain the structure, supplied against derived. "For each cell the question is what the framework needs to obtain the structure, not whether it can represent it." ([record 7411757875](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411757875)) The 2026 papers "are **comparison/bridge candidates**, not evidence that stellar execution satisfies their premises" (#58's checkpoint of 2026-12-04). FS's hidden loop is analogous to the trace of the geometry of interaction [analogy] ([record 7411227784](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411227784)).
- *Contribution* Hypothesis. *Evidence* conjectural; source audit [`docs/2026-linear-realisability-isbell-nuclei-primary-audit.md`](2026-linear-realisability-isbell-nuclei-primary-audit.md). *Significance* exploratory.

**V.6 · Every framework compared supplies compositionality by a two-party rule (agent D3S).**
- **The statement.** Each framework compared supplies a two-party rule; none derives it:
  - interaction graphs assume "three graphs with V0 ∩ V1 ∩ V2 = ∅" (Seiller, "Interaction graphs: multiplicatives", Prop. 12);
  - in ludics, a locus occurs in at most two bases;
  - realizability's application is binary;
  - thin spans are two-sided.

  The 2026 Isbell-nuclei paper assumes "an associative execution product" (Def. 11) and derives the trefoil from it (Prop. 12). #583 transfers Prop. 12 to the library's execution wherever a triple's two bracketings are presentation-equivalent, triple by triple (I.20). The empty-type trilemma looks specific to stellar resolution, since ludics' daimon and realizability's nonempty pole avoid it: a comparative conclusion of ours, not a published result.
- **D3S's bridge fails as stated (agent B14S).** The bridge said: "on located constellations where no ray location is shared by three constellations, `(Φ, Ψ) ↦ Ex(Φ ⊎ Ψ)` is associative wherever both sides have finitely many classes" ([record 7411757875](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411757875)). Three located, variable-free, colour-separated triples meet its premise, and their two bracketings differ ([record 7413578980](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7413578980)). With an inert third constellation, associativity is Lemma 3.17's comparison, which #194 refutes (I.2), and any premise on what all three share then holds vacuously. So "No condition on locations can stand in for the two-party conditions, so composition must be stated per bracketing." The repair per bracketing, (Sep) and (H2′), is a hand sketch with a bounded check, and its linear case is proved (`LinearTrefoil`, I.13).
- *Owner* records only, for the comparison; Calibration, for the bridge's failure (#582). *Contribution* Characterisation (comparative); Obstruction (the bridge, in Lean).
- *Significance* central: in every framework compared, compositionality comes from a supplied two-party rule, and for stellar resolution no condition on locations alone supplies it. Were the comparison false, some framework compared would derive its two-party rule from interaction.
- *Evidence* the frameworks' rules: published, with the two key quotations checked against the papers' text [[record 7411757875](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7411757875); [`evidence/comparative-D3S/comparison.md`](https://github.com/synthetic-research/transcendental-syntax/blob/b26baeb6/evidence/comparative-D3S/comparison.md) at b26baeb6]. The comparison drawn from them, that none derives its rule, and the empty-type trilemma's apparent specificity: reported comparative conclusions, not published results. The bridge's failure: Lean theorem at snapshot (#582): `Calibration.AssociativityWithoutSharingCounterexample` (`notD3Bridge_holds`), for the library's reconstructed ray-injective execution and every `hMGU`. It was first a reported hand proof, "each step a Lean fact; bounded; checked by me" in [record 7413578980](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7413578980), whose diagnosis, per bracketing rather than per location, stays by hand.
- *Open* associativity under conditions per bracketing, beyond the linear case; B1.4 beyond #341 (I.18).

## Formerly presented as primary, but Representation, Calibration or Infrastructure

- **`M_c^gen ≃ FinSet_{≠∅}` and the bundled `CaseHom`** (#498): Representation (IV.10).
- **`C ≃ Fam_×^{≠∅}(M)` with Fox's product** (K3): Representation (IV.11). Only D4's emergence is derived (IV.2).
- **`M_c^N ≅ PM`:** PM's own category, `NatHom`, the embedding's image and the absence of a retraction (#531, #538, #542, #547, #558, #560). Representation (I.10).
- **The universal properties and distributivity at the quotient owner** (#519, #555, #559): Calibration (IV.14).
- **H8's central tables and their pseudofunctor comparison** (#540, #563, #567, #569): Representation of supplied structure (IV.13).
- **Infrastructure:**
  - the table category and the constraint compiler (#528, #530, #535, #536, #539);
  - the quotient owner, with its switch-over and consolidations (#542, #548, #551).
- **Repair and Calibration of the sources:** the contraction theorem (I.11), and MLL's correctness criterion and cut simulation (III.4). #58 calls formal correctness of stellar resolution "a calibration step" (#58's checkpoint of 2026-12-04).
- **R00's `∗`-polycategory, operad and G-net packages:** Representation (III.8, V.3).

## How this index was checked, and its limits

- **Lean pointers.** Every module and declaration named above as a Lean theorem at the snapshot, including the statement targets named as unproved, was found by `git grep` at `2824cf53`, by its declaration line in the named module's file, and #588's at `30a17c6e`. #588 changed no Lean file but `Calibration.lean`, which gained its import, so the others stand at `30a17c6e`. That checks that each exists there, not its statement. Modules are named by their path at `30a17c6e`.
- **Line citations.** The Lean files cited by line are unchanged between `04bbb5fb` and `30a17c6e`, and their quotations were checked at `04bbb5fb`, at the lines cited. The blueprint changed in #580 to #584, and the three rows added at its ll. 170–171 and 193 moved its citations from l. 170 on; every quotation from it was then checked at `2824cf53`. #588 added two rows after its l. 170 and one after l. 1500, so the citations from l. 171 on moved by two again. At `30a17c6e`, each cited line's text is the same as at `2824cf53`.
- **Landings since the previous snapshot.** The index itself, #579, landed as 715c631c ([record 7416263566](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7416263566)). #580 to #584 landed after it on 2026-12-04, the last as main `2824cf53` (landing records [7416264265](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7416264265), [7416264855](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7416264855), [7416422222](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7416422222), [7416891857](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7416891857) and [7418257751](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7418257751)). #588 landed on 2026-12-08 as `30a17c6e` ([landing record 7526471033](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7526471033)). Their results are Lean theorems at the snapshot, stated in the scope of their reviews as the landing records give it. This index read those records, and the declarations' names and docstrings, not the proofs.
- **Quotes.** All are exact, with their sources: docstrings at `2824cf53`, unchanged at `30a17c6e`, and the blueprint at `30a17c6e`, by file and line; PR bodies by number; #58 records by linked comment id; #58's body by its checkpoint of 2026-12-04. The quotations from #58's body were checked against that checkpoint's text when the index was first written, and this revision did not reread it.
- **Evidence branches.** Paths on the evidence branch are linked at the commits their records cite, `63c0243b`, `37800462`, `934b2761` and `b26baeb6`. This revision did not open them. ET's and VET's paths were checked at `934b2761` when the index was first written. DG's and VDG's scripts are not on `934b2761`; their records keep them in notes folders.
- **Not indexed separately.** P1b's 36 stated targets, D-5's product forms, the constraint compiler's internals and most calibration fixtures. They support the findings above, and the blueprint and the ledger list them. Nor are the 24 research records 7416903774–7421268559, 23 research continuations and one checkpoint experiment: hand studies, summarised in one sentence under each question their titles name. The coordinator checked the first ten, up to record 7418380643, by hand, and found no false claim and one gap, in 7417655628 §7's general certificate ([records 7418155062](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7418155062) and [7520622014](https://github.com/synthetic-research/transcendental-syntax/issues/58#issuecomment-7520622014)). The second check says: "I did not rerun their scripts, and I have not checked the fourteen records posted after them." The checkpoint experiment, record 7420866685, names none of the five questions in its title.

---
