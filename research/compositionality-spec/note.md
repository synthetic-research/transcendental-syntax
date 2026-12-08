# SPEC: a mathematical specification of enriched execution, and the algebra of hiding

**Inputs.**
- CMP's note, the coordinator's check, the user's review of 2026-12-08, and #58 comment 7523996610 (CMP's record), all in the notes folder.
- The coordinator's four messages to me: priorities; the second addition to task 5; the support during hiding, contexts, wording and success criteria; hiding first, with its verdict at the top.
- In the worktree /root/research-worktrees/transcendental-syntax/paper-audit, at main 2824cf53, read only: LinearLocated.lean, LinearTrefoil.lean, PartialExecutionFragment.lean and PartialExecutionUnion.lean (§9).
- No Lean was run, and no agent was launched.

**Labels.**
- [proof]: a hand proof, with the steps that carry it.
- [sketch]: routine steps omitted.
- [conjecture].
- [counterexample]: checked by hand, and computed where §11 says so.
- [computed]: a bounded enumeration, with its seed and bound in §11.
- [Lean]: a library theorem at 2824cf53, named.

**Scripts.** All scripts are in the notes folder /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/next/wave6/SPEC:
- spec_lib.py, spec_checks.py and spec_checks_c2.py, which use stellar.py and check_A_examples.py unchanged;
- their outputs, spec_checks_*.out.

§11 lists them.

## Hiding: verdict

**Status.** Hiding adequacy is three things:
- a theorem on sets, with no hypothesis beyond the colour discipline;
- a theorem on counts, under one explicit hypothesis, rigidity of the hidden classes on their attached ports;
- a precise obstruction without that hypothesis: witness symmetry, exhibited and computed.

So it is resolved in each of the coordinator's three senses:
- a theorem, on sets;
- an explicit list of the remaining hypotheses, for counts, where one hypothesis remains;
- a precise obstruction, without that hypothesis.

All of it is [proof], with the obstruction [counterexample, computed].

**Statement (Theorem HA, §2).** Assume:
- the objective fragment, ray-injective diagrams, ES2022 correctness and op-closed selections;
- an enriched object X = (L, Σ) (labelled stars plus a support);
- op-closed selections A ⊆ B;
- an enriched object W with no colour of A in any value, label or template.

Define hide_A(X) := (L′, Σ ∪ labels(L)):
- L′ has one labelled residual per class of the A-execution of L;
- that execution is saturated relative to labels(L) ∪ Σ;
- labels are kept and values updated.

Then:
1. **Sets.** Expansion is a well-defined surjection from the B-classes of hide_A(X) ⊎ W onto those of X ⊎ W. It preserves entries and labelled entries, and contraction lifts every class. So Ex_B(hide_A(X) ⊎ W) ≃_E Ex_B(X ⊎ W).
2. **Counts.**
   - For each entry, the hidden side has at least as many classes.
   - Expansion is injective for every such W iff every automorphism of every A-class fixes its free ports with a colour in B ∖ A, which is (Rig_pub(A, B)). This holds in particular when every A-class is a tree, hence when there are finitely many A-classes.
   - Exactly: ≃_# holds at W iff expansion is injective over every entry that has finitely many classes in Ex_B(X ⊎ W).
   - (Rig_pub(A, B)) is sufficient for ≃_# against all W, but not necessary: with infinite multiplicities, non-injectivity is invisible (§2.5).
3. **Not needed:** (Sep), (L1), (L2), H1′, H2, finiteness (for sets), and (F1).

**Its immediate instances.** Each is a one-line application.

| Instance | Choice | Where |
|---|---|---|
| T7 | X = ι(Ψ), A = P, W = ι(T); also every enriched admissible W | §2.5 |
| N2 | W = ∅ | §2.5 |
| ≡_E is a congruence for hiding | — | §5(ii) |
| coherence hide_D ∘ hide_A ≈_set hide_{A∪D} | B = A ∪ D, W = ∅ | §5(iii) |
| the staging lemma hide_c(Êx_P(Ψ)) ≈_set Êx_{P∪{c}}(Ψ) | — | §5(iv) |
| associativity of X ;_C Y := hide_C(X ⊎ Y) | — | §5(e) |
| the enriched analogue of `PartialExecutionUnion` (Lemma 3.17) | — | §9.2 |

**The decisive steps.** For the walkthrough, each step is marked *heart* or *bookkeeping*.

| Step | Kind | Content | Where |
|---|---|---|---|
| H1 | **heart** | **Hiding keeps labels and obligations.** labels(L′) ⊆ labels(L) and O(hide_A(X)) = O(X), where O = labels ∪ Σ. This is the defining choice, Σ′ := Σ ∪ labels(L). Everything else transfers because linkability is computed from labels and O, which hiding never changes. | §1.4 |
| H2 | **heart** | **Blocks are fixed by colour.** W has no A-colour, so every A-edge of a diagram of X ⊎ W lies inside X, and the blocks are the A-components. Competition cannot occur. This replaces (Sep). | §2.3, Step 0 |
| H3 | **heart** | **A union class's A-component is an A-class saturated relative to labels(L) ∪ Σ.** Each free port of the component is either free in the whole diagram, which is saturated relative to a superset of O(X), or attached by a non-A edge. The support enters here: the templates of dropped stars are among the obligations avoided. | Lemma 2.2 |
| H4 | **heart** | **Saturation transfers in both directions.** The expansion and the hidden diagram have the same free ports, with the same labels, and the same obligations (by H1). This replaces (L1) and (L2). Instantiation cannot change linkability, because linkability reads labels. Drop-out cannot lose an obligation, because Σ′ keeps it. | Lemmas 2.3, 2.4 |
| H5 | **heart** | **Residual A-ports never link.** They are A-saturated relative to O(X), which contains every label. So the A-components of an expansion are exactly the inserted classes. This makes the fibre computable. | Lemma 2.4, step 4 |
| H6 | **heart (counting)** | **Fibres.** An isomorphism of expansions restricts to automorphisms of the inserted classes, so the fibre is the set of reattachments. A probe context with one marked star per public port proves the converse. | §2.4 |
| K1 | bookkeeping | correctness and residual values through (F2), the factorisation of principal solutions | Lemmas 2.3, 2.4 |
| K2 | bookkeeping | connectedness and ray-injectivity | Lemmas 2.3, 2.4 |
| K3 | bookkeeping | well-definedness on isomorphism classes: fixed representatives and port orders; isomorphisms extend by the identity on blocks | §2.3 |
| K4 | bookkeeping | pruning inert templates: Σ′ is Σ minus its c-templates, up to inert templates | Lemma 1.4 |
| K5 | bookkeeping | countability, for the per-entry counting statement | §2.4 |

**What hiding needs from labels [proof].**
- Edges and saturation are computed from labels and obligations alone, and hiding never changes either. That is H1 and H4.
- That each label may be taken up to α independently, through any number of hidings, is Proposition 4.1. Every definition reads a label only through Dual of two labels renamed apart, through its colour, or by copying it. The induction over repeated operations is then immediate.

**The obstruction for counts [counterexample, computed, §11 D and F].** Take X = ι([+b, −b, +e] + [−e, a] + [−e, d]), with b hidden first.
- The b-class C2 has a swap that exchanges its two free e-ports.
- hide_e(hide_b(X)) has the residual [a, d] twice, and hide_{b,e}(X) once.
- The datum that would repair counts is the automorphism groups' action on the boundary, which is deferred.

**The coordinator's table, right-hand column, as established here.**

| Row | Enriched execution: status |
|---|---|
| Compositionality | follows from the representation: on sets with no hypothesis, on counts under rigidity (HA) |
| Templates | the labels keep them, and independent α-classes suffice (Prop. 4.1) |
| Eligibility support | Σ keeps it, and it must be consulted during hiding (Lemma 2.2; the drop-out witness) |
| Repeated execution | coherent: hiding in stages agrees with hiding at once on sets, and on counts under rigidity (Thm B(iii), (iv)); witness symmetry is the obstruction |

## Verdicts

**The principal statement is one lemma, hiding adequacy (HA, §2) [proof].** Every other positive result here is an instance or a corollary of it. HA says:
- Hiding a selection A in an enriched object X (executing A on labels, with values updated, labels kept and the obligations kept) changes nothing that a context free of A can observe.
- Precisely, expansion is a well-defined, entry-preserving surjection from the classes of hide_A(X) ⊎ W onto those of X ⊎ W.
- So the two executions have the same entries. They have the same counts when the expansion is injective, and that holds exactly under a rigidity condition on the A-classes.
- Its proof is CMP's contraction and expansion in the enriched calculus, with each failure mechanism neutralised:
  - competition, because W has no A-ray, so (Sep) holds by colour;
  - instantiation, because edges and saturation read labels, which hiding never changes;
  - drop-out, because the obligation set O = labels ∪ Σ is invariant under hiding.
- (F1) is not used at all; (F2) is used on values only.
- HA is proved directly for *enriched* contexts W, as the coordinator's third message asks; it is not inferred from adequacy against plain contexts. T7 is the instance X = ι(Ψ), W = ι(T).
- The step where the support matters is stated and proved separately (Lemmas 2.2 and 2.4): an A-component of a class of X ⊎ W is a saturated A-class *relative to labels(L) ∪ Σ*, and conversely, an A-class saturated relative to labels(L) ∪ Σ, inserted into a saturated diagram of hide_A(X) ⊎ W, gives a saturated diagram of X ⊎ W.

**Task 1 (the enriched object) [definitions, §1].**
- Êx_P(Ψ) = (R, Σ) is defined exactly, and so are its execution against admissible contexts, ≡_E and ≡_#.
- Enrichment is an instance of hiding: Êx_P(Ψ) = hide_P(ι(Ψ)), where ι labels every ray by itself [proof]. This holds up to pruning the P-templates from the support, which never changes a class.

**Task 2 (T7) [proof].** T7 is HA at X = ι(Ψ), A = P:
- Ex(Êx_P(Ψ) ⊎ T) ≃_E Ex(Ψ ⊎ T) for every admissible T. Expansion is an entry-preserving surjection on classes, and contraction lifts each union class.
- Counting classes: expansion is injective for every admissible T **if and only if** (Rig_pub): every automorphism of every P-class fixes each of its free public ports [proof of both directions; the "only if" uses a probe context].
- Under (Rig_pub), ≃_#. In particular this holds when every P-class is a tree, so when Ex_P(Ψ) has finitely many classes ((F3) and the rigidity lemma).
- The exact condition for ≃_# at a given T is per entry: expansion must be injective over the entries with finitely many union classes.
- (Rig_pub) is sufficient for ≃_# but not necessary [counterexample, by hand, §2.5]. With infinite multiplicities, non-injectivity is invisible.
- Without rigidity, multiplicities can only grow on the enriched side: |S_e| ≥ |U_e|. [counterexample, computed]: [+b,−b,+e] against [−e,a] + [−e,d].

**Task 3 (N1 and stubs) [proof].**
- (R, Σ) and R ⊎ Stub(Σ) have literally the same classes against every admissible context.
- The correction stands: stubs carry linkable private z-rays, so §2.8's ✓ for N1 at K2 and K3 is wrong for the literal N1.
- N1 splits into two forms:
  - structural N1, (WF2): no private label is Dual to an obligation. It holds for (R, Σ), and it gives Êx_P ∘ Êx_P = Êx_P literally.
  - observational N1: no class against any admissible context uses a private link. It holds for (R, Σ) and both stub encodings (K2, K3), and fails for K4 and K0.

**Task 4 (labels and sharing) [proof].**
- Every definition of the calculus consults labels only through Dual of two labels renamed apart, through their colour and polarity, or by copying them verbatim. This covers edges, saturation, isomorphism, entries, union, hiding, supports and pruning (§4, checked definition by definition).
- So labels taken independently up to α suffice for every operation, repeated hiding and composition included, by induction on the operations.
- Sharing between rays lives in the values, which every operation updates in one scope per star. No refinement of the label is needed.
- The invariant breaks only for conditions that inspect variable sharing inside a star, such as H1 (`Separated`). Such conditions must be read on values.

**Task 5 (kinds of compositionality)**, kept apart as the coordinator asked:
- (a) contextual adequacy: T7 [proof].
- (b) recovery by projection, N2: HA at W = ∅ [proof]; ≃_# under rigidity at the empty context.
- (c) closure under union with disjoint private alphabets: Êx_{P1∪P2}(Ψ1 ⊎ Ψ2) = Êx_{P1}(Ψ1) ⊎ Êx_{P2}(Ψ2) literally [proof]. The public links inside each module and between the two modules stay unexecuted, and by T6 they must.
- (d) hiding, kept in four parts:
  - (i) Associativity, commutativity and unit of ⊎: literal [proof].
  - (ii) Congruence:
    - ≡_E and ≡_# are congruences for ⊎, once ≡ is defined over admissible *enriched* contexts [proof].
    - ≡_E is a congruence for hide_c [proof, from HA].
    - ≡_# is a congruence for hide_c when both sides are c-rigid [proof]. Without rigidity it is open.
    - ≡ over plain contexts coincides with ≡ over enriched contexts satisfying (W1), *provided plain contexts may use colours outside P, fresh ones included* [proof, via K4 and stubs; Proposition 5.3]. This is a statement about the equivalences, not a route to HA. If contexts are confined to the module's public colours and neutral rays, as in CMP's definition, the coincidence is open.
  - The support during hiding:
    - the c-execution inside hide_c is saturated relative to labels(R) ∪ Σ, on c;
    - the c-templates of dropped stars decide which c-classes of R are admitted [counterexample, computed: without them hide_c keeps a residual that Êx_{P∪{c}} does not have];
    - after hiding, Σ′ = Σ ∪ labels(R). Its c-templates (and P-templates) are then inert, so dropping them is harmless [proof, Lemma 1.4]. Under (WF1), Σ′ is Σ minus its c-templates, up to inert templates.
  - (iii) Coherence:
    - hide_d ∘ hide_c, hide_{c,d} and hide_c ∘ hide_d have the same set of labelled residual stars and the same obligations [proof]. So they are ≡_E, and more.
    - Counting, hide_d ∘ hide_c ≅ hide_{c,d} when the c-classes are rigid on their attached d-ports [proof].
    - It fails without that [counterexample, computed]: hide_e ∘ hide_b ≇ hide_{b,e} ≅ hide_b ∘ hide_e for [+b,−b,+e] + [−e,a] + [−e,d].
  - (iv) Commutation with enrichment, the staging lemma: hide_c(Êx_P(Ψ)) ≈_set Êx_{P∪{c}}(Ψ), hence ≡_E [proof], as an instance of (iii). The two have the same labelled stars as a set, and the same obligations.
    - The labels are kept and the values updated.
    - The c-execution must be saturated relative to Σ: dropped stars keep their templates there.
    - Afterwards Σ′ = Σ ∪ labels(R), which is Σ minus its c-templates up to inert templates. So the c-templates may be pruned.
    - Counts agree under rigidity of the P-classes on their attached c-ports. Without it they fail, by the same witness.
    - The extra data that would repair counts is the boundary action of the automorphism groups: deferred, as instructed.
- (e) Associativity of composition X ;_C Y := hide_C(X ⊎ Y): both bracketings ≈_set hide_{C∪D}(X ⊎ Y ⊎ Z) when Z avoids C and X avoids D [proof]. So it holds up to ≡_E always, and up to ≈ (isomorphic lists) under rigidity.
- (f) Idempotence: hide_A ∘ hide_A = hide_A literally, so Êx_P ∘ Êx_P = Êx_P [proof].

**Task 6 (B1)** is the corollary where labels are trivial [proof]. The support is still needed, by drop-out [counterexample, by hand; the random checks agree, §11 B]. The same corollary holds whenever each residual value at a public port is α-equivalent to its template, as under the library's H1′.

**Task 7 (K4).**
- **Adequacy [proof].** K4 has a class bijection with the enriched object in every context avoiding its fresh colours (Theorem 7.1). CMP's gap was the pairing of gadget halves and the bijection on classes; both are proved in §7, with no rigidity hypothesis.
- **Lower bound.**
  - Proved [proof]: let e be an entry of Ex(Ψ) that is *instantiation-witnessed* by a context T0. Then for every plain K that agrees with Ψ on sets at ∅ and at T0, every class of Ex(K) with entry e contains a link.
  - Not proved (optional; left open):
    - a bound on the number of distinct links of K, since one link of K can serve several classes;
    - the case of properly instantiated classes that no context witnesses.

**Task 8 (statements)** are in "For the paper".
- **The coordinator's split of T1/T2 is correct [proof]:**
  - (Sep) alone gives U ⊆_E S, and an injection U_e ↪ S_e by choosing contractions;
  - (L1) and (L2) alone make expansion a map S → U on classes, so S ⊆_E U;
  - (Rig) with (L1) and (L2) makes it injective, without (Sep).
- **T4 and T5 are restated with it.**
  - The directional corollary, a diagnostic and not a characterisation [proof]: E_U ∖ E_S ≠ ∅ ⇒ ¬(Sep), and E_S ∖ E_U ≠ ∅ ⇒ ¬(L1) ∨ ¬(L2).
  - Sharper, per class: a union-only entry is carried by a union class with a competing port, and a staged-only entry by a staged class whose expansion has a linkable free port, through an (L1) failure at an exposed port or an (L2) failure at a Ψ′ port. Counting adds witness symmetry on the staged side only.
  - §1.5's witnesses all go in the predicted direction [proof].
  - On 309 random bracketings (seed 71), the entry sets differed in 100. The 55 with a union-only entry all had ¬(Sep), and the 96 with a staged-only entry all had ¬(L1) ∨ ¬(L2). Every inclusion and count inequality of Theorems 8.1 and 8.2 held [computed, §11 C].
- **T6's cycle case (optional; done because cheap).** An interface with labels and support:
  - never executes a live public link on counts (C1*, new, no finiteness) [proof];
  - never executes it on sets if the link is a bridge somewhere (C1′) or lies on a cycle of an open class (C1″, new) [proof].
  - When every class containing the link is closed and cyclic, both outcomes occur: the identity wire [+c,−c] is executed invisibly on sets, the swap wire is not [proof; computed]. The general criterion is open.

**Task 9 (library) [proof, modulo the reading of library statements].**
- A1/A2 subsume #341's associativity, `Locations.LinearPair.executionAssoc_presentationEquivalent`, and its set version. Each hypothesis is supplied as follows:
  - (Sep) by `LinearPair.noSelectedRay`, which comes from colour separation and at most one partner;
  - (L1), through (Inst), by H1′, which locatedness gives (`LinearPair.renamesSelected`, through `LocatedAt.renamesSelected`);
  - (L2) by (Sep), H2 and H1′ through Prop 1.4, where H2 comes from at most one partner, finite support and renaming links;
  - (Rig) by finitely many classes, hence trees.

  So locatedness supplies (Inst), as presumed. #290's pair has at most one partner but is not located.
- H1′ and H2 imply (L1c) [proof], and the converse fails [counterexample].
- Star bracketing with Ψ′ free of Ψ's internal colours is a two-line corollary of library lemmas under H1′ and H2. That is LinearPair's proof pattern, not a named general theorem.
- The enriched analogue of `PartialExecutionUnion`'s theorem holds without H1′ and H2 [proof, as an instance of HA]. This confirms the coordinator's conjecture in the library's form, with no B-ray in Φ′.
  - It is an analogue in the enriched calculus. It shows that the law can be recovered by changing how execution is represented, not by strengthening its hypotheses.
  - It is not a vindication of ES2022's Lemma 3.17 for plain execution, which still fails as printed. The library's docstring records #180, by instantiation, and #135's hand example, by drop-out.
  - Conversely, H1′ and H2 are sufficient conditions under which plain Ex_B(Φ) and hide_B(ι(Φ)) are interchangeable in contexts with no B-ray [proof]. So the library's theorem is recovered from HA: H1′ guards against instantiation, and H2 against drop-out.
- The analogue cannot be extended to a Φ′ that contests B-links, by competition [counterexample]. I did not compare with the printed premise of Lemma 3.17: there is no source copy in my folder, and the library's docstring is a paraphrase.

## 1. Definitions

### 1.1 Fragment and colour discipline [definitions]

**Rays.** The objective fragment: a ray is either coloured or neutral.
- A coloured ray is ±c(t̄): a polarity, a colour c and a tuple of terms. Its colour and polarity are syntactic, so no substitution changes them.
- A neutral ray has no colour and never links.

**Selections.** A selection is an op-closed set A of colours: selecting a colour selects both polarities.

**Duality.** Dual_A(r, s) holds when r and s have opposite polarities of one colour c ∈ A, and their terms unify once r and s are renamed apart.
- It depends on r and on s each only up to α.
- It is irreflexive (`not_dual_self`).
- It needs a colour of A at both ends. This is what the objective fragment provides to the proofs below.

**Stars, constellations, diagrams.**
- A star is a finite list of rays (its positions), with one variable scope. A constellation is a countable list of stars (its indices).
- A diagram for a selection B is a finite connected multigraph:
  - its vertices are labelled by star indices;
  - each edge joins two distinct ports (v, i) and (w, j) whose rays are Dual_B (v = w is allowed);
  - it is ray-injective: each port is in at most one edge.
- **Correctness** is ES2022's (`correct2022`). The equations t_{v,i} = t_{w,j}, one per edge, with each vertex's variables renamed apart, must be unifiable. θ_δ is the principal solution.
- **Saturation relative to a set O of templates:** no free port's ray is Dual_B to an element of O. Ordinary saturation takes O to be all rays of the constellation, which is template-level linkability (`rayInjectiveSaturated_iff_freePort_not_linkable`).
- **Isomorphisms** of diagrams preserve star indices, positions and incidence.
- **Classes** are the isomorphism classes of correct saturated diagrams.
  - A class's **residual** is the star of its free ports, in a fixed order, under θ_δ.
  - Its **entry** is the residual up to α and permutation.
  - Cl_e denotes the classes with entry e.
- **Readings:** ≃_E means the same set of entries, and ≃_# the same cardinal |Cl_e| for every e. Everything is countable, so a multiplicity is finite or ℵ0.

**Colour discipline.**
- A module Ψ has *private* colours P and *public* colours, which are all the others.
- A context is admissible when no colour of P occurs in it. Contexts may use any other colour, fresh ones included. CMP's contexts, over Ψ's public colours and neutral rays, are a special case, so every adequacy result below covers them.
- The final execution selects all colours, and it is written Ex.

### 1.2 Enriched objects [definitions]

- **Labelled ray:** a pair (v | ℓ) of rays with the same colour and polarity (or both neutral), with the value v an instance of the label ℓ. Call this (W1).
- **Labelled star:** a finite list of labelled rays.
  - The values share the star's variable scope.
  - Each label has its own scope, and is taken up to α on its own.
- **Enriched object:** X = (L, Σ), with L a countable list of labelled stars and the *support* Σ a set of templates (rays up to α).
- **Obligations:** O(X) := labels(L) ∪ Σ.
- **Union:** (L1, Σ1) ⊎ (L2, Σ2) := (L1 ++ L2, Σ1 ∪ Σ2). So O(X ⊎ Y) = O(X) ∪ O(Y).
- **Embedding:** ι(Φ) := (Φ°, ∅), where Φ° labels each ray by itself. Adding Φ's templates to the support would change nothing, since they are already obligations.

### 1.3 Execution of an enriched object [definitions]

Ex_B(X) has the following ingredients:
- **diagrams over L,** whose edges join ports with Dual_B *labels*;
- **correctness on values:** the equations are between values, and the values of one vertex are renamed apart jointly from the other vertices;
- **saturation relative to O(X), read on labels:** no free port has a label Dual_B to an element of O(X);
- **residuals:** the labelled star of the free ports, with each value under θ_δ and each label unchanged.

There are two kinds of entry:
- the **entry** is the residual's values up to α and permutation;
- the **labelled entry** is the residual up to joint renaming of values, independent renaming of each label, and permutation.

**Proposition 1.1 [proof].** Ex_B(ι(Φ)) = Ex_B(Φ) literally, with the same diagrams, classes and residuals, whose labels are the templates.
- Edges compare labels, which are the rays.
- Equations compare values, which are the rays.
- O(ι(Φ)) is the set of rays of Φ.

Since ι(Ψ ⊎ T) = ι(Ψ) ⊎ ι(T), it follows that Ex(ι(Ψ) ⊎ ι(T)) = Ex(Ψ ⊎ T). ∎

### 1.4 Hiding and enrichment [definitions]

**Definition (hiding).** Let X = (L, Σ) and let A be an op-closed selection. hide_A(X) := (L′, Σ′), where:
- **L′** has one labelled star per class of Ex_A(X), namely its residual: values updated by the class's principal solution, labels kept. Ex_A(X) is the A-execution of L, *saturated relative to O(X) = labels(L) ∪ Σ*.
- **Σ′** := O(X) = Σ ∪ labels(L).

For a single colour, hide_c := hide_{{c}}.

**Why the support enters the A-execution.** A free A-port whose label is Dual_A to a template of Σ is linkable, so its class is not saturated. The templates of stars that dropped out at an earlier stage stay in Σ, and they still oblige the A-rays of L. §11's drop-out example shows the effect: without Σ, hide_c admits a class that Êx_{P∪{c}} does not have.

**Definition (enrichment).** Êx_P(Ψ) := (R, Σ_Ψ).
- R lists the labelled residuals of the P-classes of Ψ. Each free ray carries its value under the principal solution and its template as label.
- Σ_Ψ is the set of Ψ's public templates, whether or not their stars drop out.

**Inert templates.** A template t ∈ Σ is *inert* in X, for private colours P′, when t's colour is in P′ and no label of L is Dual to t.

**Lemma 1.2 (pruning) [proof].** Removing inert templates changes no execution Ex(X ⊎ W) for admissible W. Nor does it change any object obtained from X by unions with admissible objects and by hidings, up to the same removal.
1. Obligations act only through Dual with the label of a port: in saturation, and in the A-execution inside a hiding.
2. Labels never change. Hiding keeps them, and the labels of a residual list are a sublist of labels(L). A union adds only labels of admissible objects, which have no P′-colour.
3. A P′-coloured template is Dual only to a P′-coloured label. By 2, such labels lie in labels(L), and by inertness none is Dual to t. ∎

**Proposition 1.3 [proof].** Êx_P(Ψ) = hide_P(ι(Ψ)), up to inert templates.
- hide_P(ι(Ψ)) executes Ψ° for P, saturated relative to O(ι(Ψ)), the rays of Ψ. By Proposition 1.1 these are the P-classes of Ψ, with labels the templates. So L′ = R.
- Σ′ = all templates of Ψ, that is, Σ_Ψ plus Ψ's P-templates.
- A P-template t of Ψ is inert. A P-label of R is the template of a free P-port of a P-class that is saturated relative to the rays of Ψ, so it is not Dual to t. ∎

**Well-formedness, for private colours P.**
- **(WF1):** every label of L with a public colour is in Σ, up to α.
- **(WF2):** no label of L with a colour in P is Dual to an element of O(X).

Êx_P(Ψ) satisfies both [proof]:
- (WF1), because its labels are templates of Ψ;
- (WF2), because of P-saturation relative to Ψ's templates.

**Lemma 1.4 (Σ after hiding) [proof].** Let X satisfy (WF1) and (WF2) for P, and let c be public. Then hide_c(X) satisfies them for P ∪ {c}, and Σ′ = Σ ∪ labels(L) equals Σ minus its c-templates, up to inert templates.
- Note that O(hide_c(X)) = Σ′ ∪ labels(L′) = O(X), since labels(L′) ⊆ labels(L).
- **(WF1).** A label of L′ whose colour is not in P ∪ {c} is a public label of L, so it is in Σ ⊆ Σ′.
- **(WF2), for a P-label of L′.** It is a P-label of L, so by (WF2) for X it is Dual to nothing in O(X) = O(hide_c(X)).
- **(WF2), for a c-label of L′.** It labels a free c-port of a c-class saturated relative to O(X), so it is Dual_c, hence Dual, to nothing there.
- **The new templates are inert.** By (WF1), Σ′ ∖ Σ = labels(L) ∖ Σ consists of P-labels. If a label ℓ′ of L′ were Dual to such a t, then ℓ′ would be a P-label of L Dual to t ∈ O(X), against (WF2).
- **The c-templates of Σ are inert in hide_c(X).** A c-label of L′ Dual to one of them would contradict c-saturation relative to O(X).
- So they may be dropped (Lemma 1.2). Keeping them is equally harmless. They act during the hiding, where they oblige the c-rays of L, and never afterwards. ∎

### 1.5 Contexts and equivalences [definitions]

- **Admissible enriched context** for private colours P: W = (L_W, Σ_W) satisfying (W1), with no colour of P in any value, label or template. A plain admissible context is ι(T) with T admissible.
- **Equivalences.** X ≡_E Y (resp. ≡_#), for private colours P, means Ex(X ⊎ W) ≃_E Ex(Y ⊎ W) (resp. ≃_#) for every admissible enriched W. The plain versions ≡^pl_E and ≡^pl_# quantify over W = ι(T) only.
- **X ≈ Y:** the same list of labelled stars, up to reindexing and to isomorphism of labelled stars, and the same obligations up to inert templates. An isomorphism of labelled stars is a joint renaming of values, an independent renaming of each label, and a permutation of positions.
  - ≈ gives isomorphic executions in every admissible context, hence ≡_#.
- **X ≈_set Y:** the same *set* of labelled stars up to isomorphism, and the same obligations up to inert templates.
  - ≈_set gives ≡_E [proof]. Re-index each vertex of a diagram to an isomorphic star of the other list. Saturation reads only O, and the entry is unchanged.

## 2. Hiding adequacy (HA)

### 2.1 Statement

**Theorem HA.** Assume:
- the fragment of §1.1;
- an enriched object X = (L, Σ);
- op-closed selections A ⊆ B;
- an enriched object W = (L_W, Σ_W) with no colour of A in any value, label or template.

Write S := Cl_B(hide_A(X) ⊎ W) and U := Cl_B(X ⊎ W). Then:
1. **[proof] Sets.**
   - Expansion is a well-defined map exp: S → U that preserves entries, labelled entries included.
   - Contraction lifts every class of U to a class of S with exp(con(δ)) ≅ δ, so exp is onto.
   - Hence Ex_B(hide_A(X) ⊎ W) ≃_E Ex_B(X ⊎ W), and |S_e| ≥ |U_e| for every entry e.
2. **[proof] Counting.**
   - The fibre of exp over the class of exp(δ′) is the set of reattachments δ′^α (§2.4). It is finite.
   - exp is injective at δ′ iff every reattachment δ′^α is isomorphic to δ′. Call this condition (Rig^exact).
   - ≃_# holds iff exp is injective over every entry e with U_e finite.
   - exp is injective for every such W iff **(Rig_pub(A, B))**: every automorphism of every A-class of X fixes each of its free ports with a colour in B ∖ A.
   - (Rig_pub(A, B)) holds when every A-class is a tree. That is the case when X has finitely many A-classes.
   - Without rigidity, ≃_# can fail. It then fails in one direction only: the hidden side has more classes.

### 2.2 Lemma list

| Lemma | Status | Used for |
|---|---|---|
| (F2) staged unification (`factor_substAcross`, `actualisation_factor`) | [Lean] | correctness and residuals, both directions |
| `not_dual_self` | [Lean] | rigidity lemma |
| rigidity lemma: a finite tree-shaped ray-injective labelled diagram has only the identity automorphism | [proof] (CMP §1.3, verbatim: automorphisms preserve positions, hence labels, and the swap case needs Dual(ℓ, ℓ)) | trees ⇒ (Rig_pub) |
| (F3) covers (`not_finiteClasses_of_onCycle`) | [Lean] for plain constellations; [sketch] for labelled ones (the same cyclic covers: their equations are solved by lifting, and their free ports are copies with the same labels) | finitely many classes ⇒ trees |
| objectivity: Dual_A needs a colour of A at both ends, and substitution keeps colours | [definition] | Step 0 below |

**Not used:**
- (F1), since Dual is never read on values;
- finiteness, except in the tree criterion;
- (Sep), (L1), (L2), H1′ and H2.

### 2.3 Proof of part 1

**Set-up.**
- For each class κ of Ex_A(X), fix a representative δ_κ and an order on its free ports. L′'s star ρ_κ lists them, with values θ_κ(·) and labels.
- In a B-diagram over L ⊎ L_W, an **A-component** is a connected component of the subgraph of A-edges, that is, of edges whose labels have a colour in A.

**Step 0 [proof]. Every A-edge joins two vertices of L.** The labels of W have no colour in A, and Dual_A needs one at both ends.

**Lemma 2.2 (a union class's A-component is a saturated A-class relative to Σ) [proof].** Let δ be a correct B-diagram over X ⊎ W, saturated relative to O(X ⊎ W). By Step 0, each A-component of δ is either a single vertex of W or lies in L. Let β be one of the latter, with its A-edges. Then β is a correct A-diagram over L, saturated relative to labels(L) ∪ Σ.
1. β is connected and ray-injective, and correct: its equations are a subset of δ's.
2. Let p be a free port of β. Suppose first that p is free in δ.
   - δ is saturated relative to O(X ⊎ W) ⊇ labels(L) ∪ Σ, and Dual_A ⊆ Dual_B.
   - So p's label is Dual_A to no element of labels(L) ∪ Σ.
   - **This is where Σ matters.** The templates of stars that dropped out of the A-execution are in Σ, and p must avoid them as well.
3. Otherwise p is attached in δ by an edge that is not in β. By maximality of β, that edge is not an A-edge, so p's label has a colour outside A and is Dual_A to nothing. ∎

**Lemma 2.3 (contraction) [proof].** For each A-component β of δ lying in L, choose an isomorphism φ_β: β → δ_κ, where κ is β's class (Lemma 2.2). Replace β by one vertex labelled ρ_κ, and attach each remaining edge at the position that φ_β gives its end. The result con(δ) is a correct B-diagram over hide_A(X) ⊎ W, saturated relative to O(hide_A(X) ⊎ W), with the same labelled residual.
1. **Edges.** Each reattached edge joins ports with the same labels as before, because φ_β preserves star indices and positions. So the edges are Dual_B. The result is connected and ray-injective.
2. **Correctness and residual.** By (F2), split δ's equations into E1, those inside the components, and E2, the rest.
   - mgu(E1) = u1 is the family of the θ_κ, transported by the φ_β.
   - mgu(E1 ∪ E2) = mgu(u1(E2)) ∘ u1, and u1(E2) is con(δ)'s system.
   - So con(δ) is correct, and the residual values agree.
3. **Saturation.**
   - The free ports of con(δ) are those of δ, with the same labels.
   - O(hide_A(X) ⊎ W) = Σ ∪ labels(L) ∪ labels(L′) ∪ O(W) = O(X ⊎ W), since labels(L′) ⊆ labels(L). ∎

**Lemma 2.4 (an A-class saturated relative to Σ, inserted, gives a union class) [proof].** Let δ′ be a correct B-diagram over hide_A(X) ⊎ W, saturated relative to O(hide_A(X) ⊎ W). Replace each vertex labelled ρ_κ by a fresh copy of δ_κ, attaching each edge at the corresponding free port. The result exp(δ′) is a correct B-diagram over X ⊎ W, saturated relative to O(X ⊎ W), with the same labelled residual. Its A-components are exactly the inserted copies.
1. **Edges.** Inserted edges are A-edges, and A ⊆ B. Reattached edges keep their labels.
2. **Correctness and residual:** by (F2), as in Lemma 2.3.
3. **Saturation.**
   - Every internal port of a copy is used.
   - A free port of δ_κ is either attached in δ′ or free in δ′.
   - So exp(δ′) and δ′ have the same free ports with the same labels. They also have the same obligations, O(X ⊎ W) = O(hide_A(X) ⊎ W).
   - **This is where Σ′ = O(X) matters.** It keeps the templates of Σ and of L, including those whose stars dropped out of the A-execution. So saturation of δ′ transfers.
4. **Blocks.** δ′ has no A-edge.
   - Two residual A-ports have labels that are Dual_A to nothing in O(X) ⊇ labels(L′), by A-saturation.
   - W has no A-label.

   So the A-edges of exp(δ′) are those of the copies. ∎

**Proof of part 1.**
- **exp is well defined on classes.** An isomorphism δ′1 → δ′2 preserves star indices, so it maps a vertex ρ_κ to a vertex ρ_κ. It extends by the identity on the inserted copies of δ_κ.
- **exp preserves entries, labelled entries included,** by Lemma 2.4.
- **exp is onto.** For a class [δ] ∈ U, the inverses φ_β⁻¹ give exp(con(δ)) ≅ δ.
- **The entry sets agree,** and a surjection S_e → U_e gives |S_e| ≥ |U_e|. ∎

### 2.4 Proof of part 2 (counting)

**Reattachments.** Let δ′ be a class of S, and α = (α_v) a choice of automorphisms α_v ∈ Aut(δ_κ(v)), one for each residual vertex v. Define δ′^α by moving each edge at position k of v to position α_v(k).
- **δ′^α is a correct saturated diagram with the same residual.**
  - α_v preserves positions, so the label at α_v(k) equals the label at k.
  - The principal solution of δ_κ is invariant under α_v up to a renaming π. So the value at α_v(k) is π applied to the value at k, and δ′^α's equations are δ′'s up to renaming.
- **exp(δ′^α) ≅ exp(δ′),** via α_v on each copy.

**The fibre [proof].** Suppose ψ: exp(δ′1) ≅ exp(δ′2).
- ψ preserves labels, hence edge colours, so it maps A-components to A-components.
- By Lemma 2.4, these are the inserted copies, and copies of the same δ_κ, because star indices are preserved.
- On each copy, ψ is an automorphism α_v, and it induces δ′2 ≅ δ′1^α.

So the fibre over the class of exp(δ′) is {[δ′^α]}. It is finite, because finite diagrams have finitely many automorphisms. Hence:
- exp is injective at δ′ iff (Rig^exact) holds there;
- ≃_# holds iff exp is injective over every e with U_e finite. If U_e is infinite, then S_e and U_e are both countably infinite, by |S_e| ≥ |U_e| and countability. If U_e is finite, so is S_e, since the fibres are finite.

**(Rig_pub(A, B)) suffices [proof].** In δ′, only ports with a colour in B ∖ A can carry an edge:
- A-ports have no partner (Lemma 2.4, step 4);
- other colours are unselected;
- neutral rays never link.

If each α_v fixes these ports, then δ′^α = δ′.

**(Rig_pub(A, B)) is necessary for injectivity in every admissible context [proof, by a probe].** Suppose an automorphism α of an A-class κ moves a free port p, with a colour in B ∖ A, to p′ ≠ p.
1. **The probe context.** W_κ has one star [op(v_q)′, m_q] for each free port q of κ with a colour in B ∖ A.
   - op(v_q)′ is q's value with the opposite polarity and fresh variables.
   - m_q is a fresh neutral constant.
   - W_κ avoids A and satisfies (W1), and op(v_q)′ is Dual to q's label, by (W1).
2. **The probe diagram.** Let δ′ be ρ_κ with every probe attached at its port.
   - It is correct: each probe has fresh variables.
   - It is saturated: every port with a colour in B ∖ A is attached, A-ports have no partner, other colours are unselected, and markers are neutral.
3. **The reattachment δ′^α attaches p's probe at p′.** This is valid: the label at p′ is that at p, and the value at p′ is a renaming of that at p.
4. **δ′^α ≇ δ′.** An isomorphism fixes each probe vertex and the ρ_κ vertex, because star indices are preserved, and it preserves positions. Yet both expand to isomorphic diagrams. ∎
5. **≃_# fails at W_κ** whenever the probe diagram's entry has finitely many classes in Ex_B(X ⊎ W_κ). §11 F computes union 1 against hidden 2.

**Trees [proof].** If every A-class is a tree, then by the rigidity lemma its only automorphism is the identity. If X has finitely many A-classes, they are trees, by (F3).

### 2.5 Instances

- **T7 [proof].** Take X = ι(Ψ), A = P, B = all colours and W = ι(T) (or any admissible enriched W). By Propositions 1.1 and 1.3:
  - Ex(Êx_P(Ψ) ⊎ W) ≃_E Ex(ι(Ψ) ⊎ W). For W = ι(T), this is Ex(Ψ ⊎ T).
  - Expansion is injective for all admissible T iff (Rig_pub): every automorphism of every P-class fixes its public free ports. So (Rig_pub) gives ≃_# for all T.
  - (Rig_pub) holds when Ex_P(Ψ) has finitely many classes.
  - **(Rig_pub) is not necessary for ≃_# [counterexample, by hand].** Take Ψ = [+b, −b, +e] + [+b, −b], with b private and both colours nullary.
    - The b-class formed by two copies of [+b, −b, +e] joined in a 2-cycle has a rotation that swaps its two free e-ports. So (Rig_pub) fails, and expansion is not injective at that class's probe context.
    - Let T be admissible, and e an entry with finitely many union classes. No union class with entry e contains a star of Ψ.
      - In such a class, every b-port of a Ψ-star is linkable, so linked, and only to Ψ-stars, since T has no b. So the Ψ-stars form b-cycles.
      - Subdividing a b-edge by a copy of [+b, −b] keeps correctness (everything is ground), saturation and the entry, and adds a vertex. That gives infinitely many classes with entry e, a contradiction.
    - A hidden class with a residual vertex expands to a union class containing a star of Ψ. So the hidden classes over e have no residual vertex, and expansion is the identity on them, hence injective over e.
    - By the criterion of §2.4, ≃_# holds at every admissible T.
    - So ≃_# sees non-injectivity only on entries with finitely many classes, and the exact criterion is the per-entry one.
- **N2 [proof].** Take W = ∅. Ex(Êx_P(Ψ)) ≃_E Ex(Ψ), and ≃_# under (Rig^exact) at W = ∅.
- **The surjection of the brief, task 2.** The lifts are con (U → S, with chosen φ_β) and exp (S → U). exp is the surjection S → U on classes. Neither is claimed inverse to the other on classes without (Rig^exact) (review §2).

## 3. The stub encoding and N1

**Stubs.** Stub(Σ) := one plain star [t, +z, +z, −z] per template t ∈ Σ, renamed apart, with z one fresh colour, private to the encoding.

**Theorem 3.1 (encoding) [proof].** Let X = (L, Σ) be an enriched object and W an admissible context, neither using z, and let B ∋ z, for instance all colours. Then the correct B-diagrams over L ⊎ Stub(Σ) ⊎ W that are saturated relative to its obligations are *literally* the correct B-diagrams over L ⊎ W saturated relative to O(X ⊎ W). They have the same residuals.
1. **No saturated diagram contains a stub vertex.**
   - Every z-port is linkable: +z and −z are obligations, and z ∈ B.
   - In a saturated diagram, every z-port of a stub vertex is attached, and only to z-ports, which occur only in stubs.
   - n stub vertices have 2n ports +z and n ports −z. A perfect matching needs 2n = n, so n = 0.
2. **For diagrams without stubs, the obligations agree.**
   - The obligations are labels(L) ∪ Σ ∪ {+z, −z} ∪ O(W), since a stub's rays are their own labels.
   - ±z is Dual only to z-labels, and none occurs outside the stubs. ∎

The hypothesis B ∋ z is needed. With z unselected, a stub whose t is unlinkable would be a class with entry [t, +z, +z, −z]. So stubs encode the support for the final execution, and hiding is defined on (R, Σ) itself, as the review proposes (§4).

**Corollary 3.2.** (R, Σ) and K3 = R ⊎ Stub(Σ) have the same classes against every admissible context. So does K2 = R° ⊎ Stub(Σ), R° being the plain values, when R's labels are trivial up to α (§6).

**N1.** CMP's N1 asks that no link remain between two private rays of Êx(Ψ), and that Êx∘Êx = Êx up to redundant stubs.
- **Taken literally, it fails for K2 and K3:** a stub's z-rays are linkable to each other. So §2.8's ✓ in the N1 column for K2 and K3 is wrong for the literal N1. The review's correction stands.
- **What is meant comes in two forms:**
  - **N1-struct, for the enriched object.** (WF2): no private label of R is Dual to an obligation. It holds for Êx_P(Ψ) [proof, §1.4], and it gives Êx_P ∘ Êx_P = Êx_P literally, where Êx_P on enriched objects is hide_P (§5(f)).
  - **N1-obs, for any representation K.** No correct saturated diagram of K ⊎ T, for admissible T, contains an edge with a private colour.

| Representation | N1-obs | Reason |
|---|---|---|
| (R, Σ) | holds [proof] | by (WF2), and T has no private colour |
| K2, K3 | holds [proof] | no saturated diagram contains a stub (Theorem 3.1); the private residual rays are unlinkable, by (WF2) for K3, and by (F1) and P-saturation for K2's values |
| K1 | holds [proof] | as for K2 |
| K0 = Ψ | fails | the P-links are executed again |
| K4 | fails | its private d-links occur in every class that uses a gadget (§7) |

## 4. Labels and sharing

**Proposition 4.1 (labels invariant) [proof, by inspection of each definition].** Every operation reads a label ℓ only in one of three ways:
- (a) through Dual_B(ℓ, ℓ′), with ℓ′ a label or template and both renamed apart;
- (b) through ℓ's colour and polarity;
- (c) by copying ℓ verbatim into an output.

| Definition | Reads labels through |
|---|---|
| edges | (a) |
| saturation, including inside hide_A | (a) |
| correctness, principal solutions, residual values, entries | values only |
| isomorphisms of diagrams | star indices and positions |
| labelled entries | each label up to α |
| union; hide_A's residuals and Σ′ = Σ ∪ labels(L) | (c) |
| inertness, pruning | (a), (b) |
| admissibility, private and public | (b) |
| Stub(Σ) | (c), one stub per template |
| K4 (§7) | each label renamed apart and matched onto its own value |

Dual_B(ℓ, ℓ′), with the two renamed apart, is invariant under renaming ℓ alone. So suppose X̃ is X with each label occurrence renamed independently. Then every operation gives on X̃ the corresponding result for X, labels renamed independently, and every execution has the same diagrams, residual values and entries. By induction on expressions built from ⊎, hide, Stub, K4 and Ex, taking each label up to α *independently* loses nothing:
- for linkability;
- for repeated hiding, the induction step being hide;
- for composition.

The sharing between the rays of a star lives in its values. Values have one scope per star, and every principal solution updates them. No operation needs sharing between labels, so no refinement of the label is needed. ∎

**Where it would break [proof, by inspection].** Conditions that inspect variables shared across the rays of a star do not survive renaming each label alone, and are vacuous on labels. Examples are the library's H1 (`Separated`: no variable shared between an A-ray and a B-ray of a star) and CMP's (H1-br). They must be read on values. No definition or theorem of this note uses them.

## 5. Kinds of compositionality

**(a) Contextual adequacy:** T7, §2.5 [proof].

**(b) Recovery by projection (N2):** HA at W = ∅ [proof]. ≃_# holds under (Rig^exact) at ∅.

**(c) Union with disjoint private alphabets.**

*Proposition 5.1 [proof].* Suppose P1 ∩ P2 = ∅, Ψ1 has no colour of P2, and Ψ2 has none of P1. Then Êx_{P1∪P2}(Ψ1 ⊎ Ψ2) = Êx_{P1}(Ψ1) ⊎ Êx_{P2}(Ψ2) literally, with support Σ1 ∪ Σ2.
1. A (P1 ∪ P2)-edge joins two rays of one colour: a P1-colour, with both rays in Ψ1, or a P2-colour, with both in Ψ2. So a connected diagram lies in one module.
2. Saturation of a Ψ1-diagram relative to Ψ1 ⊎ Ψ2 is P1-saturation relative to Ψ1: Ψ2 has no P1-ray, and Ψ1 has no P2-port.
3. The public templates of Ψ1 ⊎ Ψ2 form Σ1 ∪ Σ2. ∎

Adequacy of the union then follows from T7 for Ψ1 ⊎ Ψ2, or from HA applied to each module in turn, with the other as part of the context.

**What is not executed:** the public links inside each Ψi, and those between Ψ1 and Ψ2. They are executed only by the final execution against a context, or by hiding. By T6 (§8.4), executing a live public link before the context is known changes the observable, so they must stay.

**(d) Hiding,** in four separate parts.

**(i) Associativity, commutativity and unit of ⊎ [proof].** These hold literally, up to reindexing, with unit (∅, ∅).

**(ii) Congruence.**

*Congruence for ⊎ [proof].* Suppose X ≡ Y for private colours P, and Z avoids P. For every W admissible for X ⊎ Z, Z ⊎ W is admissible for X. So X ⊎ Z ≡ Y ⊎ Z, for both readings. Enriched contexts are needed here: Z ⊎ W is enriched even when W is plain.

*Congruence for hide_c, sets [proof].* Suppose X ≡_E Y for P, and let W avoid P ∪ {c}. Then:

Ex(hide_c(X) ⊎ W) ≃_E Ex(X ⊎ W) ≃_E Ex(Y ⊎ W) ≃_E Ex(hide_c(Y) ⊎ W),

using HA, then the hypothesis, then HA.

*Congruence for hide_c, counts [proof under a hypothesis].* The same chain gives ≃_# when X and Y both satisfy (Rig_pub({c}, all)). Without it, the question is open.

*Proposition 5.3 (plain against enriched contexts) [proof].* If plain admissible contexts may use colours outside P, fresh ones included, then ≡^pl_E = ≡_E and ≡^pl_# = ≡_#.
- One direction is trivial: ι(T) is an enriched context.
- For the other, take an enriched admissible W = (L_W, Σ_W), and K(W) := K4(L_W) ⊎ Stub(Σ_W), with fresh colours d_s and z not used by X or Y. K(W) is a plain admissible context.
- By Theorem 7.1, in the enriched context X, and Theorem 3.1, Ex(X ⊎ W) and Ex(X ⊎ K(W)) are in bijection class for class, with equal entries. Likewise for Y. ∎

If contexts are confined to the module's public colours and neutral rays, as in CMP §2.1, this is open. HA does not depend on it: HA is proved for enriched W directly.

**(iii) Coherence of hidings.**

*Proposition 5.4 [proof].* Let A and D be disjoint op-closed selections, and X any enriched object. Then hide_D(hide_A(X)) ≈_set hide_{A∪D}(X), and both have obligations O(X) literally. Moreover they are ≈ iff exp is injective for (A, B = A ∪ D, W = ∅). That is the case, in particular, when every automorphism of every A-class of X fixes its free D-ports. The same holds for hide_A ∘ hide_D.
1. **The D-classes of Y := hide_A(X) are its (A∪D)-classes.**
   - A diagram over L′ has no A-edge (Lemma 2.4, step 4).
   - O(Y) = O(X), and free A-ports are Dual_A to nothing there, so the two saturation conditions coincide.
2. **Apply HA** with B = A ∪ D and W = ∅. Expansion is a residual-preserving surjection from the (A∪D)-classes of Y onto those of X.
3. **Compare.** hide_D(Y) lists the residuals of the former classes, and hide_{A∪D}(X) those of the latter. Their supports are O(Y) = O(X) and O(X). ∎

*Counterexample, counting [counterexample, computed, §11 D].* X = ι([+b, −b, +e] + [−e, a] + [−e, d]), A = {b}, D = {e}.
- The labelled residual [a, d] occurs twice in hide_e(hide_b(X)) and once in hide_{b,e}(X).
- The b-class C2, the 2-cycle, has a swap that exchanges its two free e-ports.
- hide_b(hide_e(X)) ≅ hide_{b,e}(X) on this residual [proof, by hand], because the e-classes are trees.

**(iv) Commutation with enrichment (the staging lemma).**

*Corollary 5.5 [proof].*
- **Sets.** hide_c(Êx_P(Ψ)) ≈_set Êx_{P∪{c}}(Ψ), hence ≡_E.
- **Counts.** They are ≈, hence ≡_#, when every automorphism of every P-class fixes its free c-ports.
- **What hiding does to labels and support:**
  - labels are kept, and values updated;
  - the c-execution is saturated relative to labels(R) ∪ Σ, on c;
  - afterwards, Σ′ = Σ ∪ labels(R), which is Σ minus its c-templates up to inert templates (Lemma 1.4).
- **Proof.** Propositions 1.3 and 5.4, with A = P and D = {c}, and Lemma 1.2. ∎
- **Witnesses [computed, §11 D].**
  - **The support is needed.** Take Ψ = [−a,+a,+a,+c] + [−c, n], with P = {a}. The first star drops out, so R = {[−c, n]} and Σ ∋ +c. hide_c with Σ gives no residual, which equals Êx_{a,c}(Ψ). Without Σ, it keeps [−c, n].
  - **Counts fail without the rigidity hypothesis,** by (iii)'s witness, with P = {b} and c := e.
- **The extra data that would repair counts.** It is the action of each P-class's automorphism group on its free c-ports. That is the boundary symmetry data, deferred as instructed.
- **The resolution of hiding,** in the coordinator's terms:
  - a theorem on sets;
  - a theorem on counts, under one listed hypothesis: rigidity of the hidden classes on their attached ports;
  - a precise obstruction without it: witness symmetry.

**(e) Associativity of enriched composition.** Define X ;_C Y := hide_C(X ⊎ Y).

*Lemma 5.6 [proof].* If Z avoids C, then hide_C(E) ⊎ Z ≈ hide_C(E ⊎ Z).
- No C-edge meets Z, so the C-classes of E ⊎ Z are those of E plus the singletons of Z.
- Saturation for Dual_C relative to O(E) ∪ O(Z) is saturation relative to O(E), since O(Z) has no C-colour.
- The singleton residuals are Z's stars, and both obligation sets are O(E) ∪ O(Z). ∎

*Proposition 5.7 [proof].* Let C ∩ D = ∅, Z avoid C, and X avoid D. Then:

(X ;_C Y) ;_D Z ≈ hide_D(hide_C(X ⊎ Y ⊎ Z)) ≈_set hide_{C∪D}(X ⊎ Y ⊎ Z) ≈_set hide_C(hide_D(X ⊎ Y ⊎ Z)) ≈ X ;_C (Y ;_D Z).

- The outer steps are Lemma 5.6; the middle steps are Proposition 5.4.
- hide and ⊎ preserve ≈ and ≈_set. Re-indexing diagrams gives the same set of residuals.
- So associativity holds up to ≡_E always.
- It holds up to ≈ when the C-classes are rigid on their free D-ports and the D-classes on their free C-ports. ∎

**(f) Idempotence [proof].** hide_A(hide_A(X)) = hide_A(X) literally.
1. Every A-label of L′ is Dual_A to nothing in O(X) = O(hide_A(X)).
2. So the A-classes of hide_A(X) are its singletons, with residuals the stars themselves.
3. The support becomes O(X) ∪ labels(L′) = O(X).

Hence Êx_P ∘ Êx_P = Êx_P literally. ∎

## 6. The ground case (B1) as a corollary

**Corollary 6.1 [proof].** Suppose every value of R at a port with a public colour is α-equivalent to its label. This holds when Ψ is ground. It also holds whenever the P-execution only renames each free public ray, which is H1′'s shape. Let R° be the plain residual constellation, with each ray labelled by its own value. Then (R°, Σ), and R° ⊎ Stub(Σ) (K2), have the same classes as (R, Σ) against every admissible context. So T7 holds for them: on sets, and on counts under (Rig_pub).
- **Public ports.** Relabelling a public port by its value replaces the label by an α-variant. By Proposition 4.1 this changes no class.
- **Private ports.** These are unlinkable under both labellings:
  - with templates as labels, by (WF2);
  - with values as labels, by (F1): a value Dual to an obligation would make its template Dual to one;
  - nor can two private values be Dual, for the same reason;
  - and contexts have no private colour.
- **Neutral ports** are never linked or linkable, under either labelling.
- **Stubs.** Theorem 3.1 handles them. ∎
- B1 is the ground instance.

**The support is still needed [counterexample, by hand].** Take Ψ = [−a, +a, +a, +e] + [+b, +b′], with P = {a} and T = [−e].
- The first star drops out of Ex_P: n copies have 2n ports +a and n ports −a. So R = R° = {[+b, +b′]}, and Σ ∋ +e.
- In Ex(Ψ ⊎ T), the ray −e is linkable to +e. Every diagram containing it contains the a-star, which cannot be saturated. So Ex(Ψ ⊎ T) = {[+b, +b′]}.
- Without Σ, Ex(R° ⊎ T) = {[+b, +b′], [−e]}.
- With Σ, −e is linkable and has no partner, which gives {[+b, +b′]}.

This is CMP's B row, with the module's internal colour made private.

**The support matters only through drop-out [proof].** A public ray never lies inside a P-class, because P-edges need P-colours. So every public template of a star that lies in some P-class is a label of R. Hence Σ ∖ labels(R) consists of the public templates of dropped stars.

§11 B is consistent with this. "Labels, no support" fails on 4 of 381 random pairs, and 17 pairs have drop-out. By the argument above, the failures are among those 17; the script does not cross-tabulate them.

**Proposition 6.2 (LB-support) [proof].** Let T1 = [s] with [s] ∉ Ex(Ψ ⊎ T1). Then every plain K with Ex(K ⊎ T1) ≃_E Ex(Ψ ⊎ T1) has a ray Dual to s.
- Otherwise the singleton [s] is a correct saturated diagram of K ⊎ T1, with entry [s]. ∎

In the example, s = −e, and R° has no ray Dual to it. The obligation must come from a support, a stub, or some star that lies in no class.

## 7. The gadget K4 and the lower bounds (T8)

**Definition (K4).** Let s = [(v1|ℓ1), …, (vn|ℓn)] be a labelled star.
- If every vi is α-equivalent to ℓi, then K4(s) is the plain star [v1, …, vn].
- Otherwise K4(s) := G_s + W_s, with G_s = [ℓ′1, …, ℓ′n, +d_s(x̄)] and W_s = [−d_s(σ(x̄))], where:
  - the ℓ′i are the labels renamed apart from each other, and x̄ lists their variables;
  - σ is the matcher with σ(ℓ′i) = vi for all i. It exists by (W1), since the ℓ′i have disjoint variables;
  - d_s is a fresh colour, one per star, private to the encoding.

This is CMP's G_κ and W_κ.

**Theorem 7.1 (K4 adequacy) [proof].** Let V be any enriched object that uses no d_s, and B any selection containing the d_s. Then Ex_B(K4(R) ⊎ V) and Ex_B((R, ∅) ⊎ V) are in bijection class for class, with equal entries. In particular K4(R) ⊎ Stub(Σ) and (R, Σ) agree on counts against every admissible context (with Theorem 3.1).
1. **Pairing.** In a saturated diagram every d_s-port is attached: +d_s(x̄) and −d_s(σ(x̄)) are Dual, and nothing else is Dual to either. W_s has one ray and G_s one d-port. So the G_s- and W_s-vertices are matched in pairs by d_s-edges.
2. **Merging.** Merge each pair into one vertex labelled s.
   - The pair's equation x̄ = σ(x̄)′ sends x̄ to σ(x̄)′. G_s's rays ℓ′i thereby take the values vi, renamed into W_s's scope.
   - Linkability of G_s's ports is decided by the templates ℓ′i, that is, by the labels.
   - This is the labelled star s. By (F2), correctness and residual values are preserved.
3. **Obligations.** Up to α, K4(R)'s templates are labels(R) plus the d-rays. For a plain star, the values are α-variants of the labels. The d-rays are Dual only to d-rays. So saturation corresponds.
4. **Bijection.** The matching is forced, so merging is a bijection on diagrams. Isomorphisms preserve star indices, hence pairs, so it is a bijection on classes. No rigidity is used. ∎

The gap in CMP's sketch was this pairing and the bijection, and both are as above. K4 fails N1-obs: every class that uses a gadget executes its private d-link.

**Lower bounds.** An entry e of Ex(Ψ) is *instantiation-witnessed* by an admissible plain context T0 if no ray of T0 is Dual to a ray of e and e ∉ Ex(Ψ ⊎ T0).

**Theorem 7.2 (LB-link) [proof].** Let K be a plain constellation over any colours, fresh private ones included, with Ex(K) ≃_E Ex(Ψ) and Ex(K ⊎ T0) ≃_E Ex(Ψ ⊎ T0). If e is instantiation-witnessed by T0, then every class of Ex(K) with entry e contains a link.
- A class with no link is a single star k of K. Its rays are e's, and they are unlinkable in K.
- No ray of T0 is Dual to them, so the singleton is still saturated in K ⊎ T0.
- That gives e ∈ Ex(K ⊎ T0) = Ex(Ψ ⊎ T0) on sets, a contradiction. ∎

I.2 (CMP §2.4) is the instance e = [+c(0)], T0 = [−c(1)].

**On "one link per properly instantiated class".** A properly instantiated public port, whose value is a proper instance of its template, suggests a T0: a ray Dual to the template but not to the value. It witnesses e when no other configuration of Ψ ⊎ T0 yields e.
- Proved: every class of K whose entry is witnessed contains a link.
- **Open:** a bound on the number of distinct links of K. One link of K can serve many classes, and a properly instantiated class need not be witnessed.

**LB-cycle (CMP §2.3) [proof, CMP's; I rechecked steps 1–6].**
- **Setting.** S = [+b, −b, +e], with b private and e public, both nullary. K ranges over constellations over nullary b and e and fresh private colours, with a, d ∉ K.
- **Hypothesis.** Ex(K) ≃_# Ex(S), and Ex(K ⊎ T) ≃_# Ex(S ⊎ T) for T = [−e, a] + [−e, d].
- **Conclusion.** Some class of K ⊎ T contains a cycle of private links among stars of K. By (F3), Ex(K ⊎ T) then has infinitely many classes.
- The checked steps:
  - step 1 gives K an unlinkable +e, hence no −e;
  - the swap of a and d is an involution on an odd set of classes (§11 F: one), so it has a fixed point;
  - the rigidity lemma excludes trees.

**Which representations each bound covers (T8).**

| Bound | Covers | Does not cover |
|---|---|---|
| LB-link (Thm 7.2) | every plain K agreeing with Ψ on sets at ∅ and T0 | enriched representations. (R, Σ) has no link: its labels carry the conditional obligation that §2.4 shows no plain star can carry |
| LB-support (Prop 6.2) | every plain K agreeing with Ψ on sets at T1 | nothing escapes it; it is met by Σ, by stubs, or by stars in no class |
| LB-cycle (CMP §2.3) | plain K over nullary b, e and fresh private colours, with a, d ∉ K, agreeing on counts at ∅ and T | other signatures; agreement on sets; representations with boundary-symmetry data (CMP's K6, records not rechecked) |

None of them is a bound for arbitrary semantic interfaces.

## 8. Ordinary execution: T1, T2, T4, T5, T6, T9

### 8.1 The split, and the refined T1/T2

**Setting.**
- Star bracketing: U := Cl(Ψ′ ⊎ Ψ) and S := Cl(Ψ′ ⊎ Ex(Ψ)), with E_U and E_S their entry sets.
- Ex(Ψ) has one star ρ_κ per class κ, read off a fixed representative δ_κ.
- In a union diagram, the *blocks* are the components of the Ψ–Ψ edges.
- The diagram operations exp (insert δ_κ for each ρ_κ) and con (contract blocks, under chosen isomorphisms) are those of §2.3. As operations on correct diagrams they need no hypothesis.

**Lemma 8.0 [proof] (CMP's consequence of (F2)).**
- No edge of a diagram over Ψ′ ⊎ Ex(Ψ) joins two residual vertices. If two exposed values were Dual, their templates would be Dual by (F1), against saturation of the classes.
- So the blocks of exp(ε) are exactly the inserted copies. This holds without (Sep).

**Theorem 8.1 (T1, refined) [proof].**
- **(a) Under (L1) ∧ (L2),** exp: S → U is a well-defined, entry-preserving map on classes, so E_S ⊆ E_U.
  - Edges stay Dual by (F1); correctness and entries hold by (F2).
  - A free block port has a template unlinkable in Ψ. It is Dual to no ray of Ψ′, by (L1): otherwise its value would be linkable in ε.
  - A free Ψ′ port is Dual to no ray of Ψ′, as in ε, and to no template of Ψ, by (L2): otherwise an exposed value would be Dual to it.
  - **Well defined on classes:** an isomorphism of staged diagrams extends by the identity on the inserted copies.
- **(b) Under (Sep),** every union class δ contracts.
  - Its blocks are saturated classes of Ψ: a block port attached to Ψ′ has, by (Sep), no Ψ-partner.
  - con(δ) is a staged class with the same entry, saturated by (F1) and (F2) (CMP's A1), and exp(con(δ)) ≅ δ.
  - So E_U ⊆ E_S. Choosing one contraction per class gives an injection U_e ↪ S_e, since con(δ1) ≅ con(δ2) implies δ1 ≅ δ2.
- **(c) Under all three,** exp is onto.
  - U ≃_E S, and |S_e| ≥ |U_e| for every e: cardinals, a choice of preimages; in the countable setting, no choice is needed.

**What makes expansion well defined.** Fixed representatives δ_κ, with ρ_κ's positions read off δ_κ's free ports, and the extension of isomorphisms by the identity on blocks. **Why it is onto.** con supplies preimages, and it needs (Sep).

**Theorem 8.2 (T2, refined) [proof].** Assume (L1) ∧ (L2).
- exp is injective iff (Rig^exact) holds: every reattachment ε^α of every staged class ε, by automorphisms α of its blocks, is isomorphic to ε. This is the fibre argument of §2.4, with Lemma 8.0 for the blocks.
- It suffices that every automorphism of every class of Ψ that occurs in a staged class fixes its attached free ports. This is CMP's (Rig), and it holds when Ex(Ψ) has finitely many classes.
- (Sep) is not needed. Under (L1) ∧ (L2) ∧ (Rig), |S_e| ≤ |U_e|; with (Sep) as well, U ≃_# S.

**The coordinator's split is confirmed as stated.**
- (L1) ∧ (L2) alone make expansion a map S → U.
- (Sep) alone gives contraction, so U ⊆ S, with |U_e| ≤ |S_e|.
- (Rig) with (L1) and (L2) makes expansion injective without (Sep).
- So, under the other conditions, competition can only add union classes and entries, and lost eligibility can only add staged ones.

The rows of CMP §1.5 all go in the predicted direction [proof, from the rows' conditions; the data are CMP's, computed]. I read the coordinator's W1 as the (Sep) sets row, and W2, W3 as the (L1)-only and (L2)-only rows.

| Row | Broken | Prediction | CMP's data |
|---|---|---|---|
| A′ | (Sep) | (L1), (L2), (Rig) hold, so #S_e ≤ #U_e | [] ×2 against ×4 |
| (Sep), sets | (Sep) | E_S ⊆ E_U | {[d], [e]} ⊆ {[], [d], [e], [d, e]} |
| B | (L2) | (Sep) holds, so E_U ⊆ E_S | {[+b, +b′]} ⊆ {[−e], [+b, +b′]} |
| #290 | (L1), (L2) | E_U ⊆ E_S | {[d]} ⊆ {[+e(a)], [−e(b)], [d]} |
| (L1) only | (L1) | E_U ⊆ E_S | yes |
| (L2) only | (L2) | E_U ⊆ E_S | yes |
| (Rig) | (Rig) | equal sets, #S_e ≥ #U_e | [a, d]: 2 ≥ 1; [a, a, d]: 3 ≥ 1 |
| triple A, right bracketing | (Sep) and (L2), the latter by consumption | none | E_U ⊆ E_S, by coincidence |

### 8.2 T4: irredundance

**T4 [counterexample, computed (CMP §1.5); directions checked here].** For star bracketing:
- each of (Sep), (L1) and (L2) is irredundant for U ≃_E S: a row of §1.5 breaks it alone, and the sets differ;
- (Rig) is irredundant for U ≃_# S given the other three: the (Rig) row.

This is irredundance of a sufficient family, not necessity.
- A′ agrees on sets although (Sep) fails.
- CMP §1.6 gives cases where (L2) fails and U = S.
- (H2′) is not needed.

### 8.3 T5: the directional diagnostic

**Corollary 8.3 (directional diagnostic) [proof, from Theorem 8.1].**
- E_U ∖ E_S ≠ ∅ ⇒ ¬(Sep).
- E_S ∖ E_U ≠ ∅ ⇒ ¬(L1) ∨ ¬(L2).

**Per class [proof].**
- **A union-only entry e** is carried by a union class δ that does not contract. Contraction fails only at a block port attached to Ψ′ whose template has a Ψ-partner. That is a *competing port*, exhibited in δ.
- **A staged-only entry e** is carried by a staged class ε whose expansion is correct but not saturated. It has a linkable free port, which is one of two kinds:
  - an exposed port whose template is Dual to a ray of Ψ′ but whose value is not. This is an (L1) failure: instantiation of an exposed ray;
  - a Ψ′ port whose ray is Dual to a template of Ψ but to no exposed value and no ray of Ψ′. This is an (L2) failure, with CMP §4.1's three sub-cases: consumption, drop-out, instantiation.

**Counting [proof].**
- If |U_e| > |S_e|, some union class with entry e has a competing port. Otherwise con gives an injection U_e ↪ S_e.
- If |S_e| > |U_e|, some staged class with entry e has a non-saturated expansion, or a block automorphism moves an attached port (witness symmetry). Otherwise exp restricted to S_e is a well-defined injection.

**Status.** This is a diagnostic: every failure exhibits one of the mechanisms. It is not a causal claim, and not a characterisation. A condition can fail with no difference (A′ on sets; CMP §1.6), and a mechanism can be exhibited in a class without being "the cause" of the difference.

### 8.4 T6: public links

**Setting (CMP §3.1).**
- ℓ = (r, s) is a public link of Ψ, and R ∋ r, s is closed under Dual partners in Ψ.
- Ψ^R recolours R with a fresh private colour, and E_L := Ex(Ψ^R) + Stub(Σ_Ψ).
- New here: E_L^lab := (labelled residuals of Ψ^R's private execution, Σ_Ψ). Here Σ_Ψ is Ψ's public templates with their original colours, so r and s are in it. E_L^lab is "execute ℓ with labels and support".
- For ℓ live in a class κ with principal solution u, the probes are p_r := a fresh copy of op(u(r)) and p_s := a fresh copy of op(u(s)).
- **Partner property (CMP):** a ray Dual to p_r is Dual to s, by (F1), so it lies in R. Likewise for p_s and r.

| Result | Status | Hypothesis | Separates Ψ from | Reading |
|---|---|---|---|---|
| C0 | [proof] CMP | none | Ψ^R (no support) | sets |
| C1 | [proof] CMP | ℓ live, Ex(Ψ) finite | Ψ^R, E_L | counts |
| C1′ | [proof] CMP | ℓ live and a bridge of some class | Ψ^R, E_L, and E_L^lab (same proof) | sets |
| **C1*** | [proof] new | ℓ live; no finiteness | E_L, E_L^lab | counts |
| **C1″** | [proof] new | ℓ live on a cycle of an open class | E_L, E_L^lab | sets |
| cycle-only, closed | **open**; both outcomes occur | every class containing ℓ is closed and has ℓ on a cycle | identity wire: not separated on sets; swap wire: separated | sets |

**C1* [proof].** Let T := [p_r, m] + [p_s], with m a fresh neutral marker.
1. **The executed side, E_L or E_L^lab.**
   - No ray or label coming from Ψ^R is Dual to p_r or p_s: R is recoloured, and other rays are excluded by the partner property.
   - p_r, a copy of u(s), has s's polarity and is Dual to the template r ∈ Σ_Ψ (or to r's stub). Likewise p_s is Dual to s. So both are linkable.
   - Their only partners are each other: they are fresh copies of op(u(r)) and op(u(s)), with opposite polarities and the same term.
   - So the only class containing m is the pair [p_r, m]–[p_s], with entry [m].
2. **The union side.** The pair is a class. So is D, defined as κ without the edge ℓ, with p_r attached at r and p_s at s. If ℓ is a bridge, take κ_r with [p_r, m] instead.
   - D is correct: u, extended to the probes' fresh variables, solves it.
   - D is saturated. A free port of κ Dual to a probe would be Dual to r or s, hence linkable in Ψ.
   - D contains m and vertices of Ψ.
3. **Conclusion.** At least two union classes contain m, against exactly one on the executed side. If D's entry is [m], the counts of [m] differ. Otherwise the entry sets differ. ∎

**C1″ [proof].** Suppose ℓ lies on a cycle of κ and κ has a free port. Then D's entry contains m and at least one more ray, so it is not [m]. The executed sides have no class with that entry. ∎

**The remaining case [proof; computed, §11 E].** Every class containing ℓ is closed and contains ℓ on a cycle. Then Ex(Ψ) is infinite, and on sets both outcomes occur.
- **The identity wire is executed invisibly on sets.** Take Ψ = [+c, −c], c nullary and public, and E_L^lab = ({[]} for each cycle class, Σ = {+c, −c}). Then Ψ ≡_E E_L^lab [proof].
  - In Ψ ⊎ T, chains of wires join a +c of T to a −c of T. Wires also form closed cycles.
  - The rays are ground, so contracting a chain to a direct link changes no equation and no entry. A closed cycle matches an [] star.
  - On both sides, every nullary c-port of T is linkable and must be linked. Rays of other arities are unaffected.
  - Counts are separated, by C1*.
- **The swap wire is separated on sets.** Take Ψ = [−c(X,Y), +b(Y,X)] + [−b(U,V), +c(U,V)], with b private.
  - Against T = [+c(Z1,Z2), m(Z1,Z2)] + [−c(W1,W2), n(W1,W2)], the union has [m(X0,X1), n(X1,X0)], through an odd number of passes, each of which swaps.
  - The executed side links T's ports directly and lacks it [proof; computed].
- **Open:** a criterion that decides between these outcomes. A natural conjecture is that a closed cycle-only link can be executed on sets exactly when every path through the module acts on T's terms as a direct link does. I have not formulated it precisely or tested it.

### 8.5 T9: Girard's explicit forms

**T9 [proof, CMP's EF1 and EF5, re-derived here].**
- **The reconstruction.** Ê(X) := Ex(X ⊎ CA), with catch-alls CA = {[+c(x̄), mk⁻_c(x̄)], [−c(x̄), mk⁺_c(x̄)]} for each colour and arity. π_G deletes every entry with a mark.
- **The observable** is the closed part Ex^cl(X): the correct diagrams of X with no free coloured port. Such diagrams are automatically saturated.
- **EF1.** π_G(Ê(X)) = Ex^cl(X).
  - CA makes every coloured port linkable.
  - A catch-all is a leaf.
  - So the classes of X ⊎ CA are the correct diagrams of X with every free coloured port capped, plus the cap pairs.
- **EF5.** For this observable, star bracketing holds under (Sep) alone: Ex^cl(Ψ′ ⊎ Ex(Ψ)) ≃_E Ex^cl(Ψ′ ⊎ Ψ), and ≃_# under (Rig).
  - In the split's terms, expansion needs nothing, since a closed diagram has no free coloured port whose linkability could change. Contraction needs (Sep).
- **Qualification.** This is a compositional reconstruction of TS I's closed normal form, not of ES2022's Ex. N2 fails for Ex (EF2), and N3 fails (EF3).
- **Comparison with stubs.** Catch-alls restricted to the module's own templates are the stubs (CMP's comparison [proof]).
- **Comparison with HA.** HA reconstructs all of Ex, not only its closed part, by keeping the labels and Σ instead of capping.

## 9. Relation to the library (paper-audit at 2824cf53, read only)

### 9.1 #341's associativity on colour-separated linear pairs

`Locations.LinearPair` (LinearLocated.lean l. 698) has these fields:
- op-closed S;
- colour separation;
- objective P and R;
- finite support of P ⊎ R;
- at most one partner for each ray;
- locatedness of P ⊎ R.

Its theorems are:
- `LinearPair.entries_eq`: Ex_S(Ex_S(P) ⊎ R) and Ex_S(P ⊎ R) have the same entries;
- `LinearPair.execution_presentationEquivalent`: with multiplicities, under `FiniteClasses`;
- `executionAssoc_entries` and `executionAssoc_presentationEquivalent` (LinearTrefoil.lean ll. 183, 197), which apply these to both bracketings of a triple.

**A1 and A2 subsume them [proof, modulo my reading of the Lean statements].** Take Ψ = P and Ψ′ = R, with the selection S throughout.

| Condition | Supplied by |
|---|---|
| (Sep) | `LinearPair.noSelectedRay`: R has no ray of P's inner colours, which follows from colour separation and at most one partner. A P-ray with a P-partner has an inner colour, so it has no R-partner (`not_inside_and_across`) |
| (Inst), hence (L1) | H1′, `LinearPair.renamesSelected`, from locatedness (`LocatedAt.renamesSelected`). An exposed outer-coloured value is a renaming of its template |
| (L2) | (Sep) ∧ H2 ∧ (Inst), by CMP's Proposition 1.4 (H2 implies (H2′)). H2 is `LinearPair.normalising`, from at most one partner, finite support and renaming links (`AtMostOnePartner.normalising`, with `LocatedAt.renamingLinked`) |
| (Rig) | `FiniteClasses`, which gives trees by (F3), and the rigidity lemma |

- **Locatedness supplies (Inst),** as the brief presumed. Through renaming links, it also supplies H2.
- **#290's pair has at most one partner for each ray but is not located.** Its link −c(X)–+c(a) is not a renaming, and the exposed value +e(a) is a proper instance of +e(X). So H1′, (Inst), (L1) and (L2) fail.
- **Star bracketing in the library.** `entries_eq` is proved as `rayInjectiveExecutionEntries_expansion_disjointUnion`, the `PartialExecutionUnion` theorem, composed with the reselection `sameLinks_innerColours`. So star bracketing, when Ψ′ has no ray of Ψ's internal colours, is a short corollary of library theorems under H1′ and H2. It is not a standalone named theorem.

### 9.2 Lemma 3.17 and Thm 3.18 (H1′, H2, (L1c))

**The library's results [Lean].**
- `PartialExecutionUnion`, in #184's fragment: objective Φ and Φ′, disjoint op-closed A and B, and H1′ and H2 for B on Φ.
  - If Φ′ has no B-ray (`NoSelectedRay`), then Ex_{A∪B}(Ex_B(Φ) ⊎ Φ′) and Ex_{A∪B}(Φ ⊎ Φ′) have the same entries.
  - This is `rayInjectiveExecutionEntries_expansion_disjointUnion`.
- `PartialExecutionSets` has the case Φ′ = ∅. H1′ in both directions and H2 for A and for B give Thm 3.18, Ex_A(Ex_B(Φ)) against Ex_{A∪B}(Φ), on sets.
- With multiplicities, both fail (#192).

The library's docstring paraphrases ES2022 Lemma 3.17, with Def 3.15's premise. I have no source copy in my folder, so I do not quote the lemma.

**(L1c), in the library's order (first B, then A ∪ B).** If the template of an exposed A-port of a B-class is A-Dual to some ray of Φ, then its exposed value is A-Dual to some exposed value of Ex_B(Φ).

**Proposition 9.1 [proof]. H1′ ∧ H2 ⇒ (L1c).**
1. Let p be an exposed A-port of a B-class, with template t A-Dual to a ray r of Φ.
2. By H2, r's star lies in a B-class λ. An A-ray carries no B-edge, so r's port is an exposed A-port of λ.
3. By H1′, the values at p and at r's port are renamings of t and of r. Dual is invariant under renaming each side, so the values are A-Dual. ∎

**The converse fails [counterexample, by hand].** Take Φ = [+b(X), +a(X)] + [−b(0)] + [−a(0)], with B = {b} and A = {a}.
- The b-class exposes +a(0), with template +a(X), and the singleton [−a(0)] exposes −a(0). So (L1c) holds.
- +a(X) is instantiated, not renamed, so H1′ fails.

**Proposition 9.2 (the enriched analogue of `PartialExecutionUnion`) [proof].** Let Φ and Φ′ be objective, with Φ′ having no B-ray, and A, B disjoint and op-closed. Then Ex_{A∪B}(hide_B(ι(Φ)) ⊎ ι(Φ′)) ≃_E Ex_{A∪B}(Φ ⊎ Φ′), with no H1′ and no H2. It holds with ≃_# under (Rig_pub(B, A∪B)).
- This is HA with X = ι(Φ), hidden selection B, final selection A ∪ B and W = ι(Φ′), together with Proposition 1.1. ∎
- Selecting A only in the last stage changes nothing: residual B-ports are B-unlinkable, and Φ′ has no B-ray. So the analogue of the library's `_stages_` form holds too.
- **The enriched analogue of Thm 3.18** is Proposition 5.4: hide_A(hide_B(ι(Φ))) ≈_set hide_{A∪B}(ι(Φ)) with no hypothesis, and ≈ under rigidity. #192 is the witness-symmetry case.

**Proposition 9.3 (when plain and enriched agree) [proof].** Assume H1′ and H2 for B on Φ, and that Φ′ has no B-ray. Then ι(Ex_B(Φ)) ⊎ ι(Φ′) and hide_B(ι(Φ)) ⊎ ι(Φ′) have the same classes for A ∪ B. So the library's theorem is the instance of Proposition 9.2 in which labels and support are redundant.
1. **A-ports.** Values are renamings of templates, by H1′, so labels may be replaced by values (Proposition 4.1). *H1′ guards against instantiation.*
2. **B-ports of residuals.** They are B-unlinkable relative to Φ's templates, and hence relative to values, by (F1). Φ′ has no B-ray. So on both sides they are never linked and never linkable. Ports of other colours, and neutral ports, are unselected on both sides.
3. **Obligations.** The B-templates of Φ are inert, by 2.
   - By H2, every star of Φ lies in a B-class, where its A-rays are free.
   - So, by H1′, every A-template of Φ is, up to α, a residual value.
   - The two obligation sets therefore agree on A. *H2 guards against drop-out.* ∎

**The analogue cannot drop `NoSelectedRay` [counterexample, by hand].** Take Φ = [+b] + [−b] and Φ′ = [−b, d], with B = {b}.
- The union gives {[], [d]}.
- The enriched side gives {[]}: [−b, d] is linkable through Σ, and its only partner was consumed. This is competition, CMP's A*.

**What is new relative to the library.**
- (Sep), (L1), (L2) and (Rig) as exact linkability conditions, weaker than H1′, H2 and `NoSelectedRay`.
- Rigidity as a condition on automorphisms, (Rig^exact) and (Rig_pub). The library's counting results go through trees (`_ofTrees`).
- The split of T1/T2: directions, the surjection, and the diagnostic.
- The enriched calculus, which the library does not have:
  - labels and support;
  - HA, proved without H1′, H2 or (Sep);
  - its algebra: coherence, staging, associativity, idempotence;
  - the stub encoding and K4.
- Proposition 9.3 shows why H1′ and H2 work: they make labels and support redundant.

**Not new.** The expansion architecture for colour staging already exists in `PartialExecutionTrees`, as I read it: a map on classes, onto and not injective, with a round trip.

## 10. Optional and deferred items

- **Done, because cheap:**
  - T6's cycle case: C1* and C1″, with both outcomes exhibited in the closed case (§8.4);
  - the per-entry form of K4's lower bound (Theorem 7.2).
- **Open:**
  - a criterion for the closed cycle-only case;
  - a global bound on K's links;
  - ≡_# as a congruence for hiding without rigidity;
  - the plain/enriched coincidence of ≡ when contexts are confined to Q and neutral rays.
- **Deferred, as instructed:**
  - general symmetry-preserving reconstruction;
  - boundary-group data, and a formula for the fibres through automorphism groups. §2.4 gives the fibres as reattachment sets {δ′^α}, which is all that the counting statements here use.

## 11. Bounded checks [computed]

**How the checks were run.** Each section was run as `TMPDIR=<folder>/tmp python3 -I spec_checks.py <section>`, with output in spec_checks_<sections>.out. Section C is the exception: it was run as `python3 -I spec_checks_c2.py 71 700 6 200000`, the same generator and predictions with a cap on matchings and progress output, with output in spec_checks_C2.out. stellar.py is unchanged; spec_lib.py adds the enriched calculus:
- `SExec`: execution relative to a support;
- `enrich`, `hide`, `stubs` and `gadget` (K4).

**The bounds.**
- "Bound n" means diagrams with at most n vertices.
- "Probably finite" is stellar.py's heuristic: no class in the top two sizes, and no truncation. The random sections keep only such executions, whose classes are trees.
- So the random sections test the rigid case of each statement. The non-rigid cases are the hand-built witnesses (F, D examples).

**The results.**

| Section | Content | Seed | Bound | Result |
|---|---|---|---|---|
| A | T7 on I.2's module, P = {a, b}, against nine contexts | none | 6 | labels + support, labels + stubs and K4 + stubs agree with the union on counts in 9/9. K1 (plain) agrees in 4/9 and K2 (plain + stubs) in 6/9. "Labels, no support" agrees in 9/9, since I.2 has no drop-out. R = [+c(0){+c(Y)}], and K4 = [+c(X), +d0(X)] + [−d0(0)] |
| B | T7 on random unary modules, private a, public c | 61 | 6 | 160 modules × 6 contexts give 381 kept pairs (5 with an instantiated label, 17 with drop-out). Labels + support, labels + stubs and K4 + stubs agree with the union on sets and counts in 381/381. K1: 375/381. K2: 379/381. Labels without support: 377/381 |
| C (run as spec_checks_c2.py 71 700 6 200000) | the split on random star bracketings, colours a and c | 71 | 6, and at most 200000 matchings per execution | 700 trials, of which 309 were kept and 391 skipped as not probably finite or capped. (L1) ∧ (L2) held in 213 trials, and in all 213, E_S ⊆ E_U and #S_e ≤ #U_e (finite, hence rigid). (Sep) held in 205, and in all 205, E_U ⊆ E_S and #U_e ≤ #S_e. All three held in those same 205, and in all 205 the counts were equal. The sets differed in 100 trials: 55 had a union-only entry, all with ¬(Sep); 96 had a staged-only entry, all with ¬(L1) ∨ ¬(L2). Prediction failures: 0. The sample never had (Sep) without (L1) ∧ (L2), so the (Sep) direction was not tested in isolation. (L1) ∧ (L2) without (Sep) occurred in 8 trials. The uncapped run of the same section (spec_checks.py C) was stopped after about 40 minutes with no output, and is superseded by this one |
| D | hiding on random modules: private a, c to be hidden, public e | 81 | 6 | 143 modules kept (of 220): 4 with drop-out, 8 with an instantiated label after hiding c. (iv) staging holds on sets and multisets 143/143; (iii) coherence holds on sets and multisets 143/143. HA holds on sets and counts in 563/563 pairs, and T7 composed with HA in 563/563. Ablations: without the support in hide_c, sets agree in 560/563; with plain values and no support, 555/563. Prediction failures: 0 |
| D examples | drop-out; witness symmetry | none | 6 (b-cycles of up to 4 stars) | drop-out: Ψ = [−a,+a,+a,+c] + [−c,n], P = {a}. R = [−c, n]; hide_c with Σ gives nothing, as Êx_{a,c}(Ψ) does; without Σ it gives [−c, n]. Symmetry: Ψ = [+b,−b,+e] + [−e,a] + [−e,d], P = {b}; [a, d] occurs twice in hide_e(Êx_b(Ψ)) and once in Êx_{b,e}(Ψ) |
| E | T6, closed cycle-only links | none | 6 | identity wire against [+c,m] + [−c,n]: union {[] ×6, [m,n] ×5}, executed {[] ×1, [m,n] ×1}, same sets. Swap wire against [+c(Z1,Z2), m(Z1,Z2)] + [−c(W1,W2), n(W1,W2)]: union {[] ×3, [m(X0,X1), n(X0,X1)] ×2, [m(X0,X1), n(X1,X0)] ×1}, executed {[] ×1, [m(X0,X1), n(X0,X1)] ×1}, different sets. Identity wire against [−c,m] + [+c]: union {[] ×6, [m] ×5}, executed {[] ×1, [m] ×1}, so C1* separates counts |
| F | the probe for (Rig_pub): [+b,−b,+e], b private, against [−e,a] + [−e,d] | none | 6 (b-cycles of up to 4 stars) | entry [a, d]: union 1, labelled 2. Every class with that entry has 4 vertices, so the counts are exact within the bound |

**Remarks and limits.**
- Section B's "same entry multiset as labels + support" column equals its counting column in every row.
- The random modules are unary, with at most three stars of at most three rays, and contexts of at most two stars of at most two rays.
- No random section samples non-rigid classes, since infinite executions are filtered out.

## For the paper

Exact definitions and statements, each with its status. The proofs are in the sections cited.

**Scope of every statement.**
- the objective fragment;
- ray-injective diagrams;
- ES2022 correctness;
- op-closed selections;
- saturation as "no free port has a label Dual to an obligation";
- classes as isomorphism classes preserving star indices and positions;
- the readings ≃_E (sets of entries) and ≃_# (multiplicities);
- countable constellations.

### Definitions

- **D1 (enriched objects, §1.2).**
  - A labelled ray (v | ℓ) has v an instance of ℓ, (W1), with the same colour and polarity.
  - A labelled star's values share one scope, and its labels are each up to α.
  - An enriched object is X = (L, Σ), with obligations O(X) = labels(L) ∪ Σ.
  - Union is (L1 ++ L2, Σ1 ∪ Σ2), and ι(Φ) labels each ray by itself.
- **D2 (execution, §1.3).** Edges join ports with Dual labels; equations are on values; saturation is relative to O, read on labels. Residuals carry updated values and unchanged labels.
- **D3 (hiding, §1.4).** hide_A(L, Σ) := (L′, Σ ∪ labels(L)), where L′ lists one residual per class of the A-execution of L saturated relative to labels(L) ∪ Σ: labels kept, values updated.
- **D4 (enrichment).** Êx_P(Ψ) := (labelled P-residuals of Ψ, Ψ's public templates) = hide_P(ι(Ψ)), up to inert templates (Prop. 1.3 [proof]).
- **D5 (composition).** X ;_C Y := hide_C(X ⊎ Y).
- **D6 (contexts and equivalences, §1.5).**
  - A context is admissible for P if it is enriched, satisfies (W1), and has no P-colour anywhere.
  - ≡_E and ≡_# quantify over admissible enriched contexts, observing with all colours selected.
  - ≈ means the same list of labelled stars up to isomorphism and reindexing, and the same obligations up to inert templates. ≈_set is the same with sets of stars.
- **D7 (stubs, §3).** Stub(Σ) has one star [t, +z, +z, −z] per t ∈ Σ, with z fresh.
- **D8 (rigidity, §2.1).**
  - (Rig^exact): every reattachment δ′^α is isomorphic to δ′.
  - (Rig_pub(A, B)): every automorphism of every A-class fixes its free ports with a colour in B ∖ A.

### Contribution II: enriched execution

**Theorem A (hiding adequacy) [proof, §2]. The suggested principal theorem.** Let X be an enriched object, A ⊆ B op-closed selections, and W an enriched object with no colour of A.
1. Expansion is a well-defined surjection from Cl_B(hide_A(X) ⊎ W) onto Cl_B(X ⊎ W) that preserves entries and labelled entries. Contraction lifts every class. Hence ≃_E.
2. For every entry, the hidden side has at least as many classes. Expansion is injective iff (Rig^exact). It is injective for all such W iff (Rig_pub(A, B)), which holds when every A-class is a tree, in particular when there are finitely many A-classes. ≃_# holds at W iff expansion is injective over every entry with finitely many classes in Ex_B(X ⊎ W). So (Rig_pub(A, B)) gives ≃_# for all W; it is not necessary for that [counterexample, by hand, §2.5].
3. Lemmas: (F2) [Lean], `not_dual_self` [Lean], the rigidity lemma [proof], (F3) [Lean; sketch for labelled diagrams]. Not used: (F1), (Sep), (L1), (L2), H1′, H2.

**Corollary A.1 (T7, contextual adequacy) [proof].** For every module Ψ with private colours P and every admissible plain context T, Ex(Êx_P(Ψ) ⊎ T) ≃_E Ex(Ψ ⊎ T). The same holds for every admissible enriched W in place of ι(T).
- **Counts.** Expansion is injective for all T iff (Rig_pub). So ≃_# holds for all T under (Rig_pub), in particular when Ex_P(Ψ) is finite.
- **Exactly:** ≃_# holds at T iff expansion is injective over the entries with finitely many union classes.
- **(Rig_pub) is sufficient for ≃_# but not necessary.** With infinite multiplicities, non-injectivity is invisible (§2.5).
- **Without it,** the enriched side can only have more classes (§11 F).

**Corollary A.2 (N2, recovery by projection) [proof].** Ex(Êx_P(Ψ)) ≃_E Ex(Ψ), and ≃_# under (Rig^exact) at the empty context.

**Proposition A.3 (union) [proof, §5(c)].** For disjoint private alphabets, each avoided by the other module, Êx_{P1∪P2}(Ψ1 ⊎ Ψ2) = Êx_{P1}(Ψ1) ⊎ Êx_{P2}(Ψ2) literally. The public links inside and between the modules are not executed, and by T6 they cannot be.

**Theorem B (the algebra of hiding) [proof, §§1.4 and 5].**
- (i) ⊎ is associative and commutative with unit (∅, ∅), literally.
- (ii) Congruence.
  - ≡_E and ≡_# are congruences for ⊎.
  - ≡_E is a congruence for hide_c.
  - ≡_# is a congruence for hide_c when both objects satisfy (Rig_pub({c}, all)). Otherwise this is open.
- (iii) Coherence. hide_D ∘ hide_A ≈_set hide_{A∪D} ≈_set hide_A ∘ hide_D, with the same obligations. The first relation is ≈ when the A-classes are rigid on their free D-ports [proof]. In general it is not [counterexample, computed: [+b,−b,+e] + [−e,a] + [−e,d], with A = {b} and D = {e}].
- (iv) Staging.
  - hide_c(Êx_P(Ψ)) ≈_set Êx_{P∪{c}}(Ψ), hence ≡_E. They are ≈ when the P-classes are rigid on their free c-ports.
  - The c-execution is saturated relative to labels(R) ∪ Σ. The templates of dropped stars are needed there [counterexample, computed].
  - Afterwards Σ′ = Σ ∪ labels(R), which is Σ minus its c-templates up to inert templates. Dropping them is harmless (Lemma 1.4).
- (v) Associativity. If Z avoids C and X avoids D, then (X ;_C Y) ;_D Z ≈_set X ;_C (Y ;_D Z), hence ≡_E. They are ≈ under the rigidity of (iii) both ways.
- (vi) Idempotence. hide_A ∘ hide_A = hide_A literally, so Êx_P ∘ Êx_P = Êx_P.
- **Counting obstruction [counterexample, computed].** In the witness of (iii), the two staged classes differ only in which of the residual's two e-positions each marker is attached to. Labels and Σ are the same at both positions, so no change to them identifies the two classes. The datum that would repair counts is the automorphism groups' action on the boundary (deferred).

**Theorem C (representations) [proof].**
- (1) **Stubs.** For the final execution (z selected), (R, Σ) and R ⊎ Stub(Σ) have literally the same correct saturated diagrams against every admissible context (Thm 3.1).
- (2) **Labels.** Labels taken independently up to α suffice for every operation, repeated hiding and composition included, since every definition reads labels only through Dual of two labels renamed apart, through colours, or by copying (Prop. 4.1). The sharing lives in the values.
- (3) **B1.** When each value is α-equivalent to its label, the plain residuals with the support (or stubs) are adequate (Cor. 6.1). The support is still needed, because of drop-out [counterexample].
- (4) **K4.** K4(R) ⊎ Stub(Σ), a plain constellation over the signature and fresh private colours, has the same classes as (R, Σ) against every admissible context (Thm 7.1). It pays one private link for each gadget star in each class.

**N1, restated.** N1-struct for the enriched object is (WF2): no private label is Dual to an obligation. It holds for Êx_P(Ψ), and it gives idempotence. N1-obs for any representation says that no class against an admissible context has a private edge. It holds for (R, Σ), K1, K2 and K3, and fails for K0 and K4. The literal N1 fails for the stub encodings, so CMP §2.8's N1 marks for K2 and K3 should read "N1-obs".

**Theorem D (T8: lower bounds for plain representations) [proof].** They cover plain constellations only, as tabulated in §7:
- **LB-link:** every class of a plain K agreeing on sets at ∅ and T0 whose entry is instantiation-witnessed by T0 contains a link.
- **LB-support:** a plain K agreeing on sets at [s], with [s] ∉ Ex(Ψ ⊎ [s]), has a ray Dual to s.
- **LB-cycle (CMP §2.3):** for the symmetric boundary [+b,−b,+e], plain K over nullary b, e and fresh private colours with a, d ∉ K, agreeing on counts at ∅ and [−e,a] + [−e,d], has a class with a private cycle.
- **Open:** a global bound on the number of links.

### Contribution I: ordinary execution

**Theorem E (T1 and T2, refined) [proof, §8.1].** For star bracketing, U = Cl(Ψ′ ⊎ Ψ) and S = Cl(Ψ′ ⊎ Ex(Ψ)):
- (a) (L1) ∧ (L2) ⇒ expansion is an entry-preserving map S → U, so E_S ⊆ E_U.
- (b) (Sep) ⇒ contraction lifts every union class, with exp∘con ≅ id, so E_U ⊆ E_S and |U_e| ≤ |S_e|.
- (c) All three ⇒ expansion is an entry-preserving surjection, U ≃_E S, and |S_e| ≥ |U_e|.
- (d) With (L1) ∧ (L2), expansion is injective iff (Rig^exact). CMP's (Rig) suffices, and holds when Ex(Ψ) is finite. (Sep) is not needed for injectivity.
- (e) So all four give U ≃_# S.
- No inverse bijection on classes is claimed without (Rig^exact).

**Corollary E.1 (diagnostic) [proof, §8.3].** E_U ∖ E_S ≠ ∅ ⇒ ¬(Sep), and E_S ∖ E_U ≠ ∅ ⇒ ¬(L1) ∨ ¬(L2).
- Per class: a union-only entry exhibits a competing port. A staged-only entry exhibits an (L1) failure at an exposed port, or an (L2) failure at a Ψ′ port.
- Counting adds witness symmetry, on the staged side only.
- This is a diagnostic, not a characterisation.

**T4 (irredundance) [counterexample, computed (CMP §1.5)].** Each of (Sep), (L1), (L2) fails alone in a row where U ≄_E S, and (Rig) fails alone in a row where U ≄_# S. This is not necessity.

**T5 (classification) [proof].** Corollary E.1, stated per class. Every failure exhibits competition, lost eligibility (instantiation, consumption, drop-out) or witness symmetry. It is not a causal claim.

**Theorem F (T6: public links) [proof, §8.4].** Let ℓ be a public link.
- Sealing without support is separated on sets (C0).
- For ℓ live, sealing with stubs, or with labels and support, is:
  - separated on counts, with no finiteness hypothesis (C1*);
  - separated on sets when ℓ is a bridge of some class (C1′), or lies on a cycle of an open class (C1″).
- **Open:** the case where every class containing ℓ is closed and has ℓ on a cycle. On sets, both outcomes occur: the identity wire is not separated, and the swap wire is [proof; computed].

**Theorem G (T9: Girard's explicit forms) [proof, CMP's EF1 and EF5].** The reconstruction is Ex(− ⊎ CA) followed by π_G, and the observable is the closed part Ex^cl.
- π_G Ex(X ⊎ CA) = Ex^cl(X).
- Star bracketing holds for Ex^cl under (Sep), and ≃_# under (Rig).
- This reconstructs TS I's closed normal form, not ES2022's Ex (N2 and N3 fail for it).

**Proposition H (an enriched analogue of ES2022 Lemma 3.17) [proof, §9.2].** Let Φ and Φ′ be objective, A and B disjoint op-closed selections, and Φ′ without B-rays. Then Ex_{A∪B}(hide_B(ι(Φ)) ⊎ ι(Φ′)) ≃_E Ex_{A∪B}(Φ ⊎ Φ′), with no hypothesis on Φ, and ≃_# under (Rig_pub(B, A∪B)).
- **Wording for the paper.**
  - This is an analogue in the enriched calculus. It shows that the compositionality law can be recovered by changing how execution is represented, not by strengthening its hypotheses.
  - It does not vindicate ES2022's Lemma 3.17 for plain execution, which still fails as printed. The library records #180, by instantiation, and #135's hand example, by drop-out.
- The library's theorem (H1′, H2) is the case in which labels and support are redundant (Prop. 9.3).
- The analogue's enriched Thm 3.18 is Theorem B(iii).
- `NoSelectedRay` cannot be dropped: competition, CMP's A*.

## Slips

Written at 2026-12-08T18:28Z, a time taken from date -u in the command that wrote this section.

**No rule of the brief was broken, to my knowledge.** None of the notes below is a rule break; I list them so that they can be checked.
- **Folders.** Every Bash command began with cd to the notes folder or to the paper-audit worktree. No command of mine ran in, or read, the user's checkout. The harness's own shell wrapper (its snapshot sourcing, its redirects and its starting directory) is not part of my commands.
- **Writes.** All writes went inside the notes folder, through literal absolute paths: redirects of script output, sed -i on note.md for this section, and the editor tool on note.md and the scripts. Python wrote __pycache__ inside the folder.
- **Python.** It ran only as python3 -I with an existing file, sometimes with arguments and behind timeout. TMPDIR was set to the folder's tmp for the spec_checks.py runs. No script in the folder uses tempfile.
- **Background runs.** I watched them with ps from the notes folder, read only, and read only their output files in the folder. I stopped the uncapped section C run (spec_checks.py C) with the harness's task-stop tool after about 40 minutes. Its output file, spec_checks_C.out, is empty, and spec_checks_C2.out supersedes it. I never read harness-saved outputs under tasks/ or tool-results/.
- **An early wc -l * in the notes folder exited with an error.** It only read files in the folder.
- **The worktree.** In paper-audit I used only git grep, git log and plain reads (sed -n). Nothing was written there.
- **No GitHub writes, no lake or lean, no agents.** #58 comment 7523996610 is in the folder as comment-7523996610.md.
