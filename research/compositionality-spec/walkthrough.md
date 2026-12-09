# Walkthrough: compositionality and information loss in stellar resolution

*For the paper's author. Agent WALK, 2026-12-08. Sources: the #58 records up to 7527128604 and the findings index at main 30a17c6e. Part 5 gives agent SPEC's answer on hiding, as checked by the coordinator (7527128604). *Update, 2026-12-08:* an adversarial check confirmed it (record 7529192664), with three corrections, which Part 5 now carries. *Update, 2026-12-09, agent WALK2:* the statements now follow the manuscript (`paper/compositionality` 397b07fd), and the status labels follow main at aece8687, after the scope freeze (record 7554687492). §2.12 and §5.11 map the arguments to the Lean proofs.*

## How to use this

- **Five sittings,** one for each part. Each part has the definitions it needs, a worked example done by hand (Part 5 has two), the argument in numbered steps, and two or three exercises ("Check yourself"). The answers are at the end.
- **Steps** marked (M) carry the mathematics. Steps marked (B) are bookkeeping: the formal proof must do them, but they hide no idea.
- **The aim:** after the five sittings you can state the definitions from memory, run each worked example by hand, and rebuild the arguments of Parts 2 and 5 and the mechanisms of Parts 3 and 4 without the Lean code.

**Status labels.** Every claim carries one.
- [Lean `name`]: a declaration on main at aece8687, in the namespace TranscendentalSyntax.SourceStellar; Calibration and Experiments are libraries, not namespaces. A CamelCase `Prop` is a target, a statement; the label cites the theorem that proves it, named `…_holds` or in lower case. Where Lean proves a reading of the claim, or adds a hypothesis, the label says so.
- Theorem `thm:surjection` and the like are the manuscript's labels.
- [hand, checked by the coordinator (record)] and [hand, reported (agent, record)]: a hand result whose check by the coordinator is recorded, or one that is only reported. "(WALK, here)" marks the few small arguments that are mine.
- [hand, SPEC; checked by the coordinator (7527128604)]: agent SPEC's proof, with the coordinator's check. Items that the check lists as not checked are [hand, reported (SPEC, 7527128604)].
- [conjecture].
- [standard]: textbook mathematics, such as most general unifiers, centres of trees and Burnside's lemma.
- (stellar.py: Pn.m): a bounded computation by `walk_checks.py`, with its output in `walk_checks.out`, both in this folder. Every computed claim carries one.
- (spec_lib.py: Sn): a bounded computation by `walk_spec_checks.py`, with its output in `walk_spec_checks.out`. It uses SPEC's enriched calculus, spec_lib.py, unchanged.

**Quotations and records.**
- Quotations come from ES2022 (arXiv 2207.08465v1) and the thesis (HAL tel-04179276v2), with printed page numbers, through the text dumps es2022.txt and eng-thesis-v2.txt.
- The dumps drop sub- and superscripts, and the thesis dump prints ⊎ as `]`. I restored both in every quotation: for instance, the thesis dump's "Ex{c} (Φ)]Φ′" is written Ex_{c}(Φ) ⊎ Φ′ below.
- Records are #58 comments, cited by number:
  - 7522064441: agent PSR's source audit;
  - 7523996610: agent CMP's note, with the coordinator's check;
  - 7524947836, 7525354140 and 7526177933: the user's decisions and the corrections;
  - 7527128604: agent SPEC's specification of enriched execution and the algebra of hiding, with the coordinator's check. SPEC's full note is note.md in this folder.
- "The user's first review" is the review whose decisions 7524947836 records.

---

## Part 1. Why ordinary stellar execution fails to compose

### 1.1 Definitions

**Rays, stars, constellations.**
- A *ray* is a first-order term. A *coloured* ray carries a colour, a function symbol with a polarity such as +c or −c, and `op` swaps the polarity.
- **The objective fragment (a reconstruction choice).** Every ray is either uncoloured, which we call *neutral* (d, e, a, …), or of the form ±c(t1, …, tn): the colour at the head, the arguments uncoloured.
  - ES2022 works there: "only rays with colours as prefix will be used, hence rays c(t1, ..., tn) such that c ∈ C and the terms ti are uncoloured" (p. 9).
  - But its definitions allow internal colours, and the thesis "choose[s] to omit the case of subjective constellations" (§64.1, p. 300). The repository restricts every definition to the fragment.
- A *star* is a finite indexed family of rays, written [r1, …, rn]. Its variables are bound to it.
- A *constellation* is a countable indexed family of stars, in which a star may occur several times, written as a sum φ1 + … + φn. Φ ⊎ Φ′ (disjoint union) puts two constellations side by side.

**Duality.**
- ES2022 Def 2.11 (p. 11): "Two rays r and r′ are dual w.r.t. a set of colours A ⊆ C, written r ⋈_A r′, when both have at least one colour c ∈ A and {r =? op(r′)} has a solution."
- In the fragment, this means: the same colour name, opposite polarities, and arguments that unify once the two rays are renamed apart. The repository writes **Dual(r, s)**.
- Dual is always evaluated on the rays of the constellation, renamed apart: it is decided at *template level*. Dual is symmetric, and no objective ray is Dual to itself [Lean `not_dual_self`].
- **Selections closed under `op` (a reconstruction choice).** The set A is the selection. The repository takes A closed under `op`, a set of colour names; in this walkthrough A is every colour unless stated.
  - Def 2.11 also admits signed selections, such as {+a} and {−a}. Under those, #175 refutes Thm 3.18, and closing selections under `op` excludes it (findings I.2).

**Diagrams.**
- ES2022 Def 2.16 (pp. 12–13): a diagram is "a graph homomorphism δ : G_δ → D[Φ; A] from a non-empty finite connected multigraph G_δ" into the dependency graph, which has an edge for each Dual pair of rays.
- A vertex of a diagram is an occurrence of a star. A *port* is a pair (vertex, position of a ray in its star). An edge, or *link*, joins two ports whose rays are Dual.
- **Ray-injective diagrams (a reconstruction choice).** ES2022 also asks for "a ray linking graph which is a simple graph". Read literally, each of the three possible readings of that clause contradicts the paper's own examples [hand, reported (PSR, 7522064441)]. The repository instead follows ES2020's "ray injective" diagrams: each port is used by at most one edge.
  - Cycles, parallel edges and self-loops (two different ports of one vertex) are allowed.
- A port used by no edge is *free*. A port is *linkable* in a constellation when its ray is Dual to some ray of that constellation.

**Correctness and actualisation.**
- Each edge gives an equation between its two rays, after the variables of each vertex are renamed apart (Def 2.21). δ is *correct* when these equations have a solution (Def 2.23).
- The *actualisation* ⇓δ is the star of δ's free rays under the solution. The repository uses the principal (most general) solution. Principal unifiers exist for every signature (findings I.17), and the libraries take them as a hypothesis, `hMGU`.

**Saturation.**
- ES2022 Def 2.19 (p. 13) orders diagrams by extension. δ ⊑ δ′ when δ′ extends δ "with further links and possibly repetitions of stars" (Fig. 13), and "A maximal A-diagram w.r.t. ⊑ is called saturated".
- For ray-injective diagrams, maximality is equivalent to this: **no free port is linkable in the ambient constellation** [Lean `rayInjectiveSaturated_iff_freePort_not_linkable`]. This is the form used throughout.

**Classes, entries, execution.**
- A *class* is an isomorphism class of correct saturated diagrams. Isomorphisms preserve star labels and port positions (Part 3).
- Ex(Φ) has one *entry* per class: its actualisation, a star up to renaming and reordering.
- Ex(Φ) is again a constellation, with one star per class: the class's free rays under its principal solution, renamed apart [Lean `rayInjectiveExecutionRaw`].
- **Two readings:**
  - ≃_E: the same *set* of entries. ES2022 Def 2.27 (p. 17) writes a set: "Ex_A(Φ) := ⇓ CSatDiags_A(Φ), where ⇓ CSatDiags_A(Φ) := {⇓ δ | δ ∈ CSatDiags_A(Φ)}".
  - ≃_#: the same entries with the same multiplicities, i.e. counting classes. This is the thesis's count (§52.3, p. 259): "we would like ϕ to appear in AEx(Φ) to keep the quantitative information that two different diagrams produced ϕ".

**The two sides.**
- Ψ (psi) is executed first, and Ψ′ (psi prime) is the rest.
- **The union:** U := Ex(Ψ′ ⊎ Ψ). **The staged side:** S := Ex(Ψ′ ⊎ Ex(Ψ)). E_U and E_S are their sets of entries.
- For a triple (Φ1, Φ2, Φ3), associativity compares two staged sides: Ψ = Φ2 ⊎ Φ3 with Ψ′ = Φ1, and Ψ = Φ1 ⊎ Φ2 with Ψ′ = Φ3.
- **Template and exposed value.** Let κ (kappa) be a class of Ψ and u_κ its principal solution. At a free port of κ, the ray of Ψ there is the port's *template* r. The ray that Ex(Ψ) actually contains there is its *exposed value* u_κ(r).

### 1.2 What composition needs, and how the sources prove it

**ES2022 Lemma 3.17 (p. 28):** "Let Φ and Φ′ be constellations and A, B ⊆ C be sets of colours such that Φ ⋒_{A∪B} Φ′ = ∅. We have Ex_{A∪B}(Ex_B(Φ) ⊎ Φ′) = Ex_{A∪B}(Φ ⊎ Φ′)."
- With A = B = every colour, it says S = U with Ψ = Φ and Ψ′ = Φ′. Lemma 5.2's proof (p. 45) uses exactly that form.
- Thm 5.20 (associativity, p. 50) applies the same reasoning to both bracketings of a triple.

**The proof is a correspondence between diagrams.**
- One direction: "We can perform a “blow-up” … on Ex_B(Φ) by replacing the stars φ^B_k by their corresponding diagram δ^B_k. In some sense, we reversed the execution" (p. 28).
- The other: "we can contract first the stars coming from Φ using colours in B" (p. 29).
- I call these **expansion** and **contraction**. The rest of this walkthrough is about when each works.

### 1.3 The one fact behind every failure

Saturation is maximality *relative to the ambient constellation*: whether a free port may stay free depends on which templates surround it. Executing Ψ first changes what surrounds the rest, in three ways.
1. **Competition.** Ψ's internal links are spent, so a context ray that could have taken the same partner finds it taken. When that leaves the context ray with no partner, the manuscript calls it *consumption*, a kind of lost eligibility (§1.9).
2. **Drop-out.** Stars of Ψ that lie in no class disappear, and their templates go with them.
3. **Instantiation.** Exposed rays are instances of their templates, and an instance is Dual to fewer rays.

So a diagram can be saturated on one side and not on the other, and then the two sides differ.

### 1.4 Worked example: #290's pair (instantiation)

**The data.** Ψ = [−c(X), +e(X)] + [+c(a)] and Ψ′ = [−e(b)] + [d], with a and b constants and d neutral.

**Step 1: Ex(Ψ).**
- Inside Ψ, −c(X) is Dual to +c(a): c(X′) = c(a) is solvable. +e(X) has no partner in Ψ.
- So a saturated diagram over Ψ must link every c-port and leaves +e(X) free. Each star has one c-port, so a connected diagram has exactly two vertices:

| vertex | star | link | equation |
|---|---|---|---|
| v0 | [−c(X), +e(X)] | v0's −c(X) to v1's +c(a) | c(X_v0) = c(a), so X_v0 := a |
| v1 | [+c(a)] | | |

- The free port is v0's +e(X). Its template is +e(X), and its exposed value is +e(a). So **Ex(Ψ) = {[+e(a)]}**.

**Step 2: the staged side.**
- Ψ′ ⊎ Ex(Ψ) = [−e(b)] + [d] + [+e(a)].
- −e(b) and +e(a) are not Dual: e(b) = e(a) fails, since b ≠ a. Nothing links, and each star is a saturated class alone.
- **S = {[−e(b)], [d], [+e(a)]}.**

**Step 3: the union.**
- Ψ′ ⊎ Ψ = [−e(b)] + [d] + [−c(X), +e(X)] + [+c(a)]. Now +e(X) is Dual to −e(b): e(X′) = e(b) is solvable.
- A saturated diagram containing [−c(X), +e(X)] must link both its ports. Its equations are c(X) = c(a), which gives X := a, and e(X) = e(b), which then needs a = b. It is not correct.
- [+c(a)] alone and [−e(b)] alone each have a linkable free port. [d] has no coloured ray and is a class alone.
- **U = {[d]}.**

**Step 4: compare.** E_S ∖ E_U = {[+e(a)], [−e(b)]} (stellar.py: P1.4).

**What happened.** One ray played two roles.
- As a template, +e(X) makes −e(b) linkable and must itself be linked.
- As a value, after X := a, it no longer matches −e(b).
- Ex(Ψ) keeps only the value. So two things are lost:
  - the exposed ray loses its obligation: it may now stay free. In Part 2 this is a failure of (L1);
  - the context ray −e(b) loses its only partner: a failure of (L2).
- No ray here has two partners, so there is no competition.

**Status.** The computation: [hand, checked by the coordinator (7523996610)] (stellar.py: P1.4). Lean proves the failure in adjunction form: Cor 5.22 fails for ⊥1 with Φf = [−c(X), +e(X)], Φa = [+c(a)] and R = [−e(b)] + [d] [Lean `LocatedBehavioursExamples.adjunction_fails`].

### 1.5 Competition: W1 and #194

**W1, the competition witness** (the manuscript's Example `ex:competition`(2)). Ψ = [+c, d] + [−c] and Ψ′ = [−c, e] + [+c], with d and e neutral.
- **Ex(Ψ) = {[d]}.** The one class is [+c, d] linked to [−c].
- **S = Ex([−c, e] + [+c] + [d]) = {[d], [e]}.**
- **U = {[], [d], [e], [d, e]}.** Every star has one c-port, so every class is one edge from a +c star to a −c star:

| link | entry | staged counterpart? |
|---|---|---|
| Ψ's [+c, d] to Ψ's [−c] | [d] | yes |
| Ψ′'s [+c] to Ψ′'s [−c, e] | [e] | yes |
| Ψ's [+c, d] to Ψ′'s [−c, e] | [d, e] | no |
| Ψ′'s [+c] to Ψ's [−c] | [] | no |

- **The last two rows** take a ray of Ψ that has a partner inside Ψ and link it to the context instead. Executing Ψ first commits Ψ's +c to Ψ's −c, while the union keeps every alternative. Execution forgets that these ports were contestable.
- **Status:** [hand, checked by the coordinator (7523996610)] (stellar.py: P1.2). That [] is an entry of U and not of S, with (L1) and (L2) holding: [Lean `StagedExecutionWitnesses.separationIrredundant_holds`], row 2 of Table `tab:irredundance`.

**#194, competition with consumption.** Ψ = [+c] + [−c] and Ψ′ = [−c].
- U = {[] ×2} and S = {[], [−c]}.
- The context's −c needed Ψ's +c, which Ψ spent.
- **Status:** [Lean `SharedRayCounterexample.lemma3_17_fails`] (stellar.py: P1.1).

**The sources saw this mechanism.**
- ES2022 p. 27: "The problem is that stars from two disjoint constellations can alter a same variable and a partial execution will erase some potential connexions which were present."
- Thesis §64.1 (p. 300): "stars from two distinct constellations want to access the same ray and an execution of a constellation may erase some potential connections which were present and required by another constellation. This problem is reminiscent of the idea of mutual exclusion".

### 1.6 Drop-out: K and triple B

**K = [−c, +c, +c, +e], #291's stuck star.**
- No ray-injective saturated diagram contains K [Lean `StuckStarCounterexample.K_stuck`, when only copies of K have c-rays].
- The reason: K's own −c and +c are Dual, so every c-port must be linked. But n copies of K have 2n ports +c and only n ports −c, and each link pairs a + with a −.

**Ψ = K and Ψ′ = [−e].**
- Ex(K) = ∅, so S = Ex([−e]) = {[−e]}.
- In the union, −e is linkable to K's +e, so [−e] alone is not saturated, and every diagram containing −e contains K. So U = ∅ (stellar.py: P1.3).
- K obliged the context's −e and then vanished; the obligation vanished with it.
- No ray is competed for: K's +e has no partner inside Ψ.

**Triple B = ([−e], K, G), with G = [+b, +b′].** In the bracketing with Ψ = K + G, S = {[−e], [+b, +b′]} and U = {[+b, +b′]}.
- The two bracketings differ [Lean `AssociativityWithoutSharingCounterexample.stuckNotAssoc_holds`].
- That U is as stated: [hand, checked by the coordinator (7523996610)] (stellar.py: P1.3).

### 1.7 Counting adds a fourth mechanism

**A′ = ([−c] + [+c], [+c] + [−c], ∅).** With Ψ = [+c] + [−c] and Ψ′ = [−c] + [+c]:
- E_U = E_S = {[]}, but U has 4 classes and S has 2 [Lean `AssociativityWithoutSharingCounterexample.competitionClassesNotAssoc_holds`] (stellar.py: P1.5).
- Competition here changes only the count.

A different mechanism, **witness symmetry**, changes counts even when nothing is competed for. That is Part 3.

### 1.8 Why the printed premises do not exclude these

- **ES2022's premise (Def 3.15) restricts shared variables.** A ground constellation shares none, so #194 and #282 meet it and still fail [Lean `SharedRayCounterexample.lemma3_17_fails`, `AssociativityCounterexample.associativity_fails`].
- **The thesis's premise (§64.7) restricts shared rays,** by reachability in an interaction map.
  - Read with walks, a two-party premise forbids all interaction between the parties [hand, reported (PSR, 7522064441), Fact G1].
  - A three-party premise holds whenever one party is inert, as Φ3 is in triple B (Fact G2). That it holds on #582's triples is [hand, checked by the coordinator (7522064441)].
- **Neither source diagnoses** drop-out, instantiation or multiplicities (PSR, 7522064441).

**The printed statements, and the mechanism of each witness.** Each failure below is a Lean theorem on main (findings I.2–I.4, I.19). The manuscript's Table `tab:audit` names them, and has more rows and witnesses: thesis Lemma 64.9 and Thm 64.10, ES2022 Lemma 5.12, and consumption triples under Thms 5.20 and 5.21 and Cor 5.22.

| Statement | Witness | Mechanism |
|---|---|---|
| ES2022 Lemma 3.17 (p. 28) | #194; #180; #192 | competition with consumption; instantiation at Φ′ = ∅; witness symmetry |
| ES2022 Thm 3.18 (p. 29) | #180; #192 | instantiation; witness symmetry |
| ES2022 Thm 5.20 (p. 50) | #282; #582's B | competition with consumption; drop-out |
| ES2022 Cor 5.22 (p. 51) | #290 | instantiation, with no competition |
| thesis §69.43 (p. 330) | #582's A, A′ and B | competition; counting; drop-out |
| ES2022 Lemma 5.2 (p. 45) | #194 and #278's pair, for ⊥^R on sets; K + [d] against [−e] | competition; drop-out, on sets and counting classes |
| ES2022 Thm 5.21 (p. 50); thesis §69.44 (p. 331) | ([−e], K, G), ([−e], K, [d]) and (W, K, ∅), each with an inert third party | drop-out |
| thesis §69.46 (p. 331) | #194's and #278's stars, with no link between Φa and Φb | competition; for #278's, also the covers of a 2-cycle |

#588 added the last three rows [Lean `TrefoilCounterexample.lemma5_2_roots_fails_holds`, `TrefoilCounterexample.lemma5_2_oneClasses_fails_holds`, `TrefoilCounterexample.lemma5_2_dropOut_sets`, `TrefoilCounterexample.trefoil_one_fails_holds`, `TrefoilCounterexample.trefoil_roots_fails_holds`, `TrefoilCounterexample.trefoil_fin_fails_holds`, `TrefoilCounterexample.adjunction69_46_fails_holds`]. Here G = [+b, +b′] and W = [+b, −b, −e]. Lean reads §69.46's premise through a surrogate, no link between Φa and Φb, because §64.7 is not formalised.

### 1.9 Summary: what execution discards

| Ex(Ψ) discards | Mechanism | Excluded by (Part 2) |
|---|---|---|
| which ports of Ψ a context could contest | competition | (Sep) |
| which templates were present, and what they obliged | lost eligibility: consumption, drop-out, instantiation | (L1) and (L2) |
| the symmetries of a class's boundary | witness symmetry (counts only) | (Rig) |

The user's first review puts the same table at the centre of the paper.

### Check yourself 1

1. For #194, Ψ = [+c] + [−c] and Ψ′ = [−c]: compute U and S class by class, and say which way of losing information is at work.
2. Why does ES2022's premise Φ ⋒_A Φ′ = ∅ hold for #194, while the thesis's shared-ray premise does not?
3. In #290's pair, extend the Ψ-class of Step 1 by one star of the union, and show that no extension is a correct saturated diagram. What does this say about [+e(a)]?

---

## Part 2. Why the three conditions of T1 suffice

### 2.1 Definitions

- **Blocks.** Take a diagram over Ψ′ ⊎ Ψ. A *Ψ-vertex* is one labelled by a star of Ψ, and a *Ψ-edge* joins two Ψ-vertices. The *blocks* are the connected components of the Ψ-vertices under Ψ-edges; a Ψ-vertex with no Ψ-edge is a block alone. An edge between a Ψ′-vertex and a Ψ-vertex is a *cross edge*.
- **Representatives.** For each class κ of Ψ, fix once and for all a representative diagram D_κ. Ex(Ψ) has one star for κ, whose rays correspond to the free ports of D_κ.
- **The three conditions of T1** (Definition `def:conditions`; record 7523996610 §1.1), each a Lean definition:
  - **(Sep)** No ray of Ψ is Dual both to a ray of Ψ and to a ray of Ψ′ (`RawConstellation.SeparatedFrom`).
  - **(L1)** For every class κ of Ψ and every free port of κ with template r: if r is Dual to some ray of Ψ′, then u_κ(r) is Dual to some ray of Ψ′ (`RawConstellation.ExposedLinkable`).
  - **(L2)** If a ray s of Ψ′ is Dual to no ray of Ψ′ but to some ray of Ψ, then some exposed value of Ex(Ψ) is Dual to s (`RawConstellation.PartnersSurvive`).
- **For counting:** **(Rig)** Every class of Ψ that occurs in a staged class has only automorphisms that fix each of its free ports (`RawConstellation.Rigid`).

Read the conditions as the three ways of §1.3: (Sep) forbids competition, (L1) protects the obligations of exposed rays, and (L2) protects the partners of context rays.

### 2.2 Three facts

- **(F1) Duality descends from instances** (Fact `fact:F1`). For coloured rays r and s and substitutions μ and ν: if μ(r) is Dual to ν(s), then r is Dual to s [Lean `SourceDualDescent.dual_of_subst`]. In particular, if u(r) is Dual to s, so is r.
  - The proof, (M): a common instance of μ(r) and op(ν(s)) is a common instance of r and op(s).
  - The converse fails: +e(X) is Dual to −e(b), but +e(a) is not.
- **(F2) Staged unification** (Fact `fact:F2`). Let u be a principal solution of a problem P, and E further equations:
  - (a) every solution of P ∪ E is θ∘u, for some solution θ of u(E) [Lean `ScopedEquation.PrincipalFamilySolution.factor_substAcross`, `DiagramOver.PrincipalProblemSolution.actualisation_factor`];
  - (b) if v is a principal solution of u(E), then v∘u is a principal solution of P ∪ E [standard; the manuscript proves it by hand from (a)].
- **(F2′) Two exposed values are never Dual** (Corollary `cor:exposed`, "Exposed values never link") [hand, checked by the coordinator (7523996610)].
  - The proof, (M): if u_κ(r) were Dual to u_λ(r′), then r would be Dual to r′, by (F1). But r is a free port's template in a saturated class of Ψ, so r is Dual to no ray of Ψ.
  - The thesis's idempotence of execution, §49.55 (p. 246), rests on the same observation.
- **(F3) Covers.** A correct saturated diagram with an edge on a cycle has correct saturated covers of every degree, pairwise non-isomorphic [Lean `RawConstellation.not_finiteClasses_of_onCycle`]. So if Ex(X) has finitely many classes, every class of X is a tree. Part 3 explains it.

### 2.3 Worked example: the repaired pair

**The data.** #290's pair with +e(X) replaced by +e(Y): Ψ = [−c(X), +e(Y)] + [+c(a)] and Ψ′ = [−e(b)] + [d].

**The conditions.**
- **(Sep)** holds: −c(X) and +c(a) have partners only in Ψ, and +e(Y) only in Ψ′.
- **Ex(Ψ):** one class κ, the c-link, with u_κ = {X := a}. The free port +e(Y) is untouched, so its exposed value is +e(Y), renamed apart as +e(Y′).
- **(L1)** holds: the template +e(Y) and the value +e(Y′) are both Dual to −e(b).
- **(L2)** holds: −e(b) has no partner in Ψ′, has the partner +e(Y) in Ψ, and the exposed value +e(Y′) is Dual to it.

**The staged class.** [−e(b)] is linked to [+e(Y′)]. The equation e(Y′) = e(b) gives Y′ := b. Entry: [].

**Its expansion.** Replace the vertex [+e(Y′)] by a copy of D_κ, and move the cross edge to the port +e(Y):

| vertex | star | links |
|---|---|---|
| v0 | [−e(b)] | v0's −e(b) to v1's +e(Y) |
| v1 | [−c(X), +e(Y)] | v1's −c(X) to v2's +c(a) |
| v2 | [+c(a)] | |

- The equations are c(X) = c(a) and e(Y) = e(b), so X := a and Y := b. Entry: [].
- **(F2) at work:** the principal solution is {X := a} for the block, followed by {Y := b} for the moved equation.

**Contraction.** Contracting the block {v1, v2} gives back the staged class.

**Result.** U = S = {[], [d]}, also on counts (stellar.py: P2.1). The block is a two-vertex tree, so (Rig) holds.

**Contrast with #290.** There, X occurs in −c(X), which Ψ links internally, and in +e(X), which faces Ψ′. The internal link then instantiates the ray the context needs. Here Y occurs only in +e(Y). §2.10 makes this a condition, (H1-br).

### 2.4 The expansion lift, under (L1) and (L2) (Lemma `lem:expansion`)

Let ε (epsilon) be a correct saturated diagram over Ψ′ ⊎ Ex(Ψ).

- **E1 (B).** No edge of ε joins two Ex(Ψ)-vertices, by (F2′). So every edge of ε is Ψ′–Ψ′, or a cross edge Ψ′–Ex(Ψ).
- **E2 (B).** Build δ (delta):
  - replace each Ex(Ψ)-vertex, labelled by κ's star, with a fresh copy of D_κ;
  - move each cross edge from the port with value u_κ(r) to the copy's free port with template r.
- **E3 (M).** δ is a diagram over Ψ′ ⊎ Ψ. A moved edge joined u_κ(r) to a Dual s, so r is Dual to s by (F1). Connectedness and ray-injectivity are (B).
- **E4 (M).** δ is correct, with ε's entry.
  - Let θ be ε's principal solution, and use θ∘u_κ on each copy.
  - Each copy's own equations hold, because u_κ solves them. Each moved equation r = s holds, because θ solves u_κ(r) = s.
  - By (F2)(b), this solution is principal, and δ's free rays under it are ε's free rays under θ.
- **E5 (M).** δ is saturated. Its free ports are of two kinds:
  - **A free port of a copy, with template r.** r is Dual to no ray of Ψ, because D_κ is saturated over Ψ. Suppose r were Dual to a ray of Ψ′. Then by (L1), u_κ(r) would be too, so the port of ε with value u_κ(r), which is free in ε, would be linkable. That contradicts the saturation of ε.
  - **A free Ψ′ port, with ray s.** In ε, s is unlinkable: Dual to no ray of Ψ′ and to no exposed value. Suppose s were Dual to a ray of Ψ. Then (L2) would give an exposed value Dual to s: a contradiction.
- **E6 (B).** Expansion is well defined on classes. An isomorphism ε ≅ ε′ preserves labels, so it sends each Ex(Ψ)-vertex to one with the same label; send the copy of D_κ identically onto the copy of D_κ.

So expansion induces a map **q** from staged classes to union classes that keeps entries. (Sep) is not used.

**Status.** The construction: [hand, checked by the coordinator (7523996610)]. That it needs only (L1) and (L2): first reported by the coordinator (7525354140), now [hand, SPEC; checked by the coordinator (7527128604)]. The lift: [Lean `stagedExpansionLift_holds`]. q on classes, well defined (E6): [Lean `stagedExpansionClass`, `stagedExpansionClass_eq`].

### 2.5 The contraction lift, under (Sep) (Lemma `lem:contraction`)

Let δ be a correct saturated diagram over Ψ′ ⊎ Ψ.

- **C1 (M). Each block B is a correct saturated diagram over Ψ.** This is the only use of (Sep).
  - (B) B is connected by definition, ray-injective as part of δ, and correct, since its equations are some of δ's.
  - (M) B is saturated over Ψ. Take a free port of B. Either it is free in δ, hence unlinkable in Ψ′ ⊎ Ψ and in particular in Ψ. Or it ends a cross edge, and then its template r is Dual to a ray of Ψ′, so by (Sep) to no ray of Ψ. (An edge to another Ψ-vertex would put that vertex in B.)
  - So B represents a class κ_B, and Ex(Ψ) has a star for it.
- **C2 (B).** Build ε:
  - choose an isomorphism from B onto D_{κ_B};
  - replace B by one vertex labelled with κ_B's star;
  - reattach each cross edge, from template r, at the port with value u(r).
- **C3 (M). Each reattached edge, from u(r) to s, is Dual.**
  - δ's principal solution ψ (psi), restricted to B, solves B's equations. By (F2)(a), it factors as θ_B∘u.
  - Then θ_B(u(r)) = ψ(r), which the cross equation makes equal to ψ(s). So u(r) and op(s) have a common instance.
  - Turning correctness into Dual uses that the rays are objective (7526177933).
- **C4 (M).** ε is correct, with δ's entry: the same factorisation, and (F2)(b) for principality.
- **C5 (M). ε is saturated.**
  - A free Ψ′ port s is unlinkable in Ψ′ ⊎ Ψ. If s were Dual to an exposed value u(r), then by (F1) it would be Dual to the ray r of Ψ.
  - A free port of a contracted vertex, with value u(r), has its template r free in δ, so r is unlinkable in Ψ′ ⊎ Ψ. So u(r) is Dual to no ray of Ψ′, by (F1), and to no exposed value, by (F2′).
- **C6 (M).** Expanding the contraction of δ gives back δ up to isomorphism. Each block is replaced by a copy of its representative, isomorphic to it by the isomorphism chosen in C2, and the cross edges return to the corresponding ports.
- **C7 (M). Contraction is injective on classes, whatever isomorphisms C2 chooses.**
  - Expansion, as a construction, needs no hypothesis, and isomorphic staged diagrams have isomorphic expansions: E6 does not use saturation.
  - So if con(δ1) ≅ con(δ2), where con is contraction, then δ1 ≅ exp(con(δ1)) ≅ exp(con(δ2)) ≅ δ2, by C6.
  - Choosing one contraction for each union class therefore gives an injection from U_e into S_e, where U_e and S_e are the classes with entry e. **Under (Sep) alone, |U_e| ≤ |S_e|** for every entry e.

**Status.**
- C1–C5: [hand, checked by the coordinator (7523996610)].
- That they need only (Sep), C6 and C7: [hand, SPEC; checked by the coordinator (7527128604)]. The coordinator had first reported the first two (7525354140, 7524947836).
- The lift: [Lean `stagedContractionLift_holds`]. C6: [Lean `stagedRoundTrip_holds`]. C7: [Lean `stagedContractionClassInjective_holds`; per entry, `stagedContractionInjectivePerEntry_holds`].

### 2.6 The surjection, and T1

**Theorem (T1; the manuscript's Theorem `thm:surjection`, "Expansion is a surjection").** Under (Sep), (L1) and (L2), q is an entry-preserving map from the staged classes *onto* the union classes. Onto is C6. If (Rig) holds as well, q is a bijection (§2.8).

**Corollary `cor:surjection`.** Under (Sep), (L1) and (L2): (1) U ≃_E S; (2) |S_e| ≥ |U_e| for every entry e, as cardinals, finite or countably infinite; (3) under (Rig), U ≃_# S.

**The split, condition by condition** (SPEC's Theorem E):

| Conditions | What holds | Why |
|---|---|---|
| (L1) and (L2) | q is defined, so E_S ⊆ E_U | §2.4 |
| (Sep) | every union class contracts, so E_U ⊆ E_S, and \|U_e\| ≤ \|S_e\| | C1–C7 |
| all three | E_S = E_U, and q is onto | C6 |

**Scope.** No finiteness and no locatedness are assumed. The setting is the objective fragment, one selection closed under `op`, ray-injective diagrams, ES2022's correctness, and saturation as maximality.

The user's decision (7525354140) makes q, not the equality of entry sets, the principal theorem of the conditions part. That decision obtains |S_e| ≥ |U_e| from q, "using choice for infinite fibres". C7 gives the injection directly, and with countably many classes no choice principle is needed (SPEC's Theorem 8.1).

**Status.**
- The equality of entry sets (A1): [hand, checked by the coordinator (7523996610)].
- The map form, the split and |U_e| ≤ |S_e| under (Sep) alone: [hand, SPEC; checked by the coordinator (7527128604)]. The coordinator had first reported the map form (7524947836, 7525354140).
- T1: [Lean `stagedExpansionClassSurjective_holds`]; with (Rig), the bijection [Lean `stagedExpansionBijective_holds`]. Corollary `cor:surjection`: (1) [Lean `stagedEntriesAgree_holds`]; (2), read as a surjection S_e → U_e [Lean `stagedExpansionSurjectivePerEntry_holds`]; (3), read as a bijection S_e → U_e [Lean `stagedExpansionBijectivePerEntry_holds`]. Lean has no cardinals.

### 2.7 Why the expansion, not the contraction, is canonical

- **Expansion needs no choice** beyond the fixed representatives. The label of an Ex(Ψ)-vertex names the class, and the port names the template. Isomorphic staged diagrams have isomorphic expansions (E6), so expansion is a function on classes.
- **Contraction needs a choice for each block:** an isomorphism onto the representative, which decides at which port of the contracted star each cross edge lands.
  - If a block has an automorphism that moves its free ports, two choices can give non-isomorphic staged diagrams (Part 3).
  - So contraction is a function on classes only under (Rig). Without it, contraction picks one preimage under q. Whatever it picks, it never identifies two union classes (C7). It can fail to be well defined, but never to be injective.
- **Hence the form of T1:** a map from staged classes to union classes, proved onto by contraction. CMP's "the two constructions are mutually inverse up to isomorphism" overstated A1; this is correction 1 of record 7524947836.
- **The sources' proofs claim both inverses:**
  - ES2022 p. 29: "It is obvious that ϕ(ϕ^{−1}(δ)) = δ and ϕ^{−1}(ϕ(δ)) = δ because ϕ is defined from the diagrams from which the stars of a normal form come from (star expansion), which is exactly the reverse operation of contracting stars by fusion."
  - The thesis, p. 303: "Actualising then expanding or the converse is equivalent to the identity homomorphism … by design."
  - Expanding after contracting gives the identity under (Sep): that is C6. Contracting after expanding gives back the staged class only when every reattachment is isomorphic to the original (§2.8). Part 3 shows how that fails.

### 2.8 Injectivity: reattachments, and (Rig) (A2, T2)

Assume (L1) and (L2), so that q is defined.

**Reattachments.** Let ε be a staged diagram. For each Ex(Ψ)-vertex v of ε, pick an automorphism α_v (alpha) of the representative D_κ of its class. The *reattachment* ε^α moves each cross edge at port k of v to port α_v(k).
- (M) ε^α is again correct and saturated, with ε's entry.
  - α_v keeps positions and labels, so the template at α_v(k) is the template at k.
  - The principal solution u_κ is invariant under α_v up to a renaming of variables, so the value there is a renaming of the value at k.
- (B) ε^α and ε have isomorphic expansions: apply α_v on each inserted copy.

**The fibre.** Suppose the expansions δ of ε and δ′ of ε′ are isomorphic, by φ (phi).
- **J1 (B).** The blocks of δ are exactly the inserted copies, by E1. This uses (F2′), not (Sep).
- **J2 (B).** φ preserves labels and edges, so it maps blocks onto blocks. A block B, a copy of D_κ, goes to a block B′, which is then also a copy of D_κ.
- **J3 (M).** Read through the two copies, φ restricted to B is an automorphism α_v of D_κ.
- **J4 (B).** So φ induces an isomorphism ε′ ≅ ε^α: send B's vertex to B′'s vertex, and each port k to port α_v(k).

So the fibre of q over the class of δ is the set of classes of the reattachments of ε, and it is finite, since a finite diagram has finitely many automorphisms (Proposition `prop:split`(2)). Hence, with or without (Sep): **q is injective if and only if every reattachment of every staged class is isomorphic to the original.** SPEC calls this (Rig^exact).

**(Rig) suffices.** If every automorphism of D_κ fixes the free ports of κ, then every α_v acts as the identity on ports, and ε^α = ε. Then, under all three conditions, q is a bijection and U ≃_# S.

(Rig) holds when Ex(Ψ) has *finitely many classes*, and also when Ex(Ψ′ ⊎ Ψ) has finitely many classes and (L1) and (L2) hold; finitely many entries are not enough (Proposition `prop:rig-finite`, Part 3) [Lean `stagedRigidOfFinite`, `stagedRigidOfUnionFinite`].

**Status.**
- The injectivity of q under (Rig): [hand, checked by the coordinator (7523996610)], as corrected in 7524947836; [Lean `stagedExpansionInjective_holds`, from (L1), (L2) and (Rig) alone; per entry, `stagedExpansionInjectivePerEntry_holds`].
- The criterion (Rig^exact), the fibres, and that (Sep) is not needed: [hand, SPEC; checked by the coordinator (7527128604)]. The fibres are not in Lean.

### 2.9 The directional diagnostic (Corollary `cor:inclusions`)

- **E_U ∖ E_S ≠ ∅ ⇒ ¬(Sep).** Under (Sep), contraction sends every union class to a staged class with the same entry, so E_U ⊆ E_S.
- **E_S ∖ E_U ≠ ∅ ⇒ ¬(L1) ∨ ¬(L2).** Under (L1) and (L2), expansion sends every staged class to a union class with the same entry, so E_S ⊆ E_U.

So competition can only add union entries, and lost eligibility can only add staged entries.

**Class by class.**
- **A union-only entry** is carried by a union class that does not contract. C1 fails there at a *competing port*: a block port attached to Ψ′ whose template also has a partner in Ψ.
- **A staged-only entry** is carried by a staged class whose expansion has a linkable free port: an exposed port whose template is Dual to a ray of Ψ′ but whose value is not, an (L1) failure; or a Ψ′ port Dual to a template of Ψ but to no exposed value and no ray of Ψ′, an (L2) failure by consumption, drop-out or instantiation.
- **On counts** (Proposition `prop:split`(3)), |U_e| > |S_e| needs a competing port, and |S_e| > |U_e| needs a staged class of that kind or witness symmetry: a block automorphism that moves an attached port.

**Status.**
- The two implications: first reported by the coordinator (7525354140), now [hand, SPEC; checked by the coordinator (7527128604)], with the class-by-class form. Lean proves the two inclusions, as the lifts; the corollary and Proposition `prop:split`(3) are not stated in Lean.
- The user decided that §4 of the paper states it, subject to the lifts, as "a diagnostic, not a complete characterisation" (7526177933).
- SPEC's 309 random star bracketings gave no prediction failure. But all of them were rigid, and none had (Sep) without (L1) and (L2) [computed, reported (SPEC, 7527128604)].

**The witnesses** (stellar.py: P1.1–P1.5):

| Witness | Failing conditions | E_U ∖ E_S | E_S ∖ E_U |
|---|---|---|---|
| W1 | (Sep) | {[], [d, e]} | ∅ |
| #290's pair | (L1), (L2) | ∅ | {[+e(a)], [−e(b)]} |
| K against [−e] | (L2) | ∅ | {[−e]} |
| #194 | (Sep), (L2) | ∅ | {[−c]} |
| A′ | (Sep) | ∅ | ∅ (the counts differ) |

The last two rows show that a failing condition need not show up as a difference.

### 2.10 Getting (L1) and (L2) from instances

- **(H2′)** Every star of Ψ with a ray Dual to a ray of Ψ′ lies in some class of Ψ (`RawConstellation.BoundaryNormalising`).
- **(Inst)** At every free port of every class, the exposed value is Dual to every ray of Ψ′ that its template is Dual to (`RawConstellation.InstancesKeepLinks`; Definition `def:inst`).

**Proposition 1.4** (the manuscript's Proposition `prop:instantiation`). (Sep), (H2′) and (Inst) give (L1) and (L2).
- (L1) follows at once from (Inst).
- For (L2), let s ∈ Ψ′ have no partner in Ψ′ and a partner r in Ψ, in a star S_r.
  - By (Sep), r has no partner in Ψ, so it is free in every class.
  - By (H2′), S_r lies in some class κ.
  - By (Inst), u_κ(r) is Dual to s.
- **Status:** [hand, checked by the coordinator (7523996610)]; [Lean `stagedConditionsOfInstances_holds`].

**Ground case.** For ground Ψ, u_κ(r) = r, so (Inst) holds trivially [Lean `groundInstancesKeepLinks_holds`].
- With F3 and the rigidity lemma, this recovers agent B14S's ground claim without its locatedness hypothesis (Corollary `cor:ground`): for ground Ψ, (Sep) and (H2′) give U ≃_E S, and U ≃_# S when Ex(Ψ) or Ex(Ψ′ ⊎ Ψ) has finitely many classes. So a ground triple whose two bracketings both satisfy (Sep) and (H2′), and whose union has finitely many classes, is associative up to presentation [hand, checked by the coordinator (7523996610)].

**A syntactic test for (Inst), (H1-br)** (Proposition `prop:hbr`: (H1-br) gives (Inst)). In no star of Ψ does a variable occur both in a ray Dual to a ray of Ψ′ and in a ray Dual to a ray of Ψ.
- Then the variables of a ray facing Ψ′ occur in no equation of any class, so u_κ fixes them.
- The repaired pair meets (H1-br); #290's pair does not.
- **Status:** [hand, checked by the coordinator (7523996610)].

### 2.11 What kind of result this is

- **Sufficient.**
- **Irredundant (T4; Proposition `prop:irredundance`):** none of (Sep), (L1) and (L2) can be dropped from U ≃_E S while the other two are kept, and (Rig) cannot be dropped from U ≃_# S. One witness fails each condition alone:
  - (Sep): W1;
  - (L1): #290's Ψ + [+e(b)] against [−e(b)] + [d], where S has [+e(a)] and U does not;
  - (L2): #290's Ψ against [−e(b)] + [−e(a)] + [d], where S has [−e(b)] and U does not;
  - (L2) by drop-out: K or B;
  - (Rig): Part 3's symmetric block (§3.4), row 7 of the manuscript's Table `tab:irredundance`.

  These are the note's table rows (stellar.py: P1.2, P2.2, P2.3) [hand, checked by the coordinator (7523996610)]. T1L's witnesses W1–W3 (7524947836) are, as I read them, the first three. The (Sep), (L1) and (L2) rows above are [Lean `StagedExecutionWitnesses.separationIrredundant_holds`, `StagedExecutionWitnesses.exposedLinkableIrredundant_holds`, `StagedExecutionWitnesses.partnersSurviveIrredundant_holds`]. For (Rig), Lean proves only that q is not injective [Lean `StagedExecutionWitnesses.rigidIrredundant_holds`]; the counts are by hand and computed. The other rows are in Lean as the associativity and adjunction failures of Part 1.
- **Not necessary.**
  - (H2′) is not needed: [−d, +d, +d, +c] + [+c] against [−c] (stellar.py: P2.5).
  - The two sides can agree by coincidence when a condition fails: A′ on sets, and Ψ = [−c, +c, +c, +e] against [−e, +q, +q, −q], where (L2) fails and both sides are empty (stellar.py: P2.4).
  - So T4 is irredundance, not necessity (7524947836).

**Relation to the library** [hand, reported (coordinator, 7524947836)]. The library's repaired Lemma 3.17 with a second constellation Φ′ [Lean `rayInjectiveExecutionEntries_expansion_disjointUnion`, module PartialExecutionUnion] holds on sets of entries when no ray of Φ′ has a colour of the first stage, under H1′ and H2, semantic separation and normalisation. It already gives star bracketing when Ψ's internal links and its cross links use different colours. T1 adds two things:
- star bracketing when one colour links both inside Ψ and across;
- semantic conditions in place of H1′ and H2.

SPEC adds that T1 and its counting form subsume #341's associativity for colour-separated linear pairs, with locatedness supplying (Inst) [hand, reported (SPEC, 7527128604)].

### 2.12 Map: T1 in Lean

This is for finding your way into the Lean proofs; the argument above does not need it. The modules are in the folder `TranscendentalSyntax`. Each module's docstring gives its plan, the hypotheses each lemma uses, and what it does not claim.
- Every theorem takes `hMGU`. None uses `OpClosed S`, which the targets carry.
- Lean has no cardinals: a count is an injection, surjection or bijection between the classes with one entry.
- "Objectivity" means that Ψ and Ψ′ are objective.

| Step | Module | Main theorems | Uses |
|---|---|---|---|
| Conditions and targets (§2.1) | `StagedExecution` | `RawConstellation.SeparatedFrom`, `RawConstellation.ExposedLinkable`, `RawConstellation.PartnersSurvive`; targets `StagedContractionLift`, `StagedExpansionLift`, `StagedEntriesAgree` | |
| Expansion lift, E1 to E5 (§2.4) | `StagedExecutionExpansion`; blocks as data in `BlockExpansion` | E1 `StagedExpansion.dependencyEdge_even`; `stagedExpansion_correct`, `rayInjectiveExecution_stagedExpansion`, `stagedExpansion_saturated`; the lift `stagedExpansionLift_holds` | (L1) and (L2), for saturation only |
| Contraction lift, C1 to C5 (§2.5) | `StagedExecutionContraction`; parts in `DiagramDecomposition` and `DiagramParts` | C1 `blockDiagram_saturated`; C3 `StagedContraction.contractionEdge_dual`; C4 `StagedContraction.contraction_correct`; C5 `StagedContraction.contraction_saturated`; the lift `stagedContractionLift_holds` | (Sep), for C1 only; objectivity, for C3 only |
| T1, E6, C6 and the surjection (§2.4 to §2.6) | `StagedExecutionClasses` | T1 `stagedEntriesAgree_holds`; E6 `stagedExpansionClass_eq`; C6 `stagedRoundTrip_holds`; `stagedExpansionClassSurjective_holds` | the lifts'; E6 none; C6 objectivity and (Sep), with (L1) and (L2) to define the expansion on classes; the surjection objectivity, (Sep), (L1), (L2) |
| C7 and Corollary `cor:surjection` (§2.5, §2.6) | `StagedExecutionCounts` | C7 `stagedContractionClassInjective_holds`; `stagedExpansionSurjectivePerEntry_holds`, `stagedExpansionBijectivePerEntry_holds` | C7 objectivity and (Sep); (2) objectivity, (Sep), (L1), (L2); (3) also (Rig) |
| J1 to J4: (Rig) suffices (§2.8) | `StagedExecutionClasses`, `StagedExecutionCounts` | `stagedExpansionInjective_holds`, `stagedExpansionInjectivePerEntry_holds` | (L1), (L2), (Rig); no (Sep), no objectivity |
| Instances (§2.10) | `StagedExecution` | `stagedConditionsOfInstances_holds`, `groundInstancesKeepLinks_holds` | (Sep), (H2′) and (Inst); the second, ground rays |
| Trees and finite cases (§3.2, Corollary `cor:finite`) | `StagedExecutionRigidity` | `stagedRigidOfTrees`, `stagedRigidOfFinite`, `stagedRigidOfUnionFinite`, `stagedExpansionBijectiveOfFinite` | trees; finitely many classes of Ψ; finitely many union classes, with (L1) and (L2); objectivity, (Sep), (L1), (L2) and either finiteness |

Not stated in Lean: reattachments and the exact fibres of Proposition `prop:split`(2), its (3), Corollary `cor:inclusions`, whose two inclusions are the lifts, and the counts of row 7 of Table `tab:irredundance`.

### Check yourself 2

1. In W1, find each union class whose block is not saturated in Ψ. Which lift fails, and which half of the diagnostic does it trigger?
2. In #290's pair, expand the staged class [+e(a)]. Which step of §2.4 fails?
3. Show that for ground Ψ, (Sep) and (H2′) give U ≃_E S, and U ≃_# S when Ex(Ψ) has finitely many classes.

---

## Part 3. Why witness symmetry affects multiplicity

### 3.1 Definitions

- **Isomorphism.** An isomorphism of diagrams δ → δ′ is a pair of bijections, on vertices and on edges, that keeps incidence, the star label of each vertex and the position of each port.
- **Automorphism.** An automorphism of δ is an isomorphism δ → δ. They form the group Aut(δ).
- **What execution counts.** Classes are isomorphism classes, so counting classes counts diagrams up to these isomorphisms.
- **The groupoid.** The isomorphisms between diagrams form a groupoid whose components are exactly the classes. "The classes are the quotient that forgets the automorphisms" [Lean `WitnessSymmetry.isoEqIff_holds`, `WitnessSymmetry.witnessComponents_holds`] (#581's body, findings IV.1).

### 3.2 Why trees are rigid

**Rigidity lemma** (Lemma `lem:rigidity`). A ray-injective diagram over an objective constellation whose multigraph is a finite tree has no automorphism except the identity [hand, checked by the coordinator (7523996610)]. Record 7418249191 states the same lemma. Lean proves it for every ray-injective diagram with no edge on a cycle, objective or not [Lean `DiagramOverIsomorphism.eq_refl_of_not_onCycle`].

- **R1 (M). An automorphism that fixes one vertex fixes everything.**
  - It fixes each port of that vertex, since positions are kept.
  - Each used port ends exactly one edge, by ray-injectivity. So that edge is fixed, and so is its other end.
  - By connectedness, everything is fixed.
  - R1 holds in every connected ray-injective diagram, tree or not. Consequence: an automorphism is determined by where it sends one vertex, so |Aut(δ)| is at most the number of vertices sharing a label [hand, reported (WALK, here)].
- **R2.** Every automorphism of a finite tree fixes its centre, which is a vertex or an edge [standard]. If the centre is a vertex, R1 applies.
- **R3 (M). If the centre is an edge, the automorphism cannot swap its ends.**
  - Let the edge join port (u, i) to port (v, j), and suppose the automorphism swaps u and v.
  - The edge goes to the edge at (v, i), which must be the same edge, so i = j.
  - The automorphism keeps labels, so u and v carry the same star. Then both ends of the edge carry the same template ray r, and the edge needs Dual(r, r).
  - No objective ray is Dual to itself [Lean `not_dual_self`]. So the ends are fixed, and R1 applies.

### 3.3 Cycles have symmetries: the loop

**The loop [+b(X), −b(X)].**
- Its classes are the cycles C_k: k copies, the +b of copy t linked to the −b of copy t + 1, indices modulo k. C_1 is a self-loop.
- Every C_k has the entry [], and there is one class for each k [Lean `CyclicCoversExamples.loop_not_finiteClasses`, `CyclicCoversExamples.loop_singleEntry`].
- Rotation by one copy keeps labels, positions and edges. Aut(C_k) is exactly ℤ/k [Lean `WitnessSymmetry.loopCoverAutCyclic_holds`, for k + 1 levels] (stellar.py: P3.1, which counts 1, 2, 3, 4 and 5 automorphisms).
- The star itself is rigid [Lean `WitnessSymmetry.loopStarRigid_holds`]. So the symmetry belongs to the diagram, not to the star.

### 3.4 Worked example: a symmetric block

**The data** (the manuscript's Example `ex:symmetry`). L = [+b, −b, +e], against the context Ψ′ = A + D, with A = [−e, a] and D = [−e, d]; a and d are neutral. (PSR's W = [+f, −f, −e] has the same shape, with the polarity of e reversed.)

**Ψ = L.**
- The b-ports are linkable, so each must be linked. Each copy has one +b and one −b, so the b-links form a permutation of the copies, and connectedness makes it one cycle.
- So the classes are the C_k, each with k free ports +e. **Ex(L) = {[+e^k] : k ≥ 1}**, where [+e^k] is the star of k rays +e.
- Aut(C_k) = ℤ/k rotates the k ports +e (stellar.py: P3.2).

**The conditions** (stellar.py: P3.2).
- **(Sep)** holds: b links only inside Ψ, and e only across.
- **(L1)** holds: the template +e is its own value.
- **(L2)** holds: every −e has the exposed partner +e.
- **(Rig)** fails for k ≥ 2.

**The staged side.**
- A diagram has one central star [+e^k], with an A or a D attached at each of its k ports. Two centres cannot link, and a leaf has only one port.
- The ports of the centre are distinguished by position, and an isomorphism must fix the centre. So a staged class is a **word** of length k over {A, D}.
- Entry [a^i d^j] has multiplicity C(k, i), the binomial coefficient.

**The union.**
- A diagram is a cycle C_k with a leaf on each +e. An isomorphism may rotate the cycle, carrying the leaves along.
- So a union class is a **necklace**: a word up to rotation.

**Counts for small k** (stellar.py: P3.2, bounds capturing every class with at most four leaves):

| entry | staged (words) | union (necklaces) |
|---|---|---|
| [a, d] | 2: AD, DA | 1 |
| [a, a, d] | 3: AAD, ADA, DAA | 1 |
| [a, a, d, d] | 6 | 2: AADD, ADAD |
| [a, a] | 1 | 1 |

The sets of entries agree, as T1 says; the counts do not.

**Status.** k ≤ 3: [hand, checked by the coordinator (7523996610)], the note's (Rig) row. k = 4: (stellar.py: P3.2). That q identifies the classes of AD and DA: [Lean `StagedExecutionWitnesses.rigidIrredundant_holds`].

### 3.5 The mechanism

- **The fibres of q are orbits.**
  - Expansion sends the staged class of a word w to the union class of w's necklace.
  - The fibre over a necklace is its rotation orbit, of size k/|Stab(w)|, where Stab(w) is the stabiliser.
  - The stabiliser is the union class's automorphism group. In P3.2, the union class of AA has two automorphisms, that of AD one.
- **Counting:** the staged side counts words, and the union counts orbits. By Burnside's lemma [standard], the number of orbits is (1/|G|) Σ_g |Fix(g)|. The two counts agree exactly when the group acts trivially on the attachments that occur.
- **Why the staged side cannot see the symmetry.** As a vertex of a diagram, the star [+e^k] has k distinguishable ports and no automorphism. Execution kept the entry and dropped Aut(C_k).
- **Status:** [hand, checked by the coordinator (7523996610), note §4.2].
- **In general,** the fibres of q are the reattachment sets of §2.8. Here the reattachments are the rotations of the word. §5.6 proves the same for hiding.
- This is the third kind of discarded information: the symmetries of a class's boundary.

### 3.6 Why a cycle gives infinitely many classes

**The covering construction (F3).** Take a correct saturated δ, an edge e on a cycle of δ joining (u, i) to (v, j), and n ≥ 1.
- **(B)** Take n copies of δ without e, as layers 0, …, n − 1. Then join (u, i) in layer t to (v, j) in layer t + 1, modulo n.
- **(M)** The result is connected, because removing an edge on a cycle disconnects nothing. It is ray-injective, since each port is used once per layer.
- **(M)** It is correct: δ's solution, copied to every layer, solves every equation, the new ones included, because both ends of a new edge carry the same values as in δ.
- **(M)** It is saturated: its free ports are copies of δ's, with the same templates.
- **(B)** It has n·|V| vertices, so different n give non-isomorphic classes.

For the loop, the covers of C_1 are the C_n. [Lean `RawConstellation.not_finiteClasses_of_onCycle`]

**Consequences.**
1. If Ex(X) has finitely many classes, every class of X is a tree, hence rigid.
2. Witness symmetry needs a block that is not rigid, hence not a tree, hence containing a cycle. Then:
   - by (F3), Ψ has infinitely many classes;
   - the cycle also lies in the union class that contains the block, so the union has infinitely many classes too.
3. So under (Sep), (L1) and (L2), U ≃_# S as soon as Ex(Ψ) *or* Ex(Ψ′ ⊎ Ψ) has finitely many classes (Corollary `cor:finite`).
4. Finitely many *entries* is not enough: the loop has one entry and infinitely many classes (correction 1 of 7523996610).

**Status.** [hand, checked by the coordinator (7523996610)], with corrections 1 and 2: it is the union, not the staged side, whose finiteness counts. Consequence 3, through (Rig): [Lean `stagedRigidOfFinite`, `stagedRigidOfUnionFinite`; `stagedExpansionBijectiveOfFinite`, as a bijection S_e → U_e].

**For correct saturated diagrams only.** For diagrams in general, "a finite execution has only trees" fails. X = [+a, +b, −c, +c, +c] + [−a, −b] has Ex(X) = ∅, yet its a- and b-links form a correct 2-cycle [hand, checked by the coordinator (7523996610)].

### 3.7 Where the symmetry shows

- **#192, counting classes.** Thm 3.18 and thesis Lemma 64.9 fail under separation and normalisation. "Two classes over Ex_B(Φ) expand to a single class over Φ" (PSR, 7522064441), through an automorphism of a 2-cycle [Lean `MultiplicityCounterexample.lemma3_17_fails`, `MultiplicityCounterexample.theorem3_18_fails`].
- **ES2022 Def 3.8.** Its "or equivalently" fails on sets of entries for the loop, and holds counting classes (findings I.6).
- **Girard's explicit forms** do not remove witness symmetry. On #192, the unmarked entry [d, e] has multiplicity 1 in one step and 2 in two [hand, reported (CMP, 7523996610); not checked by the coordinator].

### Check yourself 3

1. In §3.4, compute the staged and union multiplicities of [a, a, d, d], and check the union's with Burnside's lemma.
2. Why is a reflection of C_k (k ≥ 3) not an automorphism, and why does Aut(C_k) have at most k elements?
3. The self-loop C_1 of L is not a tree. Is it rigid? What does that say about the converse of the rigidity lemma?

---

## Part 4. Why templates and actualised values must be distinguished

### 4.1 Definitions

- **A module.** A constellation Ψ whose colours are split into *private* colours P, a selection closed under `op` that no context uses, and *public* colours Q, all the others.
- **A context.** A constellation T in which no colour of P occurs. It may use any other colour, fresh ones included, and neutral rays. CMP's contexts, over Q and neutral rays only, are the manuscript's *narrow* contexts.
- **Private execution.** Ex_P(Ψ) is execution with the selection P, closed under `op`. It executes private links only, and leaves every public ray open.
- **A labelled ray** is a pair (value, label), where the label is the original template up to α.
  - Labels decide linkability: Dual is computed on labels.
  - Values give the equations and the outputs.
  - A plain ray is labelled by itself.
- **The support** Σ (sigma) of Ψ is its set of public templates.
- **The enriched execution** Êx_P(Ψ) := (R, Σ). This follows correction 2 of 7524947836 and SPEC's definition D4.
  - R is the list of labelled residuals of the classes of Ψ for P. Each free ray carries its value under the class's principal solution, and its template as label.
  - Executing (R, Σ) against a context reads labels for linkability and values for equations. Saturation is taken relative to Σ as well: a port counts as linkable when its label is Dual to a label present or to a template in Σ.
  - **The stub encoding** replaces Σ by plain stars: R ⊎ Stub(Σ), with one *stub* [r, +z, +z, −z] for each r ∈ Σ and z a fresh private colour. This is the note's K3.

### 4.2 How instantiation removes eligibility

- By (F1), an instance is Dual to *fewer* rays than its template: if u(r) is Dual to s, so is r, but not conversely.
- Ex(Ψ) replaces each template r by its value u_κ(r), and the next execution uses u_κ(r) *as a template*. So instantiation can only shrink linkability, and #290's pair (§1.4) shows both ways it hurts:
  - **the exposed ray loses its own obligation.** +e(a) may stay free, where the union obliges +e(X) to link. This is (L1)'s failure: S gains [+e(a)];
  - **a context ray loses its partner.** −e(b) may stay free, where the union obliges it. This is (L2)'s failure: S gains [−e(b)].
- **The root cause** [hand, checked by the coordinator (7523996610), note §2.4]: Dual is a function of the two ray terms. After instantiation, the obligation, fixed by the template, and the value, fixed by the solution, diverge, and a constellation records only values.

### 4.3 How drop-out removes obligations

- **A context's obligation.** A star in no class of Ψ is absent from Ex(Ψ), and so are its templates. With K (§1.6), K's +e obliged the context's −e, so that −e could never saturate; once K is gone, −e is free.
- **The module's own obligation.** Take Ψ = [+e] + [−e, −c, +c, +c], with c private and e public.
  - The second star never saturates, because of its c-imbalance, so it drops out of Ex_P(Ψ), which is {[+e]}.
  - But in Ψ itself, +e is linkable to that star's −e, so Ex(Ψ) = ∅.
  - The residual [+e] alone gives the wrong answer even with no context (stellar.py: P4.5).

### 4.4 Why plain constellations are not enough

**I.2's module** Ψ = [+a(X), +b(X)] + [−b(0)] + [−a(Y), +c(Y)], with a and b private and c public. Ex(Ψ) = {[+c(0)]}, but Ex(Ψ ⊎ [−c(1)]) = ∅ (stellar.py: P4.4).

**Claim** (Proposition `prop:variables`) [hand, checked by the coordinator (7523996610), note §2.4]. Let K be any constellation over the signature and fresh private colours, with Ex(K) ≃_# {[+c(0)]} and Ex(K ⊎ [−c(1)]) = ∅. Then K's one class has a link.
1. (M) The class κ has one free port, with value +c(0) and some template q.
2. (M) Against [−c(1)], κ must stop being saturated. q is Dual to no ray of K, since κ is saturated in K. So q is Dual to −c(1).
3. (M) So q = +c(t), with t unifiable with 1 and u_κ(t) = 0. Then u_κ is not the identity, so κ has an equation, that is, a link.

**Scope.** The bound concerns plain constellations over the signature and fresh private colours (T8's qualification in the user's first review). It shows that one link is needed. One link for each instantiated class is the cost of the gadget K4, not a proved lower bound (correction 4 of 7523996610).

SPEC extends the argument to every class whose entry a context witnesses in this way, and leaves a bound on the number of distinct links open (Theorem 7.2, LB-link; the manuscript's Proposition `prop:LB`(1)) [hand, reported (SPEC, 7527128604)].

**A stub cannot do the job** [hand, checked by the coordinator (7523996610)].
- A stub that "re-obliges" the value, [−c(Z), +z, +z, −z], makes the residual +c(0) linkable unconditionally. So with no context, Ex = ∅ ≠ {[+c(0)]}.
- The obligation needed is conditional: +c(0) must be linkable exactly when the context has a ray Dual to the *template* +c(Y). No plain ray expresses that (stellar.py: P4.4).

### 4.5 Worked example: #290's pair as a module

**The data.** Ψ = [−c(X), +e(X)] + [+c(a)], with c private and e public.
- Ex_P(Ψ) is the one c-link class: X := a, value +e(a), template +e(X).
- The support is Σ = {+e(X)}.

**The four candidates.**
- **plain:** [+e(a)];
- **plain + template stub:** [+e(a)] + [+e(X), +z, +z, −z];
- **plain + re-obliging stub:** [+e(a)] + [−e(Z), +z, +z, −z];
- **K3:** the ray +e(a) labelled +e(X), plus the template stub.

**Against T = [−e(b)] + [d]:**

| candidate | result | why |
|---|---|---|
| union Ψ ⊎ T | {[d]} | §1.4, Step 3 |
| plain | {[+e(a)], [−e(b)], [d]} | instantiation, both ways |
| plain + template stub | {[+e(a)], [d]} | the stub makes −e(b) linkable; +e(a) is still its own label |
| plain + re-obliging stub | {[−e(b)], [d]} | +e(a) is now linkable and never saturates; −e(b) is still free |
| K3 | {[d]} | see below |

**K3 by hand.**
- The label +e(X) is Dual to −e(b), so the labelled port is linkable and must be linked.
- The only link is to −e(b), with the equation e(a) = e(b) on values, which fails.
- −e(b) is linkable, to the label and to the stub, so it cannot stay free.
- No saturated diagram contains the stub: n stubs have 2n ports +z and n ports −z.
- So only [d] remains.

**Other contexts** (stellar.py: P4.1): K3 agrees with the union against ∅, [−e(b)], [−e(a)], [−e(Z)] and [+e(a)]. The re-obliging stub already fails against ∅.

**The form (R, Σ),** which reads the support directly and has no stub, agrees with the union against all six contexts, on counts (spec_lib.py: S3).

### 4.6 Why labels and support restore eligibility

**Corollary (T7, contextual adequacy; the manuscript's Corollary `cor:T7`).** For every module Ψ, variables allowed, and every context T, read as the enriched object ι(T) (§5.2):
- Ex(Êx_P(Ψ) ⊎ ι(T)) ≃_E Ex(Ψ ⊎ T), and the same holds against any admissible enriched context;
- expansion is injective for every T if and only if every automorphism of every class of Ψ for P fixes its free public ports. Then ≃_# holds for every T; in particular when every such class is a tree, and so when Ex_P(Ψ) has finitely many classes;
- at a given T, ≃_# holds exactly when expansion is injective over the entries with finitely many union classes; otherwise the enriched side has more classes.

**Status.**
- CMP proved this for the stub encoding against narrow contexts, as B2 (Theorem `thm:B2`, "Labelled stubs") [hand, checked by the coordinator (7523996610)].
- SPEC proves it for (R, Σ), as the instance X = ι(Ψ), A = P, B all colours, W = ι(T) of Part 5's hiding adequacy [hand, SPEC; checked by the coordinator (7527128604)]. Lean does not state it. Of what its proof uses, HA(1), HA(3)'s sufficiency and Proposition `prop:embedding` are in Lean; HA(2), the necessity of (Rig_pub), Proposition `prop:enrichment-hiding` and Lemma `lem:pruning` are not (§5.9).
- **The setting** (T7's qualification in the user's first review): the objective fragment, ray-injective diagrams, selections closed under `op`, and the private/public discipline.

**The argument** is Part 2's, with private components as blocks; Part 5 gives it in full. Each condition of T1 is replaced by an ingredient:
1. **(M) (Sep), by colour.** Private rays link only to private rays, and T has none. So the blocks are the components of private links, and each is a class of Ψ for P.
2. **(M) (L1), by labels.** An enriched ray's linkability is its label's, and its label is its template.
3. **(M) (L2), by the support.** In the expansion, take a free context port that is unlinkable relative to Σ. It is Dual to no public template of Ψ and to no private ray, so it is unlinkable in Ψ ⊎ T. The same holds for a free residual port whose partner dropped out (§4.3).
4. **(B)** Entries, correctness and counting are as in Part 2.

**The ground case, B1** (Theorem `thm:B1`, "Ground stubs") [hand, checked by the coordinator (7523996610)]. For a ground module, plain residuals with stubs are adequate against narrow contexts, on counts when every class of Ψ for P is a tree: without variables there is no instantiation (stellar.py: P4.2, P4.5). The support, here as stubs, is still needed, because of drop-out. Against every context, plain residuals with the support, or with stubs, suffice when each public value is a renaming of its label [hand, reported (SPEC, 7527128604)].

**N1, corrected (7524947836).** The note's criterion N1, "no private link left", fails for the stub encoding, because +z and −z are linkable private rays. Hence the move to (R, Σ) with relative saturation, which has no linkable private ray.

**Stubs encode the support** (Theorem `thm:stubs`) [hand, reported (SPEC, 7527128604)]. For the final execution, with z selected, (R, Σ) and R ⊎ Stub(Σ) have literally the same correct saturated diagrams against every admissible context. No saturated diagram contains a stub (n stubs have 2n ports +z and n ports −z), so a stub's only effect is to make its template an obligation.

**A precedent.** Girard's explicit forms (TS I §2.4) add catch-all stars, so every coloured port becomes linkable and saturation becomes closure. They recover only the closed part of Ex. Stubs are those catch-alls restricted to the module's own templates (EF1, EF5) [hand, checked by the coordinator (7523996610)].

### 4.7 Why each label can be taken up to α on its own, while values keep the sharing

- **Labels are read only by Dual, and Dual renames its two arguments apart.** Whether label ℓ is Dual to s depends on ℓ's α-class alone. That one variable occurs in two labels of a star makes no difference to linkability, so no information is lost by storing each label up to α separately.
- **Values enter the equations of later diagrams.** There, a star's variables are shared across its rays: one renaming per vertex (Def 2.21). So the values of a star must be kept together, up to one joint renaming.

**Example** (stellar.py: P4.3). Ψ = [−c(X), +e(X), +f(X)] + [+c(Y)], with c private, against T = [−e(a)] + [−f(b)].
- **The union** is empty: X := a and X := b conflict.
- **The labelled residual** [+e(X), +f(X)], with labels +e(_) and +f(_), gives ∅ too.
- **A residual whose values were renamed apart ray by ray** gives {[]}: wrong. The sharing in the values carried the conflict.

**Status.**
- For one stage: [hand, reported (coordinator, 7524947836)].
- **For any number of hidings and compositions:** SPEC's Proposition 4.1, the manuscript's paragraph "Labels and sharing" [hand, SPEC; checked by the coordinator (7527128604)], except its row for the gadget K4, which is reported, and confirmed by the adversarial check (7529192664). It checks that every definition reads a label only through Dual of two labels renamed apart, through its colour, or by copying it. The adversarial check found two more reads, both of a label up to α on its own, so the conclusion stands: condition (W1), that the value is an instance of the label, and labelled entries.
- The user ruled that the argument "is not to be extended to repeated execution until it is proved" (7525354140). Proposition 4.1 is that proof. Part 5's theorems use only the basic fact: Dual renames its two arguments apart.

### 4.8 What enrichment cannot do

**Execute public links (T6)** [hand, checked by the coordinator (7523996610)].
- Sealing a public link (r, s), by recolouring it privately so that it is executed early, is never compositional without stubs (C0, Theorem `thm:C0`). One probe, an instance of s Dual to r, separates the sets of entries.
- With stubs, it is not compositional when the link is a bridge of a class containing it (C1′, Theorem `thm:C1prime`); this is automatic when Ex(Ψ) has finitely many classes.
- With stubs, a link that lies on a cycle in every class containing it was left **open** (7524947836). SPEC narrows it [hand, reported (SPEC, 7527128604)]: with stubs, or with labels and support, early execution of a live public link is separated on counts with no finiteness hypothesis (C1*, Theorem `thm:C1star`), and on sets when the link lies on a cycle of a class with a free port (C1″, that theorem's last clause). When every class containing the link is closed and has it on a cycle, both outcomes occur, and a criterion is **open** (Question `q:cycle`).
- So "no internal link left" can only mean "no private link left", and enrichment executes only private colours. Public links are executed only by hiding (Part 5).

**Count classes with a symmetric private boundary.** With b private and e public, [+b, −b, +e] has no representation that counts classes correctly unless some class keeps a private cycle (note §2.3; Proposition `prop:symmetric`) [hand, checked by the coordinator (7523996610)].
- The scope, from correction 5: any K over nullary b and e and fresh private colours, with a and d absent from K.
- So counting with symmetric boundaries needs finite private execution, or boundary-group data, which the user deferred.

### 4.9 What was open about the enriched object, and what still is

- **The (R, Σ) form** is now defined exactly (SPEC's D1–D4). Êx_P(Ψ) = hide_P(ι(Ψ)) up to inert templates (Proposition `prop:enrichment-hiding`) [hand, SPEC; checked by the coordinator (7527128604)]; Part 5 defines both sides. Its equivalence with stubs is reported, not checked (§4.6).
- **Labels up to α under repeated execution:** proved by SPEC, and checked by the coordinator apart from K4 (§4.7).
- **The kinds of compositionality, taken separately** (the user's first review; 7524947836): adequacy, projection, union, hiding, associativity, idempotence.
  - T7 gives adequacy. Part 5 gives projection, hiding, associativity and idempotence.
  - For union with disjoint private alphabets, when no colour of P2 occurs in Ψ1 and none of P1 in Ψ2, Êx_{P1∪P2}(Ψ1 ⊎ Ψ2) = Êx_{P1}(Ψ1) ⊎ Êx_{P2}(Ψ2), literally, with the union of the supports (SPEC's Proposition 5.1, the manuscript's Proposition `prop:union`) [hand, SPEC; checked by the coordinator (7527128604)]. The public links inside and between the modules stay unexecuted, as §4.8 requires.
- **Still open:** N3, "economy", is informal. A theorem about economy needs a definition first (correction 6 of 7523996610).

### Check yourself 4

1. With #290's pair as a module, explain why the plain residual with the template stub gives {[+e(a)], [d]} against [−e(b)] + [d].
2. For Ψ = [+e] + [−e, −c, +c, +c], with c private and e public, compute Ex(Ψ), the labelled residual's execution alone, and the residual with stubs.
3. Transpose §4.4's three steps to #290's pair: show that any plain K with Ex(K) ≃_# {[+e(a)]} and Ex(K ⊎ [−e(b)]) = ∅ keeps a link.

---

## Part 5. Is enriched execution sufficient for coherent hiding?

### 5.1 The question, and the answer

**Hiding.** Two modules with disjoint private colours may share a public colour c. Composing them means two things: taking their union, and *hiding* c, that is, making it private so that its links are executed.

**The question.** Is there a hiding on enriched objects that no admissible context can detect, on entries and on counts? And do repeated hidings cohere? The user keeps three targets apart (7525354140):
1. associativity of union itself, which is easy;
2. congruence of contextual equivalence under union and under hiding;
3. coherence of repeated hiding and execution: hiding c then d, d then c, and both at once agree, and executing after each hiding agrees with executing once.

**The user's obligations** (7526177933):
- the support's newly hidden templates decide which residual diagrams hiding admits;
- adequacy against enriched contexts is to be proved directly, not inferred from T7;
- a Lemma 3.17 for enriched execution would be an analogue, not a vindication of ES2022's lemma.

**What would count as an answer** (the stopping rule's item 4, 7526177933): a theorem, with its hypotheses, its equality and its class of contexts; a precise obstruction; or a list of the remaining hypotheses. Before SPEC, CMP's note had only a sketch, and the user's first review recorded that "Hiding remains a sketch".

**The answer** [hand, SPEC; checked by the coordinator (7527128604)]. All three forms occur:
- **on sets,** a theorem with no hypothesis beyond the colour discipline: hiding adequacy, HA (§5.4);
- **on counts,** a theorem under one hypothesis, (Rig_pub): every automorphism of a hidden class fixes its attached ports;
- **without that hypothesis,** a precise obstruction: witness symmetry, Part 3's mechanism (§5.7).

Coherence, staging, associativity and congruence for hiding then follow from HA, on sets (Theorem `thm:algebra`, §5.8).

**Where it stands.** **The adversarial check confirmed HA and the algebra of hiding** (record 7529192664). It found three side statements false as SPEC states them, and this part states them corrected: uncoloured templates are inert (§5.2), the counting clause of (iii), and (vi). Since then, Lean has proved on main (aece8687) HA(1), the sufficiency half of HA(3) with its tree and finite cases, Propositions `prop:embedding` and `prop:H`, the sets part of Remark `rem:adequacy-gives`, and, of Theorem `thm:algebra`, only the congruence of ≡_E for hiding. The scope is frozen: §5.9 gives what stays on paper, and §5.11 maps the proof to Lean.

### 5.2 Definitions

**The setting.**
- The enriched calculus is the repository's own: the sources do not define it (7527128604).
- It sits on the reconstruction choices of Part 1: the objective fragment, ray-injective diagrams, ES2022's correctness and selections closed under `op`.
- Constellations are countable, so a multiplicity is finite or ℵ0 (aleph-null, countably infinite).
- Dual_A is Dual restricted to rays with a colour in the selection A.

**Objects.**
- **Labelled ray.** A pair (v | ℓ) of a *value* v and a *label* ℓ (ell), of the same colour and polarity or both neutral, with v an instance of ℓ. SPEC calls this condition (W1).
- **Labelled star.** A finite list of labelled rays. The values share the star's variable scope; each label has its own.
- **Enriched object.** X = (L, Σ): a countable list L of labelled stars, and a set Σ of templates, the *support*. In this part, L is a list of stars, not a condition of Part 2.
- **Obligations.** O(X) := labels(L) ∪ Σ.
- **Union.** X ⊎ Y concatenates the lists and unites the supports, so O(X ⊎ Y) = O(X) ∪ O(Y).
- **Plain constellations.** ι(Φ) (iota) labels each ray of Φ by itself, with empty support. Ex_B(ι(Φ)) and Ex_B(Φ) have the same diagrams, classes and residual values, and the residuals' labels are their templates; so Ex(ι(Ψ) ⊎ ι(T)) = Ex(Ψ ⊎ T) (Proposition `prop:embedding`) [Lean `EnrichedObject.embedClasses`, `EnrichedObject.embedEntries`, `EnrichedObject.embedUnionExecution`, with no hypothesis on Φ].

**Execution, Ex_B(X), for a selection B.**
- Edges join ports whose *labels* are Dual_B.
- The equations are between *values*. The values of each vertex are renamed apart jointly.
- Saturation is relative to O(X), read on labels: no free port's label is Dual_B to an obligation.
- A class's *residual* is the labelled star of its free ports: values under the principal solution, labels unchanged. Its *entry* is its values up to renaming and order. Its *labelled entry* keeps the labels as well.

**Operations.**
- **Hiding.** hide_A(X) := (L′, Σ ∪ labels(L)).
  - L′ has one residual for each class of the A-execution of L, saturated relative to O(X). Labels are kept and values updated.
  - So hiding executes A, and keeps as obligations every label the object had, including those of stars that drop out.
- **Enrichment is the first hiding.** Êx_P(Ψ) = hide_P(ι(Ψ)), up to *inert* templates: uncoloured templates, and templates of a private colour to which no label is Dual. Removing them never changes a class.
  - *Correction, 2026-12-08.* SPEC's note counts only the second kind as inert. But hiding puts every label into the support, uncoloured ones included, while Σ_Ψ holds only the public templates. So with SPEC's wording, Proposition 1.3 fails as soon as Ψ has an uncoloured ray, and so do Lemma 1.4 and the clauses "up to inert templates". The manuscript agent found it; the coordinator's check had missed it. An uncoloured template is Dual to nothing, so counting it as inert repairs all of them, and nothing else changes. The adversarial check confirmed the gap and the repair (record 7529192664). It also found that the other repair, adding the uncoloured templates to Σ_Ψ, would not restore Lemma 1.4: take X = ([+c, n], {+c}) with P = {a}. These are SPEC's Proposition 1.3 and Lemma 1.2, the manuscript's Proposition `prop:enrichment-hiding` and Lemma `lem:pruning`; SPEC's Lemma 1.4 is Lemma `lem:support-after-hiding` [hand, SPEC; checked by the coordinator (7527128604)].
- **Composition.** X ;_C Y := hide_C(X ⊎ Y).

**Contexts and equivalences.**
- A context W is *admissible* for A when no colour of A occurs in any value, label or template of W. Contexts are enriched, and may use fresh colours.
- X ≡_E Y, respectively ≡_#, when Ex(X ⊎ W) ≃_E Ex(Y ⊎ W), respectively ≃_#, for every admissible W, with every colour selected.
- X ≈ Y: the same list of labelled stars, up to reindexing and isomorphism of labelled stars, and the same obligations up to inert templates. X ≈_set Y: the same, with sets of stars.
- ≈ gives ≡_#, and ≈_set gives ≡_E.

**A-components.** In a diagram over X ⊎ W, an *A-edge* is an edge whose labels have a colour in A. The *A-components* are the connected components of the A-edges. They play the part of Part 2's blocks.

### 5.3 Worked example: why the support is needed

**The data.** Ψ = [−a, +a, +a, +c] + [−c, n], with a private, c public and n neutral. Then c is hidden.

1. **Ψ itself.**
   - The first star's −a and +a are Dual, so every a-port must be linked. But k copies have 2k ports +a and k ports −a, so the first star lies in no class. This is K's mechanism (§1.6).
   - The −c of [−c, n] is Dual to that star's +c, so it must be linked, and only to that star.
   - So **Ex(Ψ) = ∅**.
2. **Êx_a(Ψ).** The a-execution drops the first star again. The c-port of [−c, n] is not selected, so [−c, n] is a class alone. So R = [−c, n], with labels equal to values, and **Σ contains +c**, the template of the dropped star.
3. **hide_c, with the support.** The c-execution of R is saturated relative to labels(R) ∪ Σ. The label −c is Dual to +c ∈ Σ, so the port is linkable. R has no +c, so it cannot be linked. There is no class, and **hide_c(Êx_a(Ψ)) has no residual**.
4. **hide_c, without the support.** Now the obligations are only −c and n. −c is unlinkable, so [−c, n] is a class, and **its residual survives**: wrong.
5. **Compare.**
   - Êx_{a,c}(Ψ), with both colours private from the start, has no residual, like step 3.
   - Against the empty context, the union gives ∅, the hidden object with the support gives ∅, and the one without gives {[−c, n]}.
   - Against a neutral star [m], they give {[m]}, {[m]} and {[−c, n], [m]} (spec_lib.py: S1).

**Status.** [hand, checked by the coordinator (7527128604)], who reran SPEC's computation (spec_lib.py: S1).

**What it shows.** The obligation that blocks [−c, n] belongs to a star that is no longer there, and only the support remembers it. This is drop-out (§1.6, §4.3) happening inside a hiding. It is why hiding reads Σ during its own execution, and passes on Σ ∪ labels(L).

### 5.4 Hiding adequacy

**Theorem HA** (Theorem `thm:HA`) [hand, SPEC; checked by the coordinator (7527128604)].
- **Assume:** X = (L, Σ) is an enriched object, A ⊆ B are selections closed under `op`, and W is an enriched object with no colour of A in any value, label or template.
- **Notation:** S := Cl_B(hide_A(X) ⊎ W), the classes of the *hidden side*, and U := Cl_B(X ⊎ W), those of the *union side*. S_e and U_e are their classes with entry e.

1. **Sets.**
   - Expansion induces a map exp: S → U that keeps entries and labelled entries. It is onto: every class of U contracts to a class of S whose expansion is isomorphic to it.
   - So Ex_B(hide_A(X) ⊎ W) ≃_E Ex_B(X ⊎ W), and |S_e| ≥ |U_e| for every entry e.
2. **Counts.**
   - The fibre of exp over the class of exp(δ′) is the set of classes of the reattachments of δ′ (§5.6), and it is finite. So exp is injective at δ′ if and only if (Rig^exact) holds at δ′.
   - ≃_# holds at W if and only if exp is injective over every entry e for which U_e is finite.
3. **Rigidity.**
   - exp is injective for every such W if and only if **(Rig_pub(A, B))**: every automorphism of every class in Cl_A(X) fixes each of its free ports with a colour in B ∖ A.
   - (Rig_pub(A, B)) holds when every class in Cl_A(X) is a tree, in particular when Cl_A(X) is finite. So it gives ≃_# against every such W. It is not necessary for that (§5.6).

The proof uses none of (Sep), (L1), (L2) and (F1), and, for sets, no finiteness.

**In Lean:** (1), and of (3) the "if", with ≃_#, and the tree and finite cases (§5.11). Not in Lean: (2), and the "only if" of (3).

**What the Lean statements add** (record 7554208649; the module docstrings give the rest).
- **Objects.** `EnrichedObject` has values, labels and a support, and nothing more. The paper's enriched objects have objective values, (W1) and objective templates by Definition `def:enriched`, so Lean's HA assumes all three, for X and for W (`HidingHypotheses`). Its proofs read objective values and (W1) for X, objective values for W, A ⊆ B with A closed under `op`, and W free of A. Lean's admissible contexts (`EnrichedObject.Admissible`) are the paper's, with the three conditions.
- **Unification.** Every statement takes `hMGU`, the library's hypothesis that principal unifiers exist.
- **Readings.** Edges are read on values, as the library's diagrams read rays. For objective values meeting (W1), that gives the same correct diagrams and classes as reading them on labels (`EnrichedObject.correctDiagramsCorrespond`, `EnrichedObject.classesCorrespond`). ≃_# is a bijection between the classes with each entry, |S_e| ≥ |U_e| a surjection S_e → U_e, and (Rig_pub) reads colours on labels.

**The comparison with Part 2.** The hidden side plays the staged side, and the A-components play the blocks. Each of T1's conditions is replaced by an ingredient of the representation:
- **(Sep), by colour:** W has no A-colour, so no context ray competes for an A-port;
- **(L1), by labels:** linkability reads labels, and hiding keeps them;
- **(L2), by the support:** the support keeps every obligation, those of dropped stars included.

**Instances.**
- T7 (§4.6) is the case X = ι(Ψ), A = P, B all colours, W = ι(T). N2 (Corollary `cor:N2`, recovery by projection) is the case W = ∅: Ex(Êx_P(Ψ)) ≃_E Ex(Ψ), and ≃_# when (Rig^exact) holds at every correct saturated diagram over Êx_P(Ψ) alone. Lean states neither.
- **Proposition H, an enriched Lemma 3.17** (Proposition `prop:H`). Let Φ and Φ′ be objective constellations, A and B disjoint selections closed under `op`, and no ray of Φ′ coloured in B. Then Ex_{A∪B}(hide_B(ι(Φ)) ⊎ ι(Φ′)) ≃_E Ex_{A∪B}(Φ ⊎ Φ′), with no hypothesis on Φ beyond objectivity: no semantic separation or normalisation for B. ≃_# holds under (Rig_pub(B, A ∪ B)).
  - It is HA with X = ι(Φ), hidden selection B, final selection A ∪ B and W = ι(Φ′), then Proposition `prop:embedding` [hand, checked as such by the coordinator and confirmed by the adversarial check (7529192664); Lean `EnrichedObject.entries_hide_embed_union`, `EnrichedObject.classesWithEntry_hide_embed_union`]. In Lean the right side is the library's plain execution of Φ ⊎ Φ′, the counts are a bijection per entry, and A and B need not be disjoint.
  - It is an analogue, not a vindication, as the user required (7526177933): plain Lemma 3.17 fails as printed (Part 1).
  - The hypothesis on Φ′ cannot be dropped. With Φ = [+b] + [−b], Φ′ = [−b, d] and B = {b}, the union gives {[], [d]} and the enriched side {[]}: [−b, d] stays linkable through the support, while its only partner was consumed. This is competition [hand, reported (SPEC, 7527128604); computed by the adversarial check (7529192664)].
  - Under the library's semantic separation and normalisation for B, labels and support are redundant, which explains the library's theorem (§2.11) [hand, reported (SPEC, 7527128604)].

### 5.5 The argument for sets

**Marks.** SPEC marks the steps H, for the heart of the proof, and K, for bookkeeping.

**Set-up.** For each A-class κ of X, fix a representative δ_κ and an order on its free ports. ρ_κ (rho) is the corresponding star of L′. Its values are those of the free ports under δ_κ's principal solution θ_κ (theta), and its labels are unchanged.

1. **H1 (heart). Hiding keeps labels and obligations.**
   - A residual keeps its labels, so labels(L′) ⊆ labels(L).
   - So O(hide_A(X)) = Σ ∪ labels(L) ∪ labels(L′) = O(X), and O(hide_A(X) ⊎ W) = O(X ⊎ W).
   - This is the defining choice Σ′ := Σ ∪ labels(L).
2. **H2 (heart). Blocks are fixed by colour.** Dual_A needs a colour of A at both ends, and substitution never changes a colour. W has no A-colour. So every A-edge of a diagram over X ⊎ W joins two vertices of L. This replaces (Sep).
3. **H3 (heart). An A-component β (beta) of a union class δ is an A-class of X, saturated relative to labels(L) ∪ Σ** (SPEC's Lemma 2.2).
   - (K2) β is connected and ray-injective. It is correct, since its equations are among δ's.
   - Take a free port p of β, and suppose first that p is free in δ. δ is saturated relative to O(X ⊎ W), which contains labels(L) ∪ Σ, and Dual_A is part of Dual_B. So p's label is Dual_A to no obligation of X. **This is where Σ enters:** p must also avoid the templates of stars that dropped out.
   - Otherwise p is attached in δ by an edge outside β. Since β is a whole A-component, that edge is not an A-edge. So p's label has no colour in A, and is Dual_A to nothing.
4. **Contraction** (SPEC's Lemma 2.3). Choose an isomorphism φ_β from each such β onto its representative. Replace β by one vertex labelled ρ_κ, and attach each remaining edge at the position that φ_β gives its end.
   - (B) Each reattached edge joins ports with the same *labels* as before, so it is still Dual_B. At this point Part 2's step C3 needed (F2) and objectivity, because the staged side reads values. Here no link reads a value.
   - **K1 (bookkeeping).** Correctness and the residual come from (F2). The family of the θ_κ, transported by the φ_β, is the principal solution of the components' equations. δ's other equations are solved on top of it.
   - **H4 (heart). Saturation transfers.** The contracted diagram has the same free ports as δ, with the same labels. It also has the same obligations, by H1.
5. **Expansion** (SPEC's Lemma 2.4). Replace each vertex ρ_κ of a hidden-side diagram δ′ by a fresh copy of δ_κ, attaching each edge at the corresponding free port.
   - (B) Inserted edges are A-edges, and A ⊆ B. Reattached edges keep their labels. K1 gives correctness and the residual.
   - **H4 again.** Every internal port of a copy is used, and each free port of δ_κ is attached or free in δ′. So the expansion and δ′ have the same free ports with the same labels, and the same obligations.
     - Instantiation cannot change linkability, because linkability reads labels.
     - Drop-out cannot lose an obligation, because the support keeps it.
     - This replaces (L1) and (L2).
   - **H5 (heart). Residual A-ports never link.**
     - A residual A-port's label is that of a free port of an A-class saturated relative to O(X), and O(X) contains every label of L′. And W has no A-label.
     - So δ′ has no A-edge, and the A-components of the expansion are exactly the inserted copies and the single vertices at stars of W.
     - This is Part 2's (F2′), obtained without (F1).
6. **K3 (bookkeeping). Expansion is well defined on classes.** An isomorphism of hidden-side diagrams preserves star indices, so it maps ρ_κ to ρ_κ. Extend it by the identity on the inserted copies.
7. **Onto.** For a union class δ, the inverses of the φ_β give exp(con(δ)) ≅ δ. So the entry sets agree, and the surjection from S_e onto U_e gives |S_e| ≥ |U_e|.
   - K5 (bookkeeping): countability, for this per-entry statement.
   - K2 covers connectedness and ray-injectivity throughout.
   - K4, the pruning of inert templates, is needed only for the staging of Theorem `thm:algebra`(iv).

So the proof is Part 2's with every link decided on labels. Steps 3, 4 and 5 are Part 2's C1, C2–C5 and E2–E5, and step 7 is C6.

### 5.6 Counting: the fibres are reattachments

**Reattachments.** Let δ′ be a hidden-side class. Choose, for each residual vertex v, an automorphism α_v of the representative δ_κ(v). The reattachment δ′^α moves each edge at position k of v to position α_v(k).
1. (M) δ′^α is correct and saturated, with the same residual.
   - α_v keeps positions, so the label at α_v(k) is the label at k.
   - The principal solution of δ_κ is invariant under α_v up to a renaming, so δ′^α's equations are δ′'s up to renaming.
2. (B) exp(δ′^α) ≅ exp(δ′), by α_v on each copy.
3. **H6 (heart, counting).** Conversely, let ψ (psi) be an isomorphism from the expansion of δ′1 to that of δ′2.
   - ψ preserves labels, hence edge colours, so it maps A-components onto A-components.
   - By H5 these are the inserted copies and single vertices of W, so ψ restricts to an automorphism α_v on each copy.
   - So ψ induces δ′2 ≅ δ′1^α.

So **the fibre of expansion over a union class is the set of reattachments of any preimage.** It is finite, since a finite diagram has finitely many automorphisms (§3.2, R1). This is §3.5's "fibres of q are orbits" in general form [hand, SPEC; checked by the coordinator (7527128604)]. This is HA(2), which stays on paper.

**What follows** [hand, SPEC; checked by the coordinator (7527128604)]. In Lean: the sufficiency, trees and finiteness below.
- **Injectivity.** Expansion is injective at δ′ if and only if every reattachment is isomorphic to δ′. This is SPEC's (Rig^exact).
- **Counts.** ≃_# holds at W if and only if expansion is injective over every entry e with finitely many union classes.
  - If U_e is infinite, then S_e is too, and both are countable, so the two counts agree.
  - If U_e is finite, so is S_e, because the fibres are finite; then the counts agree exactly when expansion is injective over e.
- **(Rig_pub(A, B)) suffices.** In δ′, only ports with a colour in B ∖ A can carry an edge: A-ports never link (H5), unselected colours do not link, and neutral rays never do. If each α_v fixes those ports, then δ′^α = δ′ [Lean `HidingRigidity.expansionClass_injective`, `hidingCountsOfRigid`, by H6's argument; Lean defines no reattachments].
- **(Rig_pub(A, B)) is necessary for injectivity in every context: the probe.**
  1. Suppose an automorphism α of an A-class κ moves a free port p, with a colour in B ∖ A, to p′ ≠ p.
  2. For each such free port q of κ, the probe context has a star [op(v_q)′]. Here op(v_q)′ is q's value with the opposite polarity and fresh variables. By (W1), op(v_q)′ is Dual to the label at q. The probe needs no marker constant, which a fixed signature may lack (step 4).
  3. Attach every probe to ρ_κ. The diagram is correct, because the probes' variables are fresh, and it is saturated.
  4. Its reattachment by α attaches p's probe at p′. An isomorphism must fix each probe vertex, since it preserves the labels of vertices and each probe star labels one vertex, and it must keep positions. So the two diagrams are not isomorphic, yet they have isomorphic expansions.
- **Trees are rigid** (§3.2). The rigidity lemma holds verbatim for labelled diagrams. Automorphisms keep positions, hence labels, and swapping the ends of a central edge needs Dual(ℓ, ℓ), which `not_dual_self` excludes [Lean `EnrichedClass.eq_refl_of_tree`, `EnrichedObject.rigPub_of_trees`].
- **Finitely many A-classes give trees,** by (F3) for labelled diagrams: a k-fold cover is solved by copying the principal solution to each sheet [Lean `EnrichedObject.tree_of_finiteClasses`].
- **Sufficient, but not necessary for ≃_#** (Remark `rem:rig-not-necessary`). Take X = ι(Ψ) with Ψ = [+b, −b, +e] + [+b, −b], both colours nullary, A = {b} and B all colours.
  - The 2-cycle of [+b, −b, +e] has a rotation that swaps its free e-ports, so (Rig_pub) fails.
  - Yet ≃_# holds against every admissible context, enriched ones included. A union class containing a star of Ψ links every b-port of it, and only to stars of Ψ, since the context has no b. So those stars form b-cycles.
  - Inserting a copy of [+b, −b] into a b-edge keeps correctness (everything is ground), saturation and the entry, and adds a vertex. So the entry of such a class has infinitely many classes.
  - So over the entries with finitely many classes, expansion is the identity, hence injective. Non-injectivity is invisible where multiplicities are infinite.

### 5.7 Worked example: the obstruction on counts

**The data** (Example `ex:hiding-twice`). Part 3's symmetric block with its context, as an enriched object: X = ι([+b, −b, +e] + [−e, a] + [−e, d]). Hide b and e in different orders. A and D below are the leaves [−e, a] and [−e, d].

| object | its classes | residual [a, d] |
|---|---|---|
| hide_b(X) | the b-cycles C_k, with residuals [+e^k]; each leaf alone | none |
| hide_e(hide_b(X)) | a centre [+e, +e] with a leaf at each position: the words AD and DA | twice |
| hide_{b,e}(X) | the cycle C_2 with a leaf on each +e, up to rotation: one necklace | once |
| hide_e(X) | [+b, −b, +e] linked to one leaf: residuals [+b, −b, a] and [+b, −b, d] | none |
| hide_b(hide_e(X)) | the 2-cycle of those two residuals | once |

The table is (spec_lib.py: S2). The coordinator reran SPEC's computation of it and checked it by hand (7527128604).

**By hand.**
1. **hide_b(X).** With only b selected, the b-ports of [+b, −b, +e] are Dual to each other, so its b-classes are the cycles C_k of §3.3, with residuals [+e^k]. The leaves' ports are not selected, so each leaf is a class alone. The support becomes every template of X.
2. **hide_e of that.** The residual [+e, +e] is a single vertex whose two ports are distinguished by position, and each port is linkable to a leaf's −e. A at position 0 with D at position 1, and the reverse, are two classes: [a, d] twice.
3. **hide_{b,e}(X).** The diagram is C_2 with a leaf on each +e. Rotating C_2 swaps the two copies and carries the leaves with them, so AD and DA are isomorphic: [a, d] once.
4. **hide_e first.** Each e-class is [+b, −b, +e] with one leaf: a two-vertex tree, hence rigid. Hiding b then makes the 2-cycle of [+b, −b, a] and [+b, −b, d] once.

**What it shows.**
- **On sets,** the three agree, with the same obligations, as Theorem `thm:algebra`(iii) says (spec_lib.py: S2, residuals of up to three rays).
- **On counts,** hide_e ∘ hide_b differs from the other two, so the order of hidings matters.
  - The cause is the swap of C_2, which exchanges its two free e-ports: (Rig_pub({b}, {b, e})) fails.
  - Hiding e first is harmless, because the e-classes are trees.
- **No change of labels or support can repair it** (Remark `rem:counting-obstruction`).
  - The two classes of step 2 differ only in which of the residual's two e-positions each leaf is attached to. The labels and the support are the same at both positions.
  - What would repair counts is each class's automorphism group acting on its boundary. That is symmetry-preserving reconstruction, which the user deferred (7525354140).
- **The same numbers appear in HA itself.** Against the empty context, Ex(X) has [a, d] once and Ex(hide_b(X)) twice; it has [a, a, d] once and three times (spec_lib.py: S2). This is §3.4's table, with "executed first" read as "hidden".

### 5.8 The algebra of hiding, from HA (Theorem `thm:algebra`, SPEC's Theorem B)

**Status.** [hand, SPEC; checked by the coordinator (7527128604) and by the adversarial check (7529192664)], with corrections to (iii) and (vi). X, Y and Z are enriched objects, and A, C and D selections closed under `op`; (iii) assumes A ∩ D = ∅, and (v) C ∩ D = ∅. **In Lean, only the congruence of ≡_E for hiding**, in (ii); the congruence for union, ≡_#'s congruence for hiding, and (i) and (iii) to (vi) stay on paper.

1. **(i) Union.** ⊎ is associative and commutative with unit (∅, ∅), up to reindexing: lists are concatenated and supports united.
2. **(ii) Congruence.**
   - **For union.** For private colours P, ≡_E and ≡_# are congruences for ⊎ with objects in which no colour of P occurs. If X ≡ Y for P, and Z avoids P, then for every W admissible for X ⊎ Z, Z ⊎ W is admissible for X. Enriched contexts are needed here: Z ⊎ W is enriched even when W is plain.
   - **For hiding, on sets.** If X ≡_E Y for P, then hide_c(X) ≡_E hide_c(Y) for P ∪ {c}. For W free of P ∪ {c}, Ex(hide_c(X) ⊎ W) ≃_E Ex(X ⊎ W) ≃_E Ex(Y ⊎ W) ≃_E Ex(hide_c(Y) ⊎ W): by HA, the hypothesis, and HA again [Lean `EnrichedObject.ContextEquivE.hide`, for any selection closed under `op` in place of {c}; `EnrichedObject.ContextEquivE.hide_colour`, with c read as both its polarities, `fun _ f => f = c`].
   - **On counts.** The same chain holds with ≃_# when X and Y both satisfy (Rig_pub({c}, all colours)).
   - **Without rigidity,** whether ≡_# is a congruence for hiding is **open**.
   - **What adequacy gives by itself** (Remark `rem:adequacy-gives`). HA three times gives Ex(hide_D(hide_A(X)) ⊎ W) ≃_E Ex(X ⊎ W) ≃_E Ex(hide_{A∪D}(X) ⊎ W) for every W free of A ∪ D, so hide_D ∘ hide_A and hide_{A∪D} are ≡_E [Lean `EnrichedObject.hide_hide_entriesAgree`, the chain, and `EnrichedObject.hide_hide_contextEquivE`, for W admissible for A ∪ D, with no need of A ∩ D = ∅]; and, by the chain above, ≡_E is a congruence for hiding [Lean, as above]. Coherence, (iii), is stronger: the same labelled stars.
3. **(iii) Coherence** (Proposition `prop:coherence`, SPEC's Proposition 5.4). If A ∩ D = ∅, then hide_D(hide_A(X)) ≈_set hide_{A∪D}(X) ≈_set hide_A(hide_D(X)), all with the obligations O(X).
   - The D-classes of Y := hide_A(X) are its (A ∪ D)-classes. A diagram over L′ has no A-edge (H5), and O(Y) = O(X) (H1), so the two saturation conditions coincide.
   - HA with B = A ∪ D and W = ∅: expansion maps the (A ∪ D)-classes of Y onto those of X, keeping residuals.
   - hide_D(Y) lists the residuals of the former, and hide_{A∪D}(X) those of the latter. The supports are O(Y) = O(X).
   - **Counts.** hide_D(hide_A(X)) ≈ hide_{A∪D}(X) *if and only if* that expansion is injective over each labelled entry that only finitely many classes in Cl_{A∪D}(X) have; in particular they are ≈ when every automorphism of every A-class fixes its free D-ports. The coordinator added the restriction to finitely many classes: on an entry with infinitely many classes, non-injectivity is invisible. The adversarial check showed that the qualifier is needed. Add the star [+b, −b] to §5.7's object: every labelled entry then has infinitely many classes on both sides, so the two hidings are ≈, while expansion is still not injective (record 7529192664).
   - The same holds with A and D exchanged. §5.7 is the counterexample on counts.
4. **(iv) Staging.** For a public colour c, hide_c(Êx_P(Ψ)) ≈_set Êx_{P∪{c}}(Ψ), hence ≡_E; they are ≈ when the P-classes are rigid on their free c-ports.
   - **Proof:** enrichment is the first hiding (§5.2). Apply (iii) with A = P and D = {c}, and prune inert templates.
   - The c-execution must be saturated relative to labels(R) ∪ Σ (§5.3).
   - Afterwards Σ′ = Σ ∪ labels(R). That is Σ minus its c-templates, up to inert templates, by Lemma `lem:support-after-hiding` (SPEC's Lemma 1.4; K4). The lemma assumes the object *well formed*: (WF1) every label with a public colour is in Σ, and (WF2) no label with a colour in P is Dual to an obligation. Êx_P(Ψ) is.
5. **(v) Associativity of composition.** If C ∩ D = ∅, Z avoids C and X avoids D, then (X ;_C Y) ;_D Z ≈_set X ;_C (Y ;_D Z), hence ≡_E.
   - Hiding C commutes with union with an object that avoids C (SPEC's Lemma 5.6). So the left side is ≈ hide_D(hide_C(X ⊎ Y ⊎ Z)), and the right side is ≈ hide_C(hide_D(X ⊎ Y ⊎ Z)).
   - Both are ≈_set hide_{C∪D}(X ⊎ Y ⊎ Z), by (iii).
   - They are ≈ when the classes of X ⊎ Y ⊎ Z for C are rigid on their free ports with a colour in D, and those for D on their free ports with a colour in C.
6. **(vi) Idempotence.** hide_A(hide_A(X)) = hide_A(X), literally (spec_lib.py: S2, for hide_b). Exercise 5.3 asks for the proof.
   - For a module, hide_P(Êx_P(Ψ)) ≈ Êx_P(Ψ), with the same obligations, but not literally: the support gains the labels of R that are uncoloured or have a colour in P, and these are inert.
   - *Correction, 2026-12-08.* SPEC's note says "Êx_P ∘ Êx_P = Êx_P literally". The adversarial check refuted it with Ψ = [+a(0), +c] and P = {a}: the support gains +a(0) (record 7529192664).

### 5.9 What is in Lean, what stays on paper, and what is open

**The division is frozen** (record 7554687492): no new theorems and no new formalisation for this paper.
- **In Lean, on main:** Proposition `prop:embedding`; HA(1); of HA(3), the sufficiency of (Rig_pub(A, B)) and the tree and finite cases; Proposition `prop:H`; the sets part of Remark `rem:adequacy-gives`; and, of Theorem `thm:algebra`(ii), only the congruence of ≡_E for hiding. §5.11 names the theorems.
- **On paper only** [hand]: HA(2), the exact fibres; the necessity of (Rig_pub) in HA(3), and Remark `rem:rig-not-necessary`; Proposition `prop:coherence`; the rest of Theorem `thm:algebra`, including (ii)'s congruence for union and ≡_#'s for hiding; Propositions `prop:enrichment-hiding` and `prop:union`, and Lemmas `lem:pruning` and `lem:support-after-hiding`; Corollaries `cor:T7` and `cor:N2`, instances of HA that Lean does not state; Proposition `prop:H`'s counterexample; and everything else that the manuscript's Tables `tab:corr-a` and `tab:corr-b` mark as hand, Part 4's results among them.

**Reported by SPEC, not checked by the coordinator** [hand, reported (SPEC, 7527128604)]:
- Proposition 5.3: if plain contexts may use colours outside P, fresh ones included, then ≡ over plain contexts coincides with ≡ over enriched ones (the adversarial check confirmed it, given Theorems 3.1 and 7.1);
- the stub encoding (Theorem 3.1, the manuscript's Theorem `thm:stubs`) and the gadget K4 (Theorem 7.1);
- the lower bounds for plain representations (Theorem D; Proposition `prop:LB`);
- the public-link results C1* and C1″ (§4.8).

**Open:**
- ≡_# as a congruence for hiding, without rigidity;
- whether ≡ over plain contexts coincides with ≡ over enriched ones, when contexts are confined to the module's public colours and neutral rays;
- a criterion for public links that lie on a cycle of closed classes only (§4.8);
- a global bound on the number of links of a plain representation.

**Deferred:** boundary-group data, the datum that would repair counts.

**Limits of the computations.** SPEC's random checks kept only executions that looked finite, so they tested only the rigid case. The non-rigid case rests on hand-built witnesses such as §5.7 (7527128604).

### 5.10 Why it matters

- **Composition is union followed by hiding.** HA makes each hiding invisible to every context that avoids the hidden colours. Theorem `thm:algebra` makes composition associative, coherent and congruent. All of this holds on sets, and on counts wherever the hidden classes are rigid. Before SPEC, the findings index called this "the open question that decides that contribution's reach".
- **The contrast with Part 2.** For plain execution, star bracketing needs (Sep), (L1) and (L2). Here colour, labels and support take their places, with no hypothesis on the module. In SPEC's wording for Proposition H, the law is recovered "by changing how execution is represented, not by strengthening its hypotheses".
- **What remains is symmetry.** The user's first review (§8) asks that a representation "retain appropriate information about the possibilities, obligations and symmetries of future interactions". Labels keep the possibilities and the support keeps the obligations. The only obstruction left is the symmetries: Part 3's witness symmetry.
- **The stopping rule** (7526177933). On paper, this meets two items:
  - item 3, enriched contextual adequacy, with T7 as the instance X = ι(Ψ);
  - item 4, hiding resolved.

  The adversarial check confirmed both (record 7529192664). Lean now proves HA(1) and the sufficiency half of HA(3); T7 itself, HA(2), the necessity of (Rig_pub), and all of Theorem `thm:algebra` but the congruence of ≡_E for hiding stay on paper (§5.9).

### 5.11 Map: HA in Lean

As §2.12, for navigation only, following the milestones of the Lean proof. The modules are in `TranscendentalSyntax`, and their docstrings give the plan, the hypotheses each lemma uses, and what is not claimed. The contraction reuses T1's, with the parts made parameters (`PartContraction.contraction`), and the expansion reuses the module `BlockExpansion`.
- Every theorem takes `hMGU`. "HA's" hypotheses are the fields of `HidingHypotheses` (§5.4); "X's" are objective values and (W1) for X.
- HA's proofs use neither (W1) for W, nor objective templates, nor `OpClosed B`.

| Milestone | Module | Main theorems | Uses |
|---|---|---|---|
| Definitions and targets (§5.2, §5.4) | `EnrichedExecution` | `EnrichedObject.hide`, `EnrichedObject.RigPub`, `HidingHypotheses`; targets `HidingEntriesAgree`, `HidingExpansionSurjective`, `HidingCountsOfRigid`, `HidingRigidOfTrees`, `HidingTreesOfFinite` | |
| Diagrams read on labels (§5.2) | `EnrichedExecutionLabels` | `EnrichedObject.correctDiagramsCorrespond`, `EnrichedObject.classesCorrespond` | objective values, (W1) |
| Embedding (§5.2) | `EnrichedExecutionEmbedding` | `EnrichedObject.embedClasses`, `EnrichedObject.embedEntries`, `EnrichedObject.embedUnionExecution` | none on Φ |
| Hiding's interface: H1, H2, H5 (§5.5) | `EnrichedExecutionHiding` | H1 `EnrichedObject.obligation_hide_union_iff`; H2 `EnrichedObject.union_even_of_hasSelectedColour_diagram`; H5 `EnrichedObject.hideUnionEdgesNotDual`; `EnrichedObject.hidingHypotheses_hide` | H1 none; H2 W free of A; H5 also X's |
| A-components: H3 (§5.5) | `EnrichedExecutionComponents` | `HidingContraction.componentLemma`, `HidingContraction.componentDiagram_saturated` | X's, `OpClosed A`, A ⊆ B, W free of A |
| Contraction: K1, H4 (§5.5) | `EnrichedExecutionContraction` | `HidingContraction.con_correct`, `HidingContraction.con_saturated`, `HidingContraction.contractionLemma`, `HidingContraction.contractionClasses` | the same, and objective values for W |
| Expansion: H4 again, H5's components, K3 (§5.5) | `EnrichedExecutionExpansion` | `HidingExpansion.expansion_saturatedAt`, `HidingExpansion.expansionAComponents`, `HidingExpansion.expansionClassMap` | A ⊆ B; the A-components also X's and W free of A |
| Round trip and HA(1) (§5.5, step 7) | `EnrichedExecutionRoundTrip` | `HidingRoundTrip.roundTrip`, `HidingRoundTrip.expansionClass_surjective`, `hidingExpansionClassSurjective`, `hidingEntriesAgree` | X's, `OpClosed A`, A ⊆ B, W free of A, objective values for W |
| Trees and finite cases (§5.6) | `EnrichedExecutionTrees` | `EnrichedClass.eq_refl_of_tree`, `EnrichedObject.rigPub_of_trees`, `EnrichedObject.tree_of_finiteClasses`, `hidingRigidOfTrees`, `hidingTreesOfFinite` | none of HA's |
| Rigidity: H6 and sufficiency (§5.6) | `EnrichedExecutionRigidity` | `HidingRigidity.expansionClass_injective`, `hidingExpansionSurjectivePerEntry`, `hidingCountsOfRigid`, `hidingCountsOfTrees`, `hidingCountsOfFinite` | as for HA(1); the counts also (Rig_pub(A, B)), trees or finitely many A-classes |
| Corollaries (§5.4, §5.8) | `EnrichedExecutionCorollaries` | Proposition `prop:H`: `EnrichedObject.entries_hide_embed_union`; Remark `rem:adequacy-gives`: `EnrichedObject.hide_hide_contextEquivE`; Theorem `thm:algebra`(ii), the congruence of ≡_E for hiding only: `EnrichedObject.ContextEquivE.hide` | Proposition `prop:H`: Φ and Φ′ objective, A and B closed under `op`, Φ′ free of B; the others: objects with objective values, (W1) and objective templates, contexts admissible (`hidingHypotheses_of_admissible`) |

§5.9 lists what stays on paper.

### Check yourself 5

1. In §5.3, the object without the support gives [−c, n] against the empty context. Which steps of §5.5 fail for it, and why?
2. In §5.7, list the reattachments of the class "[+e, +e] with A at position 0 and D at position 1", and use them to find the fibre of expansion over its union class. Why does hiding e first give [a, d] only once?
3. Derive idempotence, Theorem `thm:algebra`(vi), from H1 and H5.

---

## Answers to "Check yourself"

**1.1 (#194).**
- **The union.** Ψ′ ⊎ Ψ = [−c] + [+c] + [−c]. The only +c must be linked, to one of the two −c. Each choice leaves the other −c star outside, and a diagram is connected, so each class is one edge. Two classes, both with entry []: U = {[] ×2}.
- **The staged side.** Ex(Ψ) = {[]}, so S = Ex([−c] + []) = {[−c], []}. [−c] is unlinkable there.
- **The diagnosis.** Consumption: the context's −c needed the +c that Ψ spent. (Sep) and (L2) fail; (L1) holds vacuously (stellar.py: P1.1).

**1.2.**
- **ES2022.** Def 3.15's ⋒ is a set of *variables*, and #194 has none, so the premise holds.
- **The thesis.** §64.7 counts *rays*: +c is reachable from both parties, so it is shared. That is why #194 does not refute thesis Lemma 64.9, while #180 and #192 refute it at Φ′ = ∅ (findings I.2) [Lean for the failures; the reading of §64.7 is by hand].

**1.3 (#290's pair).**
- The Ψ-class of Step 1 has its port +e(X) free, and that template is linkable to −e(b) in the union, so the class is not saturated there.
- The only extension links +e(X) to −e(b). The equations c(X) = c(a) and e(X) = e(b) need a = b, so the diagram is not correct.
- So no union class contains the Ψ-class with +e(X) free, and [+e(a)] is not a union entry. Only in Ex(Ψ), where nothing faces +e(a), is it saturated.

**2.1 (W1).** Two union classes have a block that is not saturated in Ψ:
- [+c, d] with Ψ′'s [−c, e], entry [d, e]: the block {[+c, d]} has +c free, and +c is linkable in Ψ to [−c];
- Ψ′'s [+c] with Ψ's [−c], entry []: the block {[−c]} has −c linkable in Ψ.

C1 fails, so the contraction lift fails. Accordingly E_U ∖ E_S = {[], [d, e]}, and the diagnostic gives ¬(Sep). Expansion still works ((L1) and (L2) hold), so E_S ⊆ E_U (stellar.py: P1.2).

**2.2 (#290's pair).** The expansion of the staged class [+e(a)] is the Ψ-class alone. Step E5 fails at its free port: the template +e(X) is Dual to −e(b) ∈ Ψ′, but the value +e(a) is not, so (L1) fails and the expansion is not saturated in the union. Hence [+e(a)] ∈ E_S ∖ E_U.

**2.3 (ground Ψ).**
- Every template is ground, so u_κ(r) = r and (Inst) holds.
- Proposition 1.4 turns (Sep), (H2′) and (Inst) into (L1) and (L2), and T1 gives U ≃_E S.
- If Ex(Ψ) has finitely many classes, every class of Ψ is a tree (F3), hence rigid (§3.2). So (Rig) holds, and A2 gives U ≃_# S.
- This is B14S's ground claim, without locatedness.

**3.1.** The staged count is the number of words with two A and two D: C(4, 2) = 6. The union count is the number of necklaces: AADD, whose rotation orbit has 4 words, and ADAD, whose orbit has 2. So 2.

Burnside over ℤ/4 counts the words fixed by each rotation:

| rotation | fixed words |
|---|---|
| 0 | all 6 |
| 1 and 3 | 0 |
| 2 | 2: ADAD and DADA |

So the number of orbits is (6 + 0 + 2 + 0)/4 = 2 (stellar.py: P3.2).

**3.2.**
- **Reflection.** Each b-link runs from position 0 (+b) of copy t to position 1 (−b) of copy t + 1. A reflection would send it to a link from position 0 of copy t + 1 to position 1 of copy t. For k ≥ 3 that is not a link of C_k.
- **At most k elements.** By R1, an automorphism is determined by the image of one vertex, and there are k candidates.

**3.3.** Yes: C_1 has one vertex, and by R1 an automorphism fixing it is the identity. So trees suffice for rigidity but are not necessary. Witness symmetry needs a cycle, but a cycle need not carry symmetry.

**4.1.** The stub's template +e(X) makes −e(b) linkable, and a stub never saturates. So −e(b) never saturates, and [−e(b)] disappears, correctly. But the plain residual is labelled by its own value +e(a), which is not Dual to −e(b). So it stays free and saturated, and [+e(a)] remains (stellar.py: P4.1).

**4.2.**
- **Ex(Ψ) = ∅.** +e is linkable to the second star's −e, and that star never saturates.
- **The labelled residual alone** gives {[+e]}, which is wrong.
- **With stubs** for +e and −e, the stub [−e, +z, +z, −z] makes the residual's +e linkable, and the result is ∅, which is right. Against [−e], all three give {[]} (stellar.py: P4.5).

**4.3** [hand, reported (WALK, here)].
1. K's class κ has one free port with value +e(a) and some template q.
2. Against [−e(b)], κ must stop being saturated. q is Dual to no ray of K, so q is Dual to −e(b).
3. So q = +e(t), with t unifiable with b and u_κ(t) = a. Then u_κ is not the identity, so κ has a link.

SPEC's Theorem 7.2 (LB-link) is this argument in general, for every class whose entry a context witnesses in this way [hand, reported (SPEC, 7527128604)].

**5.1.**
- **H1 fails at the first hiding.** The object without the support is not hide_a(ι(Ψ)): it has lost the obligation +c, so its obligations, −c and n, are not those of ι(Ψ).
- **Then H4 fails.** Its class [−c, n] has a free port whose label −c is unlinkable there, but Dual to +c in Ψ. The expansion of that class, the single star [−c, n] of Ψ, is therefore not saturated, and expansion does not land in the union side.
- So the hidden side has a class that no union class matches, and the entry sets differ (spec_lib.py: S1).

**5.2.**
- **The reattachments.** Aut(C_2) has two elements, the identity and the swap. The identity gives the class itself. The swap moves A to position 1 and D to position 0, which is the word DA.
- **The fibre.** The two are not isomorphic: an isomorphism must fix the centre, a single vertex, and keep positions. So the fibre over the necklace has two elements, AD and DA.
- **Hiding e first.** Each e-class is a two-vertex tree, so its only automorphism is the identity, and (Rig_pub({e}, {b, e})) holds. By Theorem `thm:algebra`(iii), with A = {e} and D = {b}, hide_b ∘ hide_e ≈ hide_{b,e}. So [a, d] occurs once, as in hide_{b,e}(X).

**5.3.**
- By H1, O(hide_A(X)) = O(X).
- Every A-label of L′ labels a free port of an A-class saturated relative to O(X). So it is Dual_A to nothing in O(hide_A(X)). This is H5's argument.
- So in the A-execution of L′, no port is A-linkable. Each A-class is a single star, saturated, whose residual is the star itself: no equation, values unchanged, labels kept.
- The new support is O(hide_A(X)) = O(X) = Σ ∪ labels(L), which is the support of hide_A(X).
- So hide_A(hide_A(X)) = hide_A(X), literally.
