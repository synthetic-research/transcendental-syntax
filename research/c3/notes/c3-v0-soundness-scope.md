# C3 scoping study: cut-free MLL soundness in `𝒰ᵒ`

*2026-11-22. Branch `research/c3-v0-soundness-scope` (never merged), from `08ec827`, which merges
every earlier result. Follows `c3-v0-partitions.md` and `c3-v0-wire-identity.md`, with the
coordinator's refinements of this run (nonempty contexts, the literature on #58 in
issuecomments 7085933986 and 7086100959, the three bridges, and the reframing towards the ⊗ rule).
Not posted.*

**Evidence labels.**
- *Lean (name)*: a declaration of `Probe/V0SoundnessScope.lean` (namespace
  `ProbeV0SoundnessScope`, this run), or of an earlier probe or the library where named.
  `Probe/V0SoundnessScopeAxioms.lean` prints the axioms: every new headline fact depends on
  `propext`, `Classical.choice`, `Quot.sound` at most. No `sorry`, no `native_decide`, no new
  axiom; `bash research/c3/check.sh` passes at this branch's head.
- *Computation*: `research/c3/tools/sequent_partitions.py`, exhaustive at the level of partitions,
  run as `python3 research/c3/tools/sequent_partitions.py --max-leaves 6 --dd-leaves 5 --lemmas
  --lemma-leaves 5 --control --wide-leaves 8` (about 30 seconds). Its docstring says what it does
  not establish: nothing about payloads.
- *Literature*: Ragot, Seiller, Tortora de Falco, *Linear Realisability over Nets: Multiplicatives*
  (CSL 2025, arXiv 2411.17486v1; "RST"), read here: §§1–6 and appendices E.2, E.3, F.1.
  Acclavio–Maieli (CSL 2020) and Maieli (APAL 2019) only as read on #58 by the coordinator.
- *By hand*: argued here only. *Open*: not settled.

## Scope

- **Universe.** `OU`, the reconstructed objective-instance universe with a site-only selection,
  narrower than ES2022's objective fragment after Def 2.2. Counting classes (`SingleClass`), the
  library's ray-injective execution, #292's linear base, stable sites.
- **Not the sources.** Not ES2022 Def 6.1, Def 6.13 or Thm 6.14 as printed. (V0) is experimental;
  (c), syntactic typing under `JoinsDual`, stays the established reconstruction.
- **Fragment.** Cut-free, MIX-free MLL, without units. Soundness only; completeness is not a
  target (Bridge 3).

## Summary

| Question | Verdict | Evidence |
| --- | --- | --- |
| 1. The statement | `∀ d : Derivation Γ, d.MixFree → osequent Γ d.oneVehicle`, the library's polarised vehicle; `typed_osequent` and `nested_osequent` are its instances | Lean (`typed_is_instance`, `nested_is_instance`); by hand for `identity_osequent_fused` |
| 2. The route | direct gluing (a′): a partition induction on the derivation plus a star-local payload law; fusion (a) adds obligations, and the rule-by-rule route (b) needs a class-level cut law that is open in `OU` | §§2, 5, 6 |
| 3. Falsification | no counterexample to the interpretation; every failure found refutes a proof strategy or uses an inadmissible test | by hand (§7); Computation (partition half); Lean (`free_test_ground`) |
| 4. Gaps | G1, G2, G4, G5 open, about 1200–2150 lines; G3 done | §8 |
| ⊗ law (reframing) | two context-free laws replace an interaction law: partition crossing (DR combinatorics) and star-local freeness | §5 |
| Pointing | not represented, and not needed for cut-free soundness | Computation; by hand (§4) |

## 1. The candidate statement

**The choices.**
- **Proofs.** The library's MIX-free derivations (`Derivation`, `Derivation.MixFree`), whose axiom
  links are placed by `Derivation.links`. Proof nets follow: a typed `CorrectMLL` linking is a
  MIX-free derivation's up to orientation and order (library:
  `exists_mixFree_derivation_of_correctMLL`). Recommended: state it for derivations; the proof-net
  form is a corollary (G7).
- **Vehicle.** `d.oneVehicle` (library, #350): one wire `[+s_u(X), −s_v(X)]` per axiom link,
  positive leaf first. Since `stableRay b ℓ` is `ray b ℓ X`, these are `OU`'s wires
  `[σℓ ℓ(X), !σℓ ℓ'(X)]`; (c) and (V0) share the vehicle.
- **Behaviour.** `osequent Γ`, the orthogonal of the pretensor of the formulas' tests at the root
  placement (`oplacedTests`).

**The statement** (open; by hand in §§2–3): for every `Γ` and every `d : Derivation Γ` with
`d.MixFree`, `osequent Γ d.oneVehicle`.

**Checks against earlier results.**
- **`Γc = ⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥`** (Lean: `dc`, `dc_mixFree`, `dc_vehicle`, `typed_is_instance`).
  `dc.oneVehicle = typedV` holds by `rfl`, so `typed_osequent` is the statement at `dc`.
- **`Γn`, the nested identity** (Lean: `dN`, `dN_mixFree`, `dN_vehicle`, `nested_is_instance`).
  `dN.oneVehicle = typedN` holds by `rfl`. `dN` uses a ⊗ with nonempty contexts on both sides and a
  ⅋ in a nonempty context.
- **`identity_osequent_fused`, every `C`** (by hand). The η-expanded derivation of `⊢ C, C^⊥` has
  the identity linking. Its vehicle presents `idVehicle C r₀ (swapRel 0 1)` up to star order and,
  at the negative leaves of `C`, the order of a wire's two rays. G6 would check this in Lean.

**Non-triviality.**
- **Crossed and mistyped linkings are rejected** (Lean: `crossed_rejectedO`, `mistyped_rejectedO`).
- **MIX is rejected** (by hand): against a union of tests, one per part, no link crosses, so two
  classes. This is `not_placed_append`'s argument; it needs each part to pass a test, which the
  statement gives.
- **At the partition level, every DR-incorrect linking fails** against a family of test
  partitions (Computation, below). The stellar converse is completeness and is not claimed.

## 2. The reduction for one test family: the analogue of `tree_glue` for sequents

`tree_glue` is about a test and a member of **one** formula at one address. A test of `⊢ Γ` is a
pretensor `T = T₁ ⊎ (… ⊎ (Tₙ ⊎ ∅))` of tests of the formulas, and there is no member. Its analogue
is a statement about `V ⊎ T` (by hand, from the Lean facts named):

- **2.1. Two-sided.** `V ⊎ T` is two-sided in the sense of `TwoSided` (`V0Partitions`).
  - `V` carries the member signs, and its star partition is the axiom partition `L` (one block per
    link).
  - `T` carries the test signs, and its star partition is `P_T = ∪ᵢ P_{Tᵢ}`, the union over the
    formulas, by `blocks_union`.
  - No ray has two partners (`PreTest.uniq` per formula; the formulas' sites are apart).
  - There is no link inside `T` (`PreTest.free`) and none inside `V` (one ray per leaf).
  - A vehicle ray `X` unifies with every test payload.
  - So the link graph of `V ⊎ T` is the bipartite multigraph `G(L, P_T)`.
- **2.2. Partition half.** `G(L, P_T)` is a tree whenever every `P_{Tᵢ}` lies in `W(Cᵢ)^⊥`
  (Lean: `test_orth`).
  - **The theorem** (by hand; Computation): for a MIX-free derivation, the axiom partition is
    orthogonal to `∪ᵢ Pᵢ` for every family `Pᵢ ∈ W(Cᵢ)^⊥`. By induction on the derivation (G1):
    - **ax**: a star graph;
    - **⅋**: a test partition of `A ⅋ B` splits into ones of `A` and `B` (Lean: `par_split`,
      `glue`);
    - **⊗**: lemma 3 (Lean: `tree_compose`, `tree_of_compose`) contracts each premise's context
      into `M₁ = L₁ ∘ P_Γ ∈ W(A)^⊥⊥` and `M₂ = L₂ ∘ P_Δ ∈ W(B)^⊥⊥`;
    - **the ⊗-closure** then gives `G(M₁ ∪ M₂, P)` a tree for every `P ∈ W(A ⊗ B)^⊥`, by the
      steps (b) and (c) of `thm_par` with the induction hypothesis replaced by `M₁`, `M₂`
      (by hand; Computation: 5489 cases up to 5 leaves), and lemma 3 (⇐) restores the contexts.
  - **What it uses** (the coordinator's requirement). The induction uses the generated family
    `W(C)` at its steps (fusions at ⅋ for the split, unions at ⊗ for the closure) and the
    orthogonals `W(C)^⊥`, `W(C)^⊥⊥`. It never uses the organisation type `O_C`, and assumes
    nothing about `W(C) = O_C`; they differ (Computation: `W(C) ⊊ O(C)` for 366 shapes up to 6
    leaves, the smallest `(X₀ ⊗ X₁) ⅋ (X₂ ⅋ X₃)`).
- **2.3. Payload half.** A tree is not enough (Bridge 3). The links are solved by one substitution
  per star from three facts:
  - **freedom** (Lean: `free_test_ground`). Every test star accepts any ground plain values at its
    negative leaves, jointly, and then gives ground plain values `i·r` at its positive leaves.
    Wires are free trivially;
  - **orientation**. Every link joins a `−` ray to a `+` ray. Let values flow from `−` to `+`:
    a test's ray at a positive leaf feeds a wire, and the wire feeds the dual test's ray at the
    negative leaf. On a tree this orientation has no directed cycle;
  - **solving** (by hand; G4). Process stars in that order. Each star receives ground values at its
    `+` rays, matches them by freedom, and emits ground values at its `−` rays. The values at the
    two ends of a link are of the same atom, as the linking is typed.
- **2.4. Class count.** A tree with a solving family, at most one partner per ray and a star
  reaching every star has exactly one correct saturated class (Lean: `tree_singleClass`, through
  the star-scoped iff of #360). This gives `OOneAt` and `osequent` (G5).

## 3. The three bridges

**Bridge 1: tests versus switchings. Verdict: a larger family, controlled by orthogonality.**
- **Per formula.**
  - Switchings are among the test partitions. Every switching partition of `C` lies in
    `W(C^⊥)` (by hand, induction: a switching ⊗ fuses root blocks, `W` any blocks; Computation to
    6 leaves). So it is the star partition of a generic member of `C^⊥`, a test of `C` (Lean:
    `ointerp_dual`), and lies in `W(C)^⊥` (Lean: `test_orth`).
  - The tests are strictly more from 4 leaves on. `Tx`'s partition `{u₀,u₂} {u₁,u₃}` is not a
    switching of `(X₀ ⊗ X₁) ⊗ (X₂ ⅋ X₃)` (Lean: `tx_test`).
  - They stay in the type of the switchings. On total partitions, `W(C)^⊥ = O_C^⊥` (the
    coordinator, by hand) and `O_C = (switchings)^⊥` (Acclavio–Maieli §1).
  - On the partial partitions that `OU`'s tests have, this is a computation only. Up to 5 leaves,
    `W(C)^⊥` equals the switchings' double orthogonal, except for the literal's empty test, and
    equals `O(C)^⊥`. Not proved, and not used.
- **Across formulas.** The tests of `⊢ Γ` are pretensors, so their partitions are unions over the
  formulas' disjoint leaves, exactly as the switchings of a sequent are.
  - For a total `L`, orthogonality to all unions of switchings passes to all unions of their
    closures, by lemma 3 applied formula by formula (by hand; the ⊗-closure is its instance).
  - G1 proves the needed case directly, from `W(Cᵢ)^⊥`.
  - Computation: for every sequent shape and matching up to 6 leaves, and on the 6851 shapes with
    8 leaves and at least two formulas of at most 4 leaves:
    - every DR-correct linking is orthogonal to every family of test partitions (2287 + 40464
      linkings, 24816 + 489984 families, no failure);
    - every DR-incorrect one fails against a family of switching partitions;
    - a weakened `W` breaks it (control).
- **The library's syntactic tests.** `switchingTest` (#337) and `polarisedTest` share one variable
  across a star.
  - In `OU` a switching-shaped test must rename its variables apart, as a generic twin does. By
    hand, `[+v₁(X), +v₂(X)]` is not a test of `X₁^⊥ ⊗ X₂^⊥`: against `[−v₁(1·a)] ⊎ [−v₂(2·b)]`
    it has no class.
  - So `Derivation.strictOneP_of_mixFree` (library) is the syntactic counterpart of the
    statement, in (c)'s universe, and is not an instance of it.

**Bridge 2: switching correctness versus stellar class structure.**
- **The structure.** For a correct proof and an admissible test family, `V ⊎ T` is two-sided with
  partitions `(L, P_T)` (§2.1), and `G(L, P_T)` is a tree (§2.2).
- **What that supplies to execution.** Acyclicity (`TwoSided.acyclic`), a star reaching every star
  (`TwoSided.reach`, with `test_holds`), and at most one partner per ray. These are all of
  `tree_singleClass`'s hypotheses except the solving family.
- **Library results that apply.**
  - DR for derivations (`Derivation.correctMLL`) and sequentialisation
    (`correctMLL_iff_mixFree_derivable`).
  - Switching tests (`correctMLL_iff_strictOneP_of_linking`, `Derivation.strictOneP_of_mixFree`,
    `switchingTest_linkConnected_iff`). These are the switching-test, shared-variable cases.
  - ES2022 Thm 4.31 (`ProofStructure.correctMLL_iff_passesTest`) tests through the roots' star,
    with the conclusions present (§4).
  - None of them needs re-deriving here; they do not cover arbitrary tests.
- **The partition reading is classical.** RST's Thm 40 (the DR criterion for cut-free nets as
  orthogonality of the daimon partition to every switching partition) and Prop 73 (cut-free
  interaction is orthogonality of daimon partitions) are the net-level forms. Here the vehicle's
  star partition plays the daimon partition.

**Bridge 3: from structural to semantic correctness.**
- **A switching tree alone does not give solvability.**
  - Lean: `U3_noClass`, `P3_not_solvable`. A tree whose links all unify and whose wire paths are
    each solvable alone, yet with no class. Its `B₃` is not a test (`B3_not_test`).
  - Library: `mismatch_no_diagram`.
- **Where the extra information comes from.** From the genericity of members at the atoms,
  forced on the tests by orthogonality (Lean: `rich_all`, `free_test`):
  - every `[−v(i·c)]`, `c` ground plain, is a member of `⟦Xᵢ^⊥⟧` (`negS_testO`), and `[+u(i·X)]`
    one of `⟦Xᵢ⟧` (`gens_memO`);
  - unions at ⊗ and renaming fusions at ⅋ keep these payloads independent leaf by leaf, so `WitF`
    has a witness with any prescribed ground payloads at every negative leaf (`rich_all`);
  - a test is jointly solved against it (`Iface.tests`' clause `Cons`, from `bridge` and
    `class_solution`). That is freedom.
  - Neither fusion (`WireFusion`) nor the generic twins alone supply it. Forcing supplies it, in
    its joint form `Cons`, against ground witnesses.
- **The sign asymmetry is the content.** Test payloads at positive leaves are constrained (they
  must meet `i·Y`); at negative leaves they are free. Values flow from the constrained side to the
  free side along every link, so correlations inside a star never meet a second constraint (§7,
  `Γ₃`).
- **Class counting** is then `tree_singleClass`: exactly one class, and finitely many.
- **Soundness and completeness stay apart.** Nothing here shows that a vehicle in `osequent Γ`
  sequentialises. The partition converse (Computation) and the library's switching-test iff are
  evidence for completeness, not a proof, and are not used.

## 4. Pointed partitions

The coordinator's hypothesis is confirmed for cut-free soundness; for cut it is plausible and
unchecked.
- **Not represented.** `OU`'s tests and members are located at leaf sites only (`OLocated
  (formulaSites C w)`), with no conclusion ray; `W(C)` is generated without pointing (fusion of
  any blocks).
- **Not needed.**
  - G1's induction uses only `W(C)` and its orthogonals.
  - For complete cut-free sequents, the unpointed leaf-partition reading of DR agrees with DR on
    the switching graphs with conclusion nodes, in all 34809 cases up to 6 leaves (Computation).
  - By hand: each conclusion lies in its component's block, and no edge attaches to it.
- **Where pointing lives.**
  - In generating switching partitions (a switching ⊗ merges root blocks; Acclavio–Maieli's
    Prop 44, as reported on #58). Orthogonality makes generation unnecessary.
  - In ES2022 §4's syntactic tests, whose result is the roots' star (library:
    `ProofStructure.correctMLL_iff_passesTest`). The located tests (#337) are leaf-located.
  - RST's Thm 40 uses `↑ⁱσS`, the initial positions above each conclusion of a switched net, which
    is unpointed.
- **Cut** (by hand, unchecked). Stellar cut wires dual atoms leaf by leaf, and lemma 3's
  contraction is unpointed, so the principal block should not be needed. Cut is not studied here.

## 5. The ⊗ step: the smallest interaction law

**RST's ⊗ step** (Thm 64, Appendix E.3, IND·2; read here). The user's reading is accurate.
- From `S₁ ⊩ Γ, A` and `S₂ ⊩ Δ, B` they get `S₁ :: γ ⊩ A` and `S₂ :: δ ⊩ B` for all
  `γ ∈ ⟦Γ⟧^⊥`, `δ ∈ ⟦Δ⟧^⊥`.
- The tensor union of the two lies in `⟦A ⊗ B⟧` by definition (Def 55).
- `S₁ :: γ + S₂ :: δ + ⊗ = (S₁ + S₂ + ⊗) :: (γ ∥ δ)` (Prop 48, the associativity of interaction,
  and Prop 121, interaction commuting with unrelated links).
- The definition of `≻` concludes, with density (Remark 50) and duality (Prop 51) as written
  out in IND·3.
- **No daimon in the ⊗ step.** The approximable basis is used only for the daimon base case
  (Prop 138). For MLL with axioms, Remark 89 gives adequacy for any basis with
  `⟦X^⊥⟧ = ⟦X⟧^⊥`.
- **IND·1 (⅋) and the comma.** Interaction with the context commutes with adding the ⅋ link
  (Prop 121); the comma is the functional composition `≻` (Def 49, Def 58).
- **What carries over to `OU`.**
  - Types as biorthogonals.
  - `⟦Γ⟧ = (⟦A₁⟧^⊥ ∥ ⋯ ∥ ⟦Aₙ⟧^⊥)^⊥` (Remark 81), which is `osequent`'s shape with `⊙` for `∥`.
  - Duality (Prop 56), as `ointerp_dual` (Lean).
  - "Tests of `A` are proofs of `A^⊥`" (Thm 77). In `OU` it is semantic: tests of `C` are the
    relocated members of `C^⊥` (Lean: `oitests_dual_reloc`).
  - RST's `tests(A)` (Def 74) are switching tests only, whereas `OU`'s are the whole orthogonal.
- **What unification changes.**
  - Prop 73's "interaction is partition orthogonality" becomes "one class iff partition tree and
    joint solvability".
  - Prop 48 has no class-level counterpart in `OU` (below).
  - Admissible tests carry payload constraints, which are the source of freedom.

**(c)'s ⊗ step does not port with `WireFusion` (by hand, from the library's statements).**
- **The step.** #350's `OneClassBasis.placed_tensor_of_tested` crosses `⟦B⟧`'s sites, then
  `⟦A⟧`'s, with `oneAt_cross`. That rests on the located elimination
  `eliminatesToOneWithin_of_universeAt` (#342), which merges the two stars of each foreign link
  and erases both rays (`MergeSetup`, `RawStar.mergeErasing`, `LinearAssociativity`).
- **What breaks in `OU`, exactly.**
  1. **The erasing merge drops the link's equation.** It is sound in (c) because at stable sites
     with variable payloads every diagram is correct (`LinearAssociativity`'s docstring). In `OU`
     the elimination's iff fails (by hand):
     - take `τ = [−a(0·X), +k(X)] ⊎ [−k(1·Y)]` at sites `{a, k}`, `M = {a}`, and
       `Φ = [+a(0·(0·Z))]`;
     - `τ ⊎ Φ` has no class: its only saturated diagram needs `0·Z = 1·Y`;
     - the erased merge `[−a(0·X)]` meets `Φ` in one class.
  2. **A unifying merge** (apply the link's MGU) needs the identification condition for a class
     bijection: `WireFusion`'s hypothesis, necessary by
     `WireFusionExamples.mismatch_changes_classes`. Whether one class (rather than the whole class
     set) survives without it is open.
  3. **`WireFusion` covers wires only**: a binary star whose one variable occurs in the fused ray.
     The crossings merge members of `⟦A⟧`, the tests of `A ⊗ B` and the context's tests, which are
     arbitrary stars with shared variables.
  4. **Acyclicity is not free in `OU`.** (c) gets it from finitely many classes
     (`RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic`, every cycle
     consistent at stable sites). In `OU` an inconsistent cycle has no class: e.g.
     `[+a(X), +b(X)] ⊎ [−a(Y), −b(g(Y))]` is linear and cyclic (by hand).
- **The law the port would need: CROSS (open).** For a behaviour `𝔅 = ⟦C⟧` at `Q`, `X` at `P ∪ Q`
  with `X ⊥ τ` for every `τ ∈ 𝔅^⊥`, and `w` at `Q ∪ R` with `b ⊥ w` for every `b ∈ 𝔅`, `P` and `R`
  apart: `X ⊥ w`.
  - This is `oneAt_cross` with `OU`'s orthogonality. The ⊗ step is two instances of it.
  - Unproved in `OU`, even for `𝔅` an atom; its (c) proof fails at items 1–4.

**The daimon analogue (pointer 2).**
- The generic witnesses play the daimon's static role. `Iface.gen` puts a generic member in every
  `⟦C⟧`, and `ointerp_dual` makes generic members of `C^⊥` tests of `C`. So (N), which #350's ⊗
  step asked for, holds in `OU` for every formula and address (by hand, from Lean).
- They impose nothing on payloads (`gen_cons`) and give the trees (`gen_tree`).
- They do not supply RST's Prop 48. Nor do they supply freedom, which needs the ground witnesses
  above. The daimon has no payload role; ground witnesses have no RST counterpart.

**Contextual execution invariance (pointer 3).**
- **Class-level form.** Let `X` and `w` have their private parts (`P`, `R`) eliminated
  component by component, each tree component replaced by one star under its own MGU. The
  conjecture is a bijection of correct saturated classes between `X ⊎ w` and the two eliminated
  constellations' union. Its hypotheses:
  - (H1) the private links form forests;
  - (H2) each component's equations are jointly solvable;
  - (H3) identification: every outside partner of an eliminated component stays dual under the
    component's MGU;
  - (H4) at most one partner per ray.
- **Falsification.**
  - Without H3 it fails (`WireFusionExamples.mismatch_changes_classes`: no class becomes two).
  - With multiplicities, staged execution fails outright (`MultiplicityCounterexample`, #192). It
    is repaired only on sets of entries, under H1′ and H2 (`rayInjectiveExecutionEntries_stages`).
  - Without H1, item 4 above.
- **In the soundness setting** (by hand). H1 holds by the partition theorem, H2 by the solving
  lemma, and H3 by freedom with the orientation. So this conjecture is a consequence of the two
  laws below, not a smaller law. In general it is open.

**The smallest law found: two context-free laws instead of an interaction law.**
- **Law P (partition crossing; classical combinatorics).** Lemma 3 with the ⊗-closure: the ⊗ step
  for test partitions (§2.2). The contexts enter only through the orthogonality of their test
  partitions, which lemma 3 contracts away.
- **Law S (star-local freedom solves trees; general).** Take a constellation with bounded support,
  at most one partner per ray and an acyclic dependency graph. Suppose every star, given values at
  its linked `+` rays, has a substitution matching them that sends its linked `−` rays to values,
  each value set fixed per site.
  - Then one substitution per star solves every link.
  - With a star reaching every star, there is exactly one class.
- **Why the ⊗ step then goes through with arbitrary contexts.** Freedom is a property of each star
  of each formula's tests, independent of the context and of the rule. The ⊗ rule adds no star
  and changes no star's freedom, so the induction runs only at the partition level (Law P). The
  payloads are solved once, globally (Law S).
- **Global unification consistency** is constructed: one solving family for all links at once,
  not composed from local solutions.
- **The class count is preserved exactly**: one class, by `tree_singleClass`.
- **No partial execution, merge, identification lemma or CROSS is used.**
- **Who supplies what.**
  - **The execution library.** `DependencyAcyclic` and its two-way contraction (behind lemma 3);
    one class from a star-scoped solving family on an acyclic, connected, at-most-one-partner
    constellation (#360's iff; probe `tree_singleClass`); presentation invariance.
  - **(V0).** Freedom (`free_test_ground`, Lean); test partitions in `W(C)^⊥` (`test_orth`,
    Lean); every test star holds a site (`test_holds`); `PreTest`; (N) from the generic members.
    The probe facts behind freedom are `class_solution` and `bridge`; lemma 3 (Lean,
    `MLLPartitions`) is OU-free.
  - **Genuinely unproved.** Law P's ⊗-closure and the induction (G1), Law S itself (G4), and the
    sequent glue (G2, G5). All by hand.

## 6. Routes compared

- **(a) Fusion.** Fuse every wire against `T` (iterated `WireFusion`, as for identity).
  - The fused constellation `T^L` puts dual test rays in direct contact. Its one class is the
    whole content:
    - its link graph is `G(L, P_T)` with the wires contracted, a tree exactly when `G(L, P_T)`
      is, which Law P gives;
    - its joint solvability is Law S's.
  - Unlike the identity case, `T^L` is not a test–member pair, so no orthogonality gives its class.
  - Fusion adds obligations and discharges none. Each wire's identification is a cross-formula
    `right_links`, true by hand from freedom and forcing. The coverage and the validity of the
    wire family must also be shown.
  - **The reduced statement** is not "the axiom partition is orthogonal to the tests'
    partitions". That is only its partition half, Danos–Regnier against types. The other half,
    joint solvability, has no Danos–Regnier counterpart.
- **(a′) Direct gluing (recommended).** §§2–5. Induction on the derivation at the partition level
  only; payloads once, star by star. No fusion, merge, or member of `⊢ Γ`.
- **(b) Rule-by-rule, as (c) and RST.**
  - The induction hypothesis is semantic membership. The ⊗ step needs CROSS twice, and the ⅋ step
    a closure through foreign sites, which is also an elimination.
  - `tx_no_compat` does not block (b). It blocks a different hypothesis, the transport of tests
    into witness families. (b) is blocked by the absence of CROSS.
  - `WireFusion` covers only the wire merges. `tree_glue` is a one-formula fact and does not reach
    the crossings.

## 7. Small sequents, falsification first

The leaves are `uᵢ` (of `Xᵢ`) and `vᵢ` (of `Xᵢ^⊥`). `T₀`, `T₁`, … are tests of the formulas in
order; `a`, `b`, … their stars.
- **`Γ₂ = ⊢ X₀ ⊗ X₁, X₀^⊥, X₁^⊥`**, `tensor (ax 0) (ax 1)`: a ⊗ with contexts `[X₀^⊥]` and
  `[X₁^⊥]`, both nonempty (by hand).
  - `T₀` is one star `a` with `−u₀(t₀)` and `−u₁(t₁)`, jointly solvable against `(0·Y, 1·Y)`
    (Lean: `tensor_test_shape`, `tside_joint`).
  - `Tᵢ₊₁` is one star `bᵢ` with `+vᵢ(sᵢ)`, `sᵢ` unifying with every plain term unifying with
    `i·Y` (Lean: `member_side`).
  - The tree is `b₀ — W₀ — a — W₁ — b₁`, oriented away from `a`. Ground `a`'s solution and the
    `bᵢ` accept it. One class.
  - Variables shared between `t₀` and `t₁` are harmless: both rays are outputs.
- **`⊢ X₀ ⅋ X₀^⊥`**, `par (ax 0)`: ⅋ on an axiom (by hand).
  - The tests' partitions are `∅`, `{l}`, `{r}`, `{l}{r}` (the block `{l, r}` would be a double
    link).
  - The wire carries zero to two pendant stars, oriented `l → r`. One class.
  - In Lean this is `typed_realised` plus the passage from the pretensor to its closure; not done.
- **`Γ₃ = ⊢ (X₀ ⊗ X₁) ⅋ X₂, X₀^⊥, X₁^⊥ ⊗ X₂^⊥`.** Three formulas; not an identity expansion.
  - **The derivation.** `ax 1` and `ax 2` (exchanged) give `⊢ X₁^⊥ ⊗ X₂^⊥, X₁, X₂`. A ⊗ with
    `ax 0` gives `⊢ X₀ ⊗ X₁, X₀^⊥, X₁^⊥ ⊗ X₂^⊥, X₂`: its contexts are `[X₀^⊥]` and
    `[X₁^⊥ ⊗ X₂^⊥, X₂]`, the second with two formulas. Exchanges, then a ⅋ in the context
    `[X₀^⊥, X₁^⊥ ⊗ X₂^⊥]`. The linking is `uᵢ — vᵢ`.
  - **The tests** (by hand, from Lean facts):
    - `T₀` is `left_shape`'s: a main star `a` with `−u₀`, `−u₁`, maybe a second star `a₂` with
      `−u₂` (Lean);
    - `T₁` is one star `b₀` with `+v₀` (Lean: `member_side`);
    - `T₂` is one star `b` holding `+v₁` and `+v₂`: its only test partition is `{v₁v₂}` (partition
      computation, with `test_orth`), and it is free (Lean: `free_test_ground`).
  - **The tree** is `b₀ — W₀ — a — W₁ — b — W₂ — a₂`. Values flow `a → b₀`, `a → b`, `a₂ → b`;
    without `a₂`, `W₂` is a source. One class.
  - **The attack.**
    - Take `T₀ = A₃` (Lean: `A3_test`), whose main star shares `X` between `0·(0·X)` and `1·X`.
    - Or sharper: `a = [−u₀(0·Y), −u₁(1·k)]` and `a₂ = [−u₂(2·k′)]` with ground `k ≠ k′`. Both
      are admissible (by hand: the members of `FL` are tests of `FR`, free at these leaves).
    - These are output correlations and harmless.
    - A failure needs an input correlation: `T₂ = [+v₁(1·Z), +v₂(2·Z)]` forces `Z = k = k′` and
      has no class. It is not a test, by the argument of Bridge 1 and as `B3_not_test` excludes
      `B₃` (by hand).
    - Admissibility bites exactly at input correlations.
- **`Γ₄ = ⊢ (X₀ ⊗ X₁) ⊗ X₂, X₀^⊥, X₁^⊥, X₂^⊥`**, `tensor (tensor (ax 0) (ax 1)) (ax 2)`. The outer
  ⊗'s left context `[X₀^⊥, X₁^⊥]` has two formulas (by hand).
  - `T₀` is one star with three outputs (its only test partition is one block).
  - The tree is a star with three wires. One class.
- **`Γn`** (Lean: `nested_osequent`, an instance by `nested_is_instance`) has a ⊗ with two
  nonempty contexts and a ⅋ in a nonempty context.
- **Computation.** Every shape above lies in the exhaustive partition check.

**Classification of the failures met.** None refutes the interpretation `osequent Γ d.oneVehicle`.

| Failure | Refutes | Kind |
| --- | --- | --- |
| `tx_no_compat` | transport of tests into witness families as an induction hypothesis | strategy |
| erasing merge in `OU` (§5, item 1) | porting (c)'s elimination, hence `oneAt_cross`'s proof | strategy |
| `mismatch_changes_classes`, `contraction_needs_identification` | merges without identification | strategy |
| `MultiplicityCounterexample` (#192) | staged execution counting multiplicities | strategy |
| `U3_noClass` | a raw constellation with an inadmissible `B₃` | neither (not a test) |
| shared-variable switching tests | reading #337's tests as `OU` tests | a difference, not a failure |

## 8. Gaps

| Gap | Statement | Status | Kind | Estimate (lines) | Reuses |
| --- | --- | --- | --- | --- | --- |
| G1 | Law P: for a MIX-free derivation at a placement, its axiom partition is orthogonal to `∪ᵢ Pᵢ`, `Pᵢ ∈ W(Cᵢ)^⊥` | by hand; Computation | general, OU-free | 500–900 | `tree_compose`, `tree_of_compose`, `par_split`, `glue`, `thm_par` (b)(c) |
| G2 | `d.oneVehicle ⊎ T` is two-sided with partitions `L` and `∪ blocks Tᵢ`; every star holds a site | by hand | OU-specific | 300–500 | `TwoSided.*`, `test_orth`, `test_holds`, `blocks_union`, `Derivation.isLinking` |
| G3 | freedom of test stars | **Lean** (`free_test_ground`) | OU-specific | done (~200) | `Iface.tests`, `WitF`, `rich` |
| G4 | Law S: acyclic, at most one partner, stars free on their `+` rays ⟹ `LinksSolvedByS` | by hand | general, OU-free | 250–450 | `DependencyAcyclic`; no Mathlib, so the well-founded order is built by hand |
| G5 | assembly: `osequent Γ d.oneVehicle` | by hand | OU-specific | 150–300 | `tree_singleClass`, `OU` of the union, `oplacedTests` unfolding, presentations |
| G6 | the η-derivation's vehicle presents `idVehicle C r₀ (swapRel 0 1)` | by hand (`rfl` for `dc`, `dN`) | OU-specific | 100–250 | `idVehicle_ref`, `binaryStar_swap` |
| G7 | the proof-net corollary | by hand | mixed | 100–200 | `exists_mixFree_derivation_of_correctMLL`, `LocatedOneClassOrientation` |

G1, G2, G4 and G5 come to about 1200–2150 lines, and G6 and G7 add 200–450: comparable to the
identity milestone. G3 is done.

**Open and not needed:** CROSS in `OU`; a unifying multi-star merge; the partial-partition
equalities of Bridge 1 in general; completeness; cut; ES2022's wider objective fragment.

## 9. Recommendation

- **Record on #58** (not posted; the user decides). In the reconstructed `𝒰ᵒ`:
  - the candidate statement is `osequent Γ d.oneVehicle` for MIX-free derivations, and
    `typed_osequent` and `nested_osequent` are its instances (Lean);
  - no counterexample was found; the failures met refute proof strategies or use inadmissible
    tests;
  - a test star is free at its negative leaves (Lean: `free_test_ground`). With the Danos–Regnier
    combinatorics of test partitions (by hand; exhaustive Computation), a sign-oriented solving
    lemma (by hand) gives soundness (by hand).
- **The ⊗ law.** Two context-free laws suffice: partition crossing (Law P) and star-local freedom
  (Law S). The rule-by-rule law CROSS, which (c)'s and RST's architecture needs, is open in `OU`,
  and its (c) proof fails at the erasing merge.
- **Next bounded steps.**
  1. G1 in Lean, beside `MLLPartitions`: the largest piece, classical in substance.
  2. G4, general.
  3. G2 and G5, the `OU` glue; then G6 and G7.
- **Promote later, after review.** G1 and G4 are OU-free. G3, G2 and G5 rest on `𝒰ᵒ`'s
  definitions.
- **The C3 plan.** No change is decided here. (V0) stays a research track; (c) stays the
  established reconstruction.

## 10. Relation to the literature

- **Classical.**
  - Partition orthogonality and the switching criterion: Danos–Regnier 1989; in partition form,
    Acclavio–Maieli 2020 (Def 2, and the §1 facts as reported on #58) and RST (Def 36, Thm 40).
  - Duality of organisations: Maieli 2019, as cited on #58.
  - Cut-free interaction as partition orthogonality: RST Prop 73.
  - Tests of `A` as proofs of `A^⊥`: RST Thm 77.
  - Rule-by-rule adequacy from associativity of interaction: RST Thm 64 and the realisability
    tradition.
  - Law P's content (DR against the types of the switchings) is classical in substance for total
    partitions.
- **Ours.**
  - Partial partitions, as tests and members need.
  - The derivation-indexed formulation (G1).
  - The stellar side: test partitions confined by `test_orth`; freedom from ground witnesses
    (`free_test_ground`); the sign-oriented solving (Law S); the class count.
  - The observation that, with unification, Law P must be paired with a payload law, and that a
    star-local one suffices.
- **A correction to the record** (agreed with the coordinator's issuecomment-7086100959): `W(C)`
  is not `O_C`. It is a proper subset from 4 leaves on, with the same orthogonal on total
  partitions; on partial partitions the equality is a computation only (Bridge 1).
