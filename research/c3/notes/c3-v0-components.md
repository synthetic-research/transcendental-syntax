# C3 experiment: the components of `M ⊎ T` for test–member pairs in `𝒰ᵒ`

*2026-11-22. Branch `research/c3-v0-components` (never merged), from `research/c3-v0-contraction`
at `96ca6f9`. Follows `c3-v0-contraction.md`, whose Open list asks whether `M ⊎ T` can have a
cycle in a component without a class. Not posted.*

**Evidence labels.**
- *Lean (name)*: a declaration of an earlier probe (`ProbeV0Obj`, `ProbeV0Nested`, `ProbeV0Tree`,
  `ProbeV0Generic`, `ProbeV0Transport`, `ProbeV0Ident`, `ProbeV0Coverage`, `ProbeV0Contraction`)
  or of the library. This study adds no Lean module; every name cited elaborates at `96ca6f9`.
- *Computation*: `research/c3/tools/components_partitions.py`, exhaustive at the level of star
  partitions; its docstring says what it does not establish. Run from the repository root:
  `python3 research/c3/tools/components_partitions.py --max-leaves 7 --lemmas --lemma-leaves 6
  --control`.
- *By hand*: argued here only. *Open*: not settled here.

## Scope

- **The universe.** `OU`, the reconstructed objective-instance universe with a site-only
  selection, narrower than ES2022's objective fragment after Def 2.2. Counting classes
  (`SingleClass`: exactly one correct saturated class), the library's ray-injective execution,
  #292's linear base, stable sites. Not ES2022 Def 6.1, Def 6.13 or Thm 6.14 as printed. (V0)
  stays experimental; (c) stays the established reconstruction.
- **The pairs.** A test `T ∈ oitests C w` and a member `M ∈ ointerp C w` of one formula `C` at one
  address `w`: the pairs of `JointlySolved` and `identity_glue`. Tests of sequents with several
  formulas, vehicles and cut are not studied.
- **The object.** The link graph of `M ⊎ T`: a vertex per star, an edge per link (a dual pair of
  rays), parallel edges kept. Components and cycles are its own; a double edge is a cycle
  (`DependencyAcyclic`, `no_double`).

## Verdicts

| Search | Verdict | Evidence |
| --- | --- | --- |
| (i) an acyclic component without a class, beside the class | **no admissible witness**, for every formula | by hand; the partition-level statement is exhaustive to 7 leaves (Computation) |
| (ii) a cyclic component (no correct covering) | **no admissible witness**, for every formula | the same |

Both rest on one statement (by hand). **For every `C`, `w`, test `T` and member `M`, the link
graph of `M ⊎ T` is a tree containing every star.** Its consequences are kept apart below. The
covering analysis (a cyclic component with one correct covering has infinitely many) is not
needed: admissible pairs have no cycle.

## The search space

- **Why star partitions suffice.** For an admissible pair, the links of `M ⊎ T` are fixed by where
  the two sides have their right-sign rays (step 1, from Lean facts). Payloads cannot remove a link
  (`right_links`) or add one (`no_new_links`, `PreTest.free`).
  - Both searches ask about the link graph: (i) needs a second component, (ii) a cycle. So the
    search runs over pairs of star partitions.
  - Payload patterns (variables, `i·Y`, ground constants, variables shared in a star) only decide
    which components carry a class. They are not enumerated.
- **Formulas.** Every formula shape with 1 to 7 leaves, with either connective at each node: 1, 2,
  8, 40, 224, 1344 and 8448 shapes, 10067 in all. Polarities and atom indices do not change
  partitions.
  - This contains the list planned for the study: `X₀ ⊗ X₁`, `X₀ ⅋ X₁`, their mixed-sign forms,
    `(X₀ ⊗ X₁) ⅋ X₂` and its dual, `(X₀ ⅋ X₁) ⊗ (X₂ ⅋ X₃)`, `(X₀ ⊗ X₁) ⅋ (X₂ ⊗ X₃)`.
- **Partitions.** Every partial partition of the leaves (52 at 4 leaves, 877 at 6, 4140 at 7), for
  tests and for members. A partition is kept when it is orthogonal to every generic witness of `C`,
  resp. `C^⊥` (step 2).
- **Pairs.** Every kept pair: 864 at 4 leaves, 406400 at 6, 12143104 at 7. None fails. The pair
  `(∅, ∅)` at a literal is outside the theorem and is never orthogonal: `∅ ⊎ ∅` has no class.

## Step 1. The link graph is the graph of two star partitions

Write `σ = sg C w` for the member signs and `S = formulaSites C w`.
- **Tests** (Lean: `Iface.tests` for `ifaceC C w`). `T` is a `PreTest T S σ`:
  - every ray is located or padding (`loc`);
  - at most one ray of the test sign `!σℓ` at each site, in all of `T` (`uniq`);
  - that ray unifies with no ray of `T` of sign `σℓ` there (`free`).
- **Members** (Lean: `ointerp_eq_oitests_dual`, then `Iface.tests` for `ifaceC C.dual w`, with
  `formulaSites_dual` and `sg_dual`). `M` is a test of `C^⊥`: at most one ray of the member sign
  `σℓ` at each site, unifying with none of `M`'s rays of sign `!σℓ` there.
- **Across** (Lean: `no_new_links`, `right_links`; the classification of links is `mt_link`'s,
  stated there inside a `WireFrame`).
  - A ray of `T` of sign `σℓ` and one of `M` of sign `!σℓ` never coexist.
  - `T`'s ray of sign `!σℓ` and `M`'s ray of sign `σℓ` always unify.
- **So** (by hand, from these and `dual_obj`):
  - the links of `M ⊎ T` are one per site `ℓ` at which `T` has its test-sign ray and `M` its
    member-sign ray, joining the two stars that hold them;
  - let `P_T` have one block per star `k` of `T`: the sites at which `k` holds the test-sign ray.
    Define `P_M` likewise;
  - the link graph is then `G(P_T, P_M)`: the bipartite multigraph with a vertex per block and an
    edge per site in both. A partition is written block by block: `{u₀,u₂} {u₁,u₃}` has two
    blocks;
  - the blocks are disjoint (`uniq`). They are non-empty, by step 2.

## Step 2. Generic witnesses bound the partitions

- **Witnesses** (Lean: `WitF`, `WitT`, `WitP`, `ifaceC`).
  - The generic twins of `WitF C w` are members of `C`, with one variable ray per site.
  - Their star partitions `W(C)`: one block at a literal; unions at `⊗`; at `⅋`, one block of each
    side fused, with **every** choice of the two blocks.
- **Trees** (Lean: `gen_tree`, packaged in `Iface.tests`). For each generic twin `G`, `Gl G T` is
  `DependencyAcyclic`, and every star reaches every star.
  - By hand: its link graph is `G(W, P_T)` (`gl_links`; a variable unifies with every payload).
  - `DependencyAcyclic` excludes every cycle of this multigraph, double edges included
    (`no_double`; the definition's docstring). So `G(W, P_T)` is a tree.
  - Every star of `T` reaches a star of `G`, so it has a test-sign ray.
- **The bounds.** For a set `𝒮` of partitions, `𝒮^⊥` is the set of partitions `P` such that
  `G(W, P)` is a tree for every `W ∈ 𝒮`. Then `P_T ∈ W(C)^⊥`. The same argument for `C^⊥` gives
  `P_M ∈ W(C^⊥)^⊥`.

## Step 3. The partition theorem (by hand; Computation to 7 leaves)

**Theorem.** For every formula `C`, every `P ∈ W(C)^⊥` and `Q ∈ W(C^⊥)^⊥`, not both empty,
`G(P, Q)` is a tree.

**Lemmas.**
1. **Literals.** `W(Xᵢ)` and `W(Xᵢ^⊥)` contain the one partition `{ℓ}`. Its orthogonal consists of
   `∅` and `{ℓ}`. The three pairs other than `(∅, ∅)` are trees.
2. **`⅋` tests split.** `W(A ⅋ B)^⊥` is the set of unions `P_A ∪ P_B` with `P_A ∈ W(A)^⊥` and
   `P_B ∈ W(B)^⊥`.
   - A block meeting both sides would meet the fused block of some fusion twice, a double edge.
     The Lean analogue on tests is `par_test_split`.
   - Without such a block, `G(fuse, P_A ∪ P_B)` is `G(W_A, P_A)` and `G(W_B, P_B)` glued at one
     vertex: a tree exactly when both are.
3. **Composition.** Let `L = L₁ ⊔ L₂`, with `Q` a partition of `L`, `X` of `L₁` and `Y` of `L₂`.
   - `H(Q, Y)` is the graph on the blocks of `Q` and of `Y`, with an edge per leaf of `L₂` in both.
   - `Q∘Y` has one block per component of `H`: the `L₁`-leaves of its `Q`-blocks, possibly none.
   - **Claim:** `G(Q, X ∪ Y)` is a tree iff `H(Q, Y)` is a forest and `G(Q∘Y, X)` is a tree.
   - Contracting the components of `H` in `G(Q, X ∪ Y)` gives `G(Q∘Y, X)`. No loop arises: every
     `L₁`-edge ends at an `X`-block, which is alone in its component. Contraction keeps the
     components, and the cyclomatic numbers of `H` and `G(Q∘Y, X)` add up to that of the whole.

**Proof.** Induction on `C`.
- The statement for `C` is the statement for `C^⊥` (`⊥` is symmetric and `C^⊥⊥ = C`), so the `⊗`
  step is the `⅋` step of the duals. Literals are lemma 1.
- Let `C = A ⅋ B`. Then `W(C^⊥)` is the set of unions `Y_A ∪ Y_B` with `Y_A ∈ W(A^⊥)` and
  `Y_B ∈ W(B^⊥)`. Let `P ∈ W(C)^⊥` and `Q ∈ W(C^⊥)^⊥`.
- (a) `P = P_A ∪ P_B` by lemma 2. `Q ≠ ∅`, since `G(∅, Y_A ∪ Y_B)` has at least two vertices and
  no edge.
- (b) Fix `Y_B`. For every `Y_A`, lemma 3 on `G(Q, Y_A ∪ Y_B)` gives two facts:
  - `H(Q, Y_B)` is a forest;
  - `Q∘Y_B ∈ W(A^⊥)^⊥`. It has a block, as `Y_B` has one. None is empty: an empty block would be
    an isolated vertex beside `Y_A`'s.

  By induction for `A`, `G(P_A, Q∘Y_B)` is a tree. By lemma 3 again, so is `G(Q, P_A ∪ Y_B)`.
- (c) Now `P_A` takes `Y`'s part. For every `Y_B`, lemma 3 on `G(Q, P_A ∪ Y_B)` gives that
  `H(Q, P_A)` is a forest and `Q∘P_A ∈ W(B^⊥)^⊥`. `Q∘P_A` has a block, since `Q ≠ ∅`, and no empty
  one, as in (b). By induction for `B` and lemma 3, `G(Q, P_A ∪ P_B)` is a tree. ∎

**Computation.**
- The theorem, exhaustively, for every shape up to 7 leaves. Every pair also covers every leaf.
- The proof's steps: `|W| = #⊗(C) + 1` up to 7 leaves; lemma 2, lemma 3 on every split of the
  leaves, and the residual steps (b) and (c), up to 6 leaves.
- **Negative control.** If a `⅋` fuses only the first block of each side, the check fails from 3
  leaves on: 16 pairs at 3 leaves, 880 at 4, 53056 at 5, each with a cycle. So the theorem rests on
  `WitP`'s every choice of blocks, and the check is not vacuous.

## Consequences, kept separate

Steps 1 and 2 place `(P_T, P_M)` under the theorem. They are not both empty, since `M ⊎ T` has a
class (`OOneAt`). So the link graph of `M ⊎ T` is a tree containing every star (by hand).

### Search (i): an acyclic component without a class

- **Verdict: no admissible witness, for every `C` and `w`.**
  - By hand: the link graph has one component, so nothing sits beside the class.
  - Computation: no pair of star partitions up to 7 leaves has a second component.
- **Consequence: `JointlySolved C w`, for every `C` and `w`** (by hand).
  - `class_solution` (Lean) gives one substitution per star solving the links of `M ⊎ T`.
  - Its hypotheses hold. Bounded support and at most one partner come from `OU`'s linear base;
    one class from orthogonality; acyclicity and reach from the tree, through a rank for
    `acyclic_of_tree`.
- **Hence identity soundness for every `C` in `𝒰ᵒ`** (by hand).
  - `identity_osequent C` gives `V_C ∈ ⟦⊢ C, C^⊥⟧ᵒ` from `JointlySolved C r₀`.
  - `nested_of_jointlySolved` would re-derive `nested_osequent`, which is already proved directly.
  - In Lean, `identity_osequent` stays conditional: `JointlySolved` is not proved there.

### Search (ii): a cyclic component

- **Verdict: no admissible witness, for every `C` and `w`.**
  - By hand: the link graph has no cycle.
  - Computation: no pair up to 7 leaves has one.
- **Consequence: universal acyclicity for the test–member pairs of one formula** (by hand). Every
  `M ⊎ T` is acyclic, so the acyclic census (classes as live components) applies to every such
  pair. With its one class, the census has one live component: the whole tree.

### A counting remark, independent of the induction

- **By hand, from Lean facts.**
  - `|W| = #⊗(C) + 1` for every `W ∈ W(C)`. So one generic tree gives
    `|P_T| = |∪P_T| − #⊗(C)`, and dually `|P_M| = |∪P_M| − #⅋(C)`.
  - Signed coverage (Lean: `side_cover`) gives `∪P_T ∪ ∪P_M = L(C)`.
  - Hence `#links = #stars − 1` for every admissible pair.
- **So** the link graph is connected exactly when it is acyclic.
  - A second component would force a cycle, so a witness of (i) would also be one of (ii).
  - The verdict on (ii) therefore covers (i), but each verdict stands on the theorem.

## Checks against earlier probes

The partition sets below are the tool's (Computation); the probes' facts are Lean, as named.

- **`FL = (X₀ ⊗ X₁) ⅋ X₂`.**
  - `W(FL)^⊥` consists of the two partitions `{u₀,u₁}` and `{u₀,u₁} {u₂}`: `left_shape`'s
    partition clause.
  - `W(FL^⊥)^⊥` is the set that `right_shape`'s partition clauses allow: every star holds `v₀` or
    `v₁`, never both, and `v₂` shares a star with one of them.
  - Every pair is a tree, as `c3-v0-contraction.md` found by hand for `Γn`.
- **`Tx`** (Lean: `tx_test`, `tx_no_compat`).
  - Its partition `{u₀,u₂} {u₁,u₃}` lies in `W(Cx)^⊥`, but in no witness family of `Cx^⊥`:
    transport fails there.
  - It still forms a tree with each of the four partitions in `W(Cx^⊥)^⊥`.
  - The theorem uses orthogonals of witness families, not the families, so the failure of
    transport does not reach it.
- **`B₃`** (Lean: `B3_excluded`). Its partition `{v₀,v₂} {v₁}` lies in `W(FR)^⊥`, yet `B₃` is not
  a test. Step 2's bounds are necessary conditions only; the theorem needs no more.

## Open

- **Lean.** The theorem and the glue of steps 1 and 2 are by hand. Formalising them is not cheap.
  - It needs partitions of sites, their bipartite multigraph and the contraction of its
    components.
  - It also needs `DependencyAcyclic` identified with acyclicity of that multigraph, in both
    directions: a cycle gives a closed non-backtracking walk, and a tree gives a rank for
    `acyclic_of_tree`. The definition's docstring calls the identification a standard fact, not
    formalised.
  - With them, `JointlySolved C w`, and so `identity_osequent`, would hold in Lean unconditionally.
- **Several formulas.** Tests of a sequent (`oplacedTests`), proof nets and cut are not studied.
- **Other universes.** ES2022 as printed and the wider objective fragment (other prefix colours)
  are not studied: step 1 uses `OU`'s `PreTest` and `gl_links`.

## Recommendation

- **Record on #58** (not posted; the user decides). The claim to record:
  - in the reconstructed `𝒰ᵒ`, for every MLL formula, the link graph of every test–member pair is
    a tree containing every star;
  - the evidence is by hand: `gen_tree`, `right_links`, `no_new_links` and a partition-level
    induction, checked exhaustively to 7 leaves;
  - hence no component without a class and no cyclic component;
  - `JointlySolved` holds, and with it identity soundness through `identity_osequent` (by hand).
- **The routes.** Both hypotheses hold by hand, so neither route is refuted:
  - the acyclic census needs every `M ⊎ T` acyclic;
  - the route through `JointlySolved` needs `JointlySolved`.

  The wire-fusion class injection is unaffected.
- **Next bounded step.** Choose one:
  - formalise the theorem with its glue, which gives `JointlySolved C w` in Lean for every `C`;
  - or first prove `JointlySolved FL r₀` from `left_shape` and the member shapes, which re-derives
    `nested_osequent` through `nested_of_jointlySolved`.
- **Promote later, after review.** Nothing yet. Steps 1 and 2 rest on `𝒰ᵒ`'s definitions, which
  are not in the library. Step 3 is pure combinatorics of MLL formulas and partitions, independent
  of `𝒰ᵒ`, but nothing in the library would use it yet.
