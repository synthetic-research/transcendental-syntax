# C3 experiment: the partition theorem and test–member trees, in Lean, for `𝒰ᵒ`

*2026-11-22. Branch `research/c3-v0-partitions` (never merged), from `research/c3-v0-components` at
`112a9f0`. Formalises the by-hand theorem and glue of `c3-v0-components.md`. Not posted.*

**Evidence labels.**
- *Lean (name)*: a declaration of `Probe/MLLPartitions.lean` (namespace `ProbeMLLPartitions`, no
  stellar universe) or `Probe/V0Partitions.lean` (namespace `ProbeV0Partitions`), or of an earlier
  probe or the library where named. `Probe/V0PartitionsAxioms.lean` prints the axioms: every
  headline fact depends on `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, no
  `native_decide`, no new axiom. `bash research/c3/check.sh` builds everything and audits every
  probe; it passes at this branch's head.
- *By hand*: argued here only. *Open*: not settled here.

## Scope

- **The universe.** `OU`, the reconstructed objective-instance universe with a site-only
  selection, narrower than ES2022's objective fragment after Def 2.2. Counting classes
  (`SingleClass`), the library's ray-injective execution, #292's linear base, stable sites. Not
  ES2022 Def 6.1, Def 6.13 or Thm 6.14 as printed. (V0) is experimental; (c) stays the
  established reconstruction.
- **The partition theorem is stated without `OU`** (`MLLPartitions`). It uses the library's MLL
  formulas (`Formula`), their leaf sites (`formulaSites`), partial partitions of the sites, and
  the library's `DependencyAcyclic` on a constellation built from two partitions. It checks with
  auto-bound implicits off. Only the glue (`V0Partitions`) uses `OU`.
- **The pairs.** A test `T ∈ oitests C w` and a member `M ∈ ointerp C w` of one formula `C` at one
  address `w`, as in `JointlySolved`. Tests of sequents with several formulas, other vehicles and
  cut are not studied.

## Verdicts

| Milestone | Verdict | Evidence |
| --- | --- | --- |
| 1. The partition theorem | **holds for every `C`** | Lean (`partition_tree`), commit `ab92783` |
| 2. The glue: `M ⊎ T` is a tree containing every star | **holds for every `C`, `w`, `T`, `M`** | Lean (`tree_glue`), commit `d3d6365` |
| 3. `JointlySolved C w` | **holds for every `C`, `w`** | Lean (`jointlySolved_all`), commit `4d385ba` |
| 4. Identity soundness | **holds for every `C`**; `nested_osequent` re-derived | Lean (`identity_osequent_all`, `nested_osequent_of_trees`), commit `1369662` |
| The counting remark (`#links = #stars − 1`) | by hand | not formalised |

The by-hand proof went through in Lean with no gap. The deviations are listed below; none weakens
a statement.

## The statements

**Milestone 1** (Lean, `ProbeMLLPartitions`). For every `C` and `w`, with `N` bounding the keys of
`C`'s sites:

```lean
theorem partition_tree {N : Nat} {C : Formula} {w : SequentVertex}
    (hN : ∀ ℓ, formulaSites C w ℓ → ℓ.key < N) {P Q : Part} (hP : IsPart P) (hQ : IsPart Q)
    (hPd : ∀ ℓ, P ℓ ℓ → formulaSites C w ℓ) (hQd : ∀ ℓ, Q ℓ ℓ → formulaSites C w ℓ)
    (hPo : Orth N (Wit C w) P) (hQo : Orth N (Wit C.dual w) Q) (hne : ∃ ℓ, Dom P Q ℓ) :
    Tree N P Q
```

**Milestone 2** (Lean, `ProbeV0Partitions`):

```lean
theorem tree_glue (C : Formula) (w : SequentVertex) (hT : oitests C w T) (hM : ointerp C w M) :
    DependencyAcyclic (M.disjointUnion T) selectStable ∧
      ∀ o o' : (M.disjointUnion T).Occurrence,
        (M.disjointUnion T).LinkReach selectStable o.val o'.val
```

**Milestones 3 and 4** (Lean, `ProbeV0Partitions`):

```lean
theorem jointlySolved_all (C : Formula) (w : SequentVertex) : JointlySolved C w
theorem identity_osequent_all (C : Formula) :
    osequent [C, C.dual] (idVehicle C r₀ (swapRel 0 1))
theorem nested_osequent_of_trees : osequent Γn typedN
```

`identity_osequent_all` is `identity_osequent C (jointlySolved_all C r₀)`, and
`nested_osequent_of_trees` is `nested_of_jointlySolved (jointlySolved_all FL r₀)`.

## Design (the choice among the brief's options)

- **Partition constellations, with walks throughout.** A pair of partitions is a constellation
  whose links are renaming links, so the library's tools apply. No counting formulation, and no
  general theory of cycles.
  - Acyclicity is the library's `DependencyAcyclic`.
  - Lemma 3's walk projection and lifting are the library's two-way contraction of tree
    components (`DependencyContraction`, `DependencyContractionLift`), instantiated once
    (`contraction`).
  - The transfers to `𝒰ᵒ` relabel references along stars with the same links (`acyclic_map`, the
    library's `Contraction` with no internal colour).
  - #301's merge lemmas are not used.
- **Block relations, not labellings.**
  - A partition is a partial equivalence relation on sites.
  - A star index is the key of a canonical member, chosen by Hilbert's `ε` from the block alone. So
    unions and contractions need no relabelling: a block keeps its index wherever its members
    are the same (`canon_congr`).
  - A ray's position is its site's key, so all partition constellations share one reference scheme.
- **Equalities of partitions** (`comp_fuse`, `realise`'s `blocks G σ = W`, `blocks_union`,
  `blocks_fuse`) are equalities of block relations, by function and propositional
  extensionality.

## The definitions (Lean, `ProbeMLLPartitions`)

- **Partitions** (`Part`, `IsPart`). A partial partition of the sites is its block relation: a
  symmetric, transitive relation on `StableSite`; its domain is the sites `x` with `P x x`. Blocks
  are non-empty by construction.
- **Operations.** `single ℓ` (the one block `{ℓ}`), `union P Q`, and `fuse P Q a b` (the block of
  `a` in `P` fused with the block of `b` in `Q`, the other blocks kept).
- **`W(C)`** (`Wit C w`). One block at a literal; unions at `⊗`; at `⅋`, `fuse W₁ W₂ x y` for any
  site `x` of `W₁` and any site `y` of `W₂`: every choice of the two blocks, as in `WitP`.
- **The bipartite multigraph `G(P, Q)`** is the dependency graph of the partition constellation
  `pc N P Q`.
  - One star per block, indexed by the key of a canonical member (`canon`, `bix`, chosen from the
    block alone).
  - The ray `+ℓ(X)` at position `ℓ.key` for each site `ℓ` of a block of `P`, `−ℓ(X)` for `Q`, and the
    uncoloured padding `X` at the other positions below `N`.
  - Its links are exactly the sites in both domains, between the site's two blocks, parallel links
    kept (`pc_dual`, `pc_left`, `pc_right`).
- **Trees** (`Tree N P Q`), three fields:
  - `Forest`: `G(P, Q)` is `DependencyAcyclic`, with no closed non-backtracking walk of positive
    length, so a double link is a cycle;
  - `Connected`: any two sites of the domains are joined through blocks (`BlockPath`);
  - `nonempty`: a site in one of the domains.
- **Orthogonals** (`Orth N 𝒮 P`): `Tree N W P` for every `W` in `𝒮`.

## The proof in Lean

### Step 3: the partition theorem (`MLLPartitions`)

- **Lemma 1, literals** (Lean: `thm_literal`). Any two partitions of a single site, not both empty,
  form a tree: at most one link gives a forest (`forest_of_subsingleton`). No orthogonality is
  used.
- **Lemma 3, composition.** The data is `Setting L₁ Q X Y`: `X` on `L₁`, `Y` off it. `Q ∘ Y` is
  `comp Q Y L₁`: the sites of `L₁` in `Q`'s domain, two in one block when joined through `Q` and
  `Y`.
  - **Acyclicity, both ways** (Lean: `forest_compose`). `Forest N Q (X ∪ Y)` holds exactly when
    `Forest N Q Y` and `Forest N (Q ∘ Y) X` hold. It is the library's contraction of tree
    components (`Contraction`, `Contraction.dependencyAcyclic`,
    `Contraction.dependencyAcyclic_of_lifts`).
    - The internal colours are the sites off `L₁`.
    - A block of `Q` or of `Y` goes to its component's block of `Q ∘ Y` (`cc`), and an external
      ray to its site's ray there (`cf`).
    - Lean: `contraction`, `lifts`, `connected`.
  - **Connectivity** (Lean: `connected_compose`, `connected_of_compose`), argued on sites. Each
    site of `G(Q, X ∪ Y)` projects to sites of `G(Q ∘ Y, X)` (`Proj`); joined sites have joined
    projections (`proj_main`).
  - **No empty block** (Lean: `noEmpty_of_connected`). A connected `G(Q, X ∪ Y)` with a site of
    `X`, or one of `L₁` in `Q`'s domain, has no component of `H(Q, Y)` outside `L₁`: such a
    component would have no link to the rest.
  - **Packaged** (Lean: `tree_compose` for (⇒), `tree_of_compose` for (⇐)):
    - (⇒) if `G(Q, X ∪ Y)` is a tree with a site of `X`, or one of `L₁` in `Q`'s domain, then
      `H(Q, Y)` is a forest, `Q ∘ Y` has no empty block, and `G(Q ∘ Y, X)` is a tree;
    - (⇐) a forest `H(Q, Y)`, no empty block and a tree `G(Q ∘ Y, X)` give a tree `G(Q, X ∪ Y)`.
- **Lemma 2, `⅋` tests split** (Lean: `par_split`, `glue`).
  - **The split.** A block of `P ∈ W(A ⅋ B)^⊥` meeting both sides meets the fused block of the
    fusion at its two sites twice: a double link (`no_double`).
  - **Each side is orthogonal to its witnesses.** If `G(fuse W₁ W₂ a b, P_A ∪ P_B)` is a tree, so
    is `G(W₁, P_A)`. This is lemma 3 with `Q` the fusion, since `fuse W₁ W₂ a b ∘ P_B = W₁`
    (`comp_fuse`). `fuse_comm` and `union_comm` give the other side.
- **The induction** (Lean: `thm_par`, `thm_dual`, `thm_all`).
  - The `⅋` step follows the note's (a), (b), (c).
  - In (b), lemma 3 (⇒) is used against each `Y_A`, then the statement for `A`, then lemma 3 (⇐).
  - In (c), the same is done with `P_A` contracted, against each `Y_B`, with the statement for `B`.
  - The `⊗` step is the `⅋` step of the duals: the statement for `C` gives the statement for `C^⊥`
    (`thm_dual`).

### Steps 1 and 2: the glue (`V0Partitions`)

- **Star partitions and two-sided constellations.**
  - `blocks Φ s` puts two sites in one block when one star of `Φ` holds the rays of sign `s` at
    both.
  - `TwoSided A B sA sB N` packages `A ⊎ B` with at most one ray of the given sign per site on each
    side, links exactly the pairs of such rays at one site, those pairs dual, and keys below `N`.
  - For such a constellation, the dependency graph is the bipartite multigraph of the two star
    partitions. Lean: `TwoSided.acyclic` (forest to acyclic) and `TwoSided.forest` (the converse),
    both through `acyclic_map`.
  - Lean: `TwoSided.reach` (connected, every star holding a site, to every star reaching every
    star) and `TwoSided.conn` (the converse).
- **Step 1** (Lean: `mt_links`, `twoSided_mt`). `M ⊎ T` is two-sided, `M` with the member signs
  `sg C w` and `T` with the test signs.
  - Same-side pairs do not unify (`PreTest.free`, for `T`, and for `M` as a test of `C^⊥`).
  - The wrong-sign pairs never coexist (`no_new_links`).
  - The right-sign pairs are dual (`right_links`).
- **Step 2** (Lean: `test_orth`, `member_facts`). `T`'s star partition is in `W(C)^⊥`, and `M`'s
  in `W(C^⊥)^⊥`.
  - **Realisation** (Lean: `realise`). Each `W ∈ W(C)` is the star partition of a generic twin `G`
    with `WitF C w G G`. The unions are `blocks_union`, and at `⅋` the fusion of the stars holding
    the two chosen sites is `blocks_fuse`.
  - `gen_tree` (in `Iface.tests`) makes `G ⊎ T` a tree, and `TwoSided.forest` and `TwoSided.conn`
    carry it to `G(W, P_T)`.
  - `M` is a test of `C^⊥` (`oitests_dual`), with the interface signs `!sg C w` (`polOK_dual`).
  - Every star of a test holds a ray of the test sign (Lean: `test_holds`): it reaches a star of a
    generic member, and a test's links are at its test-sign rays.
- **The tree** (Lean: `tree_glue`). The two partitions are not both empty, as `M ⊎ T` has a class
  (`SingleClass.nonempty`) and every star holds a site. `partition_tree` makes them a tree, and
  `TwoSided.acyclic` and `TwoSided.reach` bring it down to `M ⊎ T`.

### Consequences

- **`JointlySolved`** (Lean: `jointlySolved_all`). `class_solution` turns the tree's one class into
  one substitution per star.
  - Its support bound and at most one partner come from `OU`'s linear base, and the one class from
    `OOneAt`.
  - Acyclicity and reach come from `tree_glue`.
- **Identity soundness** (Lean: `identity_osequent_all`; the check: `nested_osequent_of_trees`).

## Deviations from the by-hand proof

- **Partitions are block relations**, so blocks are non-empty. The empty blocks that `Q ∘ Y` may
  have by hand (isolated vertices) are handled by an explicit condition, `NoEmpty`.
  - Lemma 3 (⇒) concludes it, under a side condition: `X` has a site, or `Q` has one in `L₁`.
  - Lemma 3 (⇐) assumes it.
  - The note's "none is empty: an empty block would be an isolated vertex beside `Y_A`'s" is
    `noEmpty_of_connected`.
  - In (c), `Q ≠ ∅` comes from `NoEmpty` in (b).
- **Trees are `Forest` and `Connected`** (no closed non-backtracking walk, and site-level
  connectivity), plus a site.
  - The by-hand reading is "connected with no cycle, a double edge a cycle".
  - That the two readings agree for every finite multigraph is not formalised (open, and not
    needed). `class_solution` needs `DependencyAcyclic`, which is what is proved.
- **Lemma 3's acyclicity uses the library's two-way contraction lemma**, not cyclomatic numbers.
- **Lemma 2's second half is derived from lemma 3** (`glue`, `comp_fuse`), not from "glued at one
  vertex". Only the inclusion used is proved, `W(A ⅋ B)^⊥ ⊆ {P_A ∪ P_B}` with
  `P_A ∈ W(A)^⊥` and `P_B ∈ W(B)^⊥`. The converse is not formalised (open, not needed).
- **Lemma 1 needs no orthogonality**: any two partitions of a single site, not both empty, form a
  tree.
- **`W(C)` is abstract.** Step 2 realises each abstract witness partition by a generic twin
  (`realise`). That every generic twin's star partition lies in the abstract `W(C)` is not proved
  (open, not needed).
- **No rank.** The note routes acyclicity through `acyclic_of_tree` with a rank. Here it comes
  from the partition constellation (`TwoSided.acyclic`), with no rank.
- **Positions are site keys**, so `N` must bound the keys of `C`'s sites (`keys_bounded`). This is
  an encoding parameter, harmless.
- **Names.** The site-level path and connectivity, first written `Joined` and `Conn`, are
  `BlockPath` and `Connected`: the library already has `TranscendentalSyntax.MLL.Joined` and
  `TranscendentalSyntax.MLL.Conn`, which shadowed them in the glue (commit `d3d6365`).
- **The counting remark** (`|W| = #⊗(C) + 1`, so `#links = #stars − 1`) is not formalised. It
  stays by hand.

## Relation to other work

- **`c3-v0-components.md`.** Its Open item "Lean" is settled here: the theorem and the glue are in
  Lean, and so is `JointlySolved C w` for every `C` and `w`. Its search verdicts (i) and (ii), no
  component without a class and no cyclic component, now hold in Lean through `tree_glue`.
- **`c3-v0-contraction.md`.** `identity_osequent` is no longer conditional in effect:
  `identity_osequent_all` discharges `JointlySolved`.
- **Another route.** The coordinator reports a second proof of unconditional identity soundness,
  on branch `research/c3-v0-wire-identity` (`identity_osequent_fused`). It goes through a library
  wire-fusion class bijection, without `JointlySolved`. Not checked here; `identity_osequent_all`
  is an independent cross-check by the `JointlySolved` route.

## Open

- The counting remark, in Lean.
- The converse inclusions: unions in `W(A ⅋ B)^⊥`, and generic twins' partitions in `W(C)`. Not
  needed.
- The general agreement of `DependencyAcyclic` with "no cycle" for finite multigraphs. Not needed.
- Several formulas (`oplacedTests`), proof nets and cut.
- ES2022 as printed and other universes. The glue uses `OU`'s `PreTest`, `gl_links`, `gen_tree`
  and `right_links`.

## Recommendation

- **Record on #58** (not posted; the user decides). In the reconstructed `𝒰ᵒ`, for every MLL
  formula, the link graph of every test–member pair is a tree containing every star (Lean:
  `tree_glue`), so every pair is jointly solved (Lean: `jointlySolved_all`) and identity soundness
  holds for every `C` (Lean: `identity_osequent_all`).
- **The partition theorem is `OU`-free** (Lean: `partition_tree`) and checks with auto-bound
  implicits off.
- **Promote later, after review.**
  - `MLLPartitions` uses only library notions and could be promoted, but nothing in the library
    uses it yet.
  - `V0Partitions` rests on `𝒰ᵒ`'s definitions (`OU`, `PreTest`, `GenSide`), which are not in the
    library.
