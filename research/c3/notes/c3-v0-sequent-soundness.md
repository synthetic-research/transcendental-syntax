# C3 experiment: cut-free MLL soundness in `𝒰ᵒ`, in Lean

*2026-11-22. Branch `research/c3-v0-sequent-soundness` (never merged), from `465051e`, which merges
every earlier result. Formalises route (a′) of `c3-v0-soundness-scope.md` (posted on #58 as
issuecomment-7086538373), gaps G1, G4, G2, G5, then G6 and G7. Not posted.*

**Evidence labels.**
- *Lean (name)*: a declaration of `Probe/MLLSequentPartitions.lean` (namespace
  `ProbeMLLSequentPartitions`, no stellar universe), `Probe/OrientedSolving.lean`
  (`ProbeOrientedSolving`, no stellar universe) or `Probe/V0SequentSoundness.lean`
  (`ProbeV0SequentSoundness`), or of an earlier probe or the library where named.
  `Probe/V0SequentSoundnessAxioms.lean` prints the axioms: every headline fact depends on
  `propext`, `Classical.choice`, `Quot.sound` at most. No `sorry`, no `native_decide`, no new
  axiom; `bash research/c3/check.sh` builds everything and audits every probe, and passes at this
  branch's head.
- *Computation*: none new. The scoping study's partition check (`sequent_partitions.py`) is the
  evidence that G1 replaces.
- *By hand*: argued here only. *Open*: not settled here.

## Scope

- **The universe.** `OU`, the reconstructed objective-instance universe with a site-only
  selection, narrower than ES2022's objective fragment after Def 2.2. Counting classes
  (`SingleClass`: exactly one correct saturated class), the library's ray-injective execution,
  #292's linear base, stable sites.
- **Not the sources.** Not ES2022 Def 6.1, Def 6.13 or Thm 6.14 as printed, and not the thesis.
  (V0) is experimental; (c), syntactic typing under `JoinsDual`, stays the established
  reconstruction.
- **Fragment.** Cut-free, MIX-free MLL without units, in the library's calculus (`Derivation`,
  `Derivation.MixFree`); the vehicle is the library's polarised one (`Derivation.oneVehicle`, #350).
  Soundness only.
- **Equalities.** `osequent` is membership of a pre-behaviour, invariant under presentation
  (`osequent_of_equiv`). G6 is a presentation equivalence of constellations. G7 is for the vehicle
  of the oriented linking `orient Γ L`, which presents the vehicle of a derivation whose linking is
  `L` up to orientation and order (`LinkEquiv`, `Derivation.oneVehicle_orient`).

## Verdicts

| Milestone | Verdict | Evidence |
| --- | --- | --- |
| 1. G1, the partition theorem for MIX-free derivations (Law P) | **holds** | Lean (`links_tree`, `linking_tree`), commit `b815534` |
| 2. G4, oriented solving on acyclic constellations (Law S) | **holds, for general constellations** | Lean (`solve_oriented`), commit `34b0d95` |
| 3. G2 and G5: `sequent_osequent` | **holds for every MIX-free derivation** | Lean (`sequent_osequent`), commit `393504b` |
| 4. Checks: `typed_osequent`, `nested_osequent`, G6, G7 | **all hold as corollaries** | Lean (`typed_osequent_seq`, `nested_osequent_seq`, `identity_osequent_seq`, `correctMLL_osequent`), commit `b112412` |

The by-hand proof went through in Lean with no gap. The deviations, none of which weakens a
statement, are listed below.

## The statements

**Milestone 1** (Lean, `ProbeMLLSequentPartitions`; checks with auto-bound implicits off). With
`linkPart L` the axiom partition (one block `{u, v}` per link) and `TestFamily N Θ P` the test
partitions of a placement (a union of one partition `Pᵢ` of each formula's sites with
`Orth N (Wit Cᵢ wᵢ) Pᵢ`, ending with the empty partition):

```lean
theorem links_tree {N : Nat} : ∀ {Γ : List Formula} (d : Derivation Γ), d.MixFree →
    ∀ (Θ : Placement), Θ.map Prod.fst = Γ → PlacedApart Θ →
      (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) → ∀ P : Part, TestFamily N Θ P →
        Tree N (linkPart (d.links Θ)) P
theorem linking_tree {Γ : List Formula} (d : Derivation Γ) (hm : d.MixFree) {N : Nat}
    (hN : ∀ ℓ, placedSites (rootPlacement Γ 0) ℓ → ℓ.key < N) {P : Part}
    (hP : TestFamily N (rootPlacement Γ 0) P) : Tree N (linkPart d.linking) P
```

**Milestone 2** (Lean, `ProbeOrientedSolving`; checks with auto-bound implicits off). For any
signature, selection `B` and constellation `Φ`, with inputs `In` and admissible values `Adm` on
references; `Solves … k f θ` says that `θ` sends star `k`'s linked inputs to the values `f` and its
linked outputs to admissible values; the conclusion is `ProbeV0Obj.LinksSolvedByS Φ B κ`, written
out:

```lean
theorem solve_oriented {N : Nat} (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B)
    (hac : DependencyAcyclic Φ B) (In : Nat × Nat → Prop) (Adm : Nat × Nat → Term σ → Prop)
    (horient : ∀ a b, Φ.LinkedRefs B a b → (In a ↔ ¬ In b))
    (htrans : ∀ a b, Φ.LinkedRefs B a b → ¬ In a → ∀ t, Adm a t → Adm b t)
    (hfree : ∀ k, (Φ k).isSome → ∀ f : Nat → Term σ,
      (∀ q, In (k, q) → HasPartner Φ B (k, q) → Adm (k, q) (f q)) →
        ∃ θ, Solves Φ B In Adm k f θ) :
    ∃ κ : Nat → Nat → Term σ, ∀ {i j : Nat} (s : IndexedRay Φ i) (s' : IndexedRay Φ j),
      Dual B s.value s'.value →
        Term.subst (κ i) (Term.underlying s.value) = Term.subst (κ j) (Term.underlying s'.value)
```

**Milestone 3** (Lean, `ProbeV0SequentSoundness`):

```lean
theorem sequent_osequent {Γ : List Formula} (d : Derivation Γ) (hm : d.MixFree) :
    osequent Γ d.oneVehicle
theorem union_oneClass {Γ : List Formula} (d : Derivation Γ) (hm : d.MixFree)
    {T : RawConstellation signature} (hT : oplacedTests (rootPlacement Γ 0) T) :
    OOneAt (placedSites (rootPlacement Γ 0)) d.oneVehicle T
```

**Milestone 4** (Lean, `ProbeV0SequentSoundness`):

```lean
theorem typed_osequent_seq : osequent Γc typedV
theorem nested_osequent_seq : osequent Γn typedN
theorem eta_vehicle (C : Formula) :
    (etaDer C).oneVehicle.PresentationEquivalent (idVehicle C r₀ (swapRel 0 1))
theorem identity_osequent_seq (C : Formula) : osequent [C, C.dual] (idVehicle C r₀ (swapRel 0 1))
theorem correctMLL_osequent {Γ : List Formula} {L : Links} (hne : Γ ≠ []) (hL : IsLinking Γ L)
    (hd : ProofLikeStructure.JoinsDual Γ L) (hc : (structureOf Γ L).CorrectMLL = true) :
    osequent Γ (oneLinkingVehicle (orient Γ L))
```

`typed_osequent_seq` is `dc_vehicle ▸ sequent_osequent dc dc_mixFree` and `nested_osequent_seq`
`dN_vehicle ▸ sequent_osequent dN dN_mixFree`. `identity_osequent_seq` re-derives
`identity_osequent_fused` and `identity_osequent_all` (Lean, `V0WireIdentity`, `V0Partitions`).

## The proof in Lean

### G1: the partition half (`MLLSequentPartitions`, `OU`-free)

- **The objects.** `linkPart L x y`: `x` and `y` are ends of one link of `L` (Lean,
  `linkPart_append`: a concatenation is a union). Its domain is the placement's sites
  (`linkPart_dom`) and it is a partition (`linkPart_isPart`), both by induction on the derivation.
- **The induction** (`links_tree`):
  - **ax** (`ax_tree`): lemma 3 (`tree_of_compose`, kept site `u`) contracts the leaf `v`:
    `H({u, v}, P₂)` has at most one link, and `{u, v} ∘ P₂` is the one block `{u}`, a tree with any
    `P₁` on `u` (`tree_single_site`).
  - **⅋** (`par_orth_split`): `MLLPartitions`' lemma 2, packaged from `thm_par`'s part (a):
    `P₀ ∈ W(A ⅋ B)^⊥` is `P_A ∪ P_B`, `P_A ∈ W(A)^⊥`, `P_B ∈ W(B)^⊥`; the premise's placement takes
    them (`union_assoc`).
  - **⊗** (`tensor_step`), with the context's test partition split by the premises
    (`testFamily_append`):
    - contraction (lemma 3, `tree_compose`): `M₁ = L₁ ∘ R₁` is orthogonal to every `Q ∈ W(A)^⊥`,
      `M₂ = L₂ ∘ R₂` to every `Q ∈ W(B)^⊥`;
    - the ⊗-closure, `thm_par`'s steps (b) and (c) with `M₁`, `M₂` for the induction hypothesis:
      `P₀ ∘ W₂ ∈ W(A)^⊥` for each `W₂ ∈ W(B)`, so `G(P₀, M₁ ∪ W₂)` is a tree; then
      `P₀ ∘ M₁ ∈ W(B)^⊥`, so `G(P₀, M₁ ∪ M₂)` is a tree;
    - restoring the contexts, two applications of lemma 3 (⇐): `R₂` with kept sites `¬ S₂`, where
      `(L₁ ∪ L₂) ∘ R₂ = L₁ ∪ M₂`, then `R₁` with `¬ S₁`, where `(L₁ ∪ M₂) ∘ R₁ = M₁ ∪ M₂`. A
      component apart from the rest contracts to itself (`comp_union_apart`), keeps the forest
      (`forest_union_apart`) and the non-empty blocks (`noEmpty_union_apart`).
  - **exchange** permutes the placement (`testFamily_swapAt`, `placedSites_perm`); **MIX** does not
    occur.
- **What it uses.** `W(C)` (`Wit`) and its orthogonals only, and the library's calculus,
  placements and sites: no organisation type, no stellar universe.

### G4: the payload half (`OrientedSolving`, `OU`-free)

- **No directed cycle** (`not_feeds_upstream`). A chain of links from an output to the next star's
  input (`Feeds`, `Upstream`) is a non-backtracking walk (`upstream_walk`): a traversal arriving by
  an input and the next leaving by an output use different rays. A directed cycle would be a closed
  walk, which `DependencyAcyclic` excludes.
- **A potential** (`pot`, `pot_lt`): the number of stars below `N` upstream of a star; it
  increases strictly along every link, from the output's star to the input's (`countP_lt`).
- **The substitutions**, by well-founded recursion on the potential: star `k`'s substitution is
  chosen (`Classical.epsilon`) to `Solves` the values its inputs receive from their partners
  (`partner`), whose substitutions come first. By induction on the potential, freedom makes the
  choice succeed (`htrans` makes the received values admissible), and each link is solved at its
  input (`AtMostOnePartner` identifies the partner).

### G2: the sequent frame (`V0SequentSoundness`, `OU`-specific)

- **Signs and literals of a placement** (`psg`, `PLit`, `AtomAt`): the member sign of the formula
  holding a site (`psg_at`, `psg_lit`), the literal at a site unique for apart placements
  (`entry_unique`, `litAt_unique`, `plit_unique`, `atomAt_unique`).
- **The tests** (`seqTest_facts`, by induction on the placement): a test `T` of `⊢ Γ` is a test
  side at the placement's sites with the member signs (`PreTest`, from each formula's
  `Iface.tests` with `preTest_congr` and `PreTest.union`), in `𝒰ᵒ` (`OU_disjointUnion`); its
  partition of the test-sign rays is in `TestFamily` (`blocks_union`, `blocks_congr`, `test_orth`);
  each star holds a test-sign ray (`test_holds`).
- **The vehicle** (`vehicle_vside`, `vehicle_blocks`, `vehicle_holds`, `vehicle_payload`): each link
  joins a positive leaf of `Xᵢ` to a negative leaf of `Xᵢ^⊥` (`links_lit`, by induction, as #321's
  `links_typed`); the root linking's ends are distinct (#315's `IsLinking`, `leafVertices_nodup`),
  so the vehicle is a vehicle side; its star partition is the axiom partition; its payloads are `X`.
- **Two-sided** (`twoSided_vt`, from `gl_links`): the links of `V ⊎ T` are the vehicle's ray and the
  test's opposite ray at one site, dual because `X` unifies with every payload. So the tree of G1
  (`linking_tree`) gives `DependencyAcyclic` and reach (`TwoSided.acyclic`, `TwoSided.reach`).
- **Inputs and admissible values** (`PosRef`, `AdmRef`): the positive rays, and the underlying term
  with a ground plain payload `i·g` for the atom `Xᵢ` at the ray's site. Dual objective rays have
  opposite signs and one site (`posRef_orient`, `admRef_trans`).
- **Freedom.**
  - A wire `[+u(X), −v(X)]` passes the value `i·g` it receives at `u` to `v`, the link being typed;
    with no partner at `u` it gives `i·0` (`wire_free`).
  - A test star (`test_free`): G3 (`free_test_ground`) is for one global ground `g`, at a whole
    test; `free_seq` lifts it to the pretensor. For one star, `g` extends the values the star
    receives (chosen per site); the values received at one site agree, since a linked ray of the
    test has the test sign (`linked_test`) and the test side has one such ray per site
    (`PreTest.uniq`), and the atom at a site is unique. Different stars use different `g`.

### G5: the class count

`union_oneClass`: `solve_oriented` gives one substitution per star; `tree_singleClass` (Lean,
`V0Tree`) gives exactly one class and finitely many, so `V ⊎ T ∈ 𝒰ᵒ` with one class
(`OOneAt`). `sequent_osequent` adds `V ∈ 𝒰ᵒ` (`OU_vside`).

### Checks (G6, G7)

- **G6** (`etaDer`, `etaDer_links`, `eta_equiv`, `eta_vehicle`): the η-expanded derivation of
  `⊢ C, C^⊥` (axioms at the atoms; at `⊗` the tensor of the expansions then the par of the duals; at
  `⅋` the tensor of the exchanged expansions then the par) is MIX-free. Its links are one per leaf,
  atom first, in leaf order (`etaLinks`). Its vehicle presents `idVehicle C r₀ (swapRel 0 1)` star
  by star, the identity at a positive leaf and `binaryStar_swap` at a negative one.
- **G7** (`correctMLL_osequent`): `exists_mixFree_derivation_of_correctMLL` gives a MIX-free
  derivation whose linking is `L` up to orientation and order, and `Derivation.oneVehicle_orient`
  presents its vehicle as `oneLinkingVehicle (orient Γ L)`.

## Deviations from the by-hand plan

None weakens a statement.
- **G1's objects.** Test partitions are a recursive family (`TestFamily`, one partition per entry,
  ending with the empty partition), not an indexed union; the axiom partition is a block relation
  (`linkPart`), whose domain and partition property are proved by induction on the derivation,
  not read off `IsLinking`.
- **G1's axiom case** is lemma 3 with two one-site partitions, not a direct star-graph argument.
- **G1's ⊗ step.**
  - The forest `H(L₁, R₁)` and its non-empty blocks come from lemma 3 at one partition of
    `W(A)^⊥`, obtained from `P₀` (`P₀ ∘ W₂`, step (b)); likewise for `B`. Not assumed.
  - "Lemma 3 (⇐) restores the contexts" is two applications, one context at a time, and needs the
    contraction of a union with a component apart from the rest (four new lemmas).
- **G4** is stated for acyclic constellations, connected or not, with abstract inputs and
  admissible values on references. It adds a transfer hypothesis (`htrans`: an admissible value
  at an output is admissible at the input it is linked to), which the plan's "the two ends of a
  link are of the same atom" supplies. The topological order is a potential with well-founded
  recursion. Values are underlying terms, as in `LinksSolvedByS`; freedom is asked only at
  occurring stars and linked rays.
- **G2's signs** are a Boolean function of the placement (`psg`), not read through `seqLabel`.
- **G6** needed no reordering of stars: the η-expansion's links come in leaf order; only a wire's
  two rays at a negative leaf are exchanged (the scoping note allowed both).
- **G7** is stated for the oriented vehicle `oneLinkingVehicle (orient Γ L)`: the polarised vehicle
  of `L` itself is presented only when `L` is already oriented.
- **Size.** About 2030 lines (835 for G1, 254 for G4, 942 for G2, G5, G6 and G7), within the
  scoping note's 1400–2600 for all seven gaps.

## Open, and not claimed

- **Completeness**: that a vehicle in `osequent Γ` sequentialises. Not studied.
- **MIX**: its rejection is by hand only (the scoping note, `not_placed_append`'s argument), not
  formalised here; `sequent_osequent` asks `MixFree`.
- **Cut**, units, and ES2022's wider objective fragment. Not studied.
- **CROSS** in `𝒰ᵒ` (`oneAt_cross` with `OU`'s orthogonality), the rule-by-rule route (b): open,
  and not needed by route (a′).
- **The converse inclusions** (every union of `W(A)^⊥` and `W(B)^⊥` in `W(A ⅋ B)^⊥`; generic twins'
  partitions in `W(C)`), and the agreement of `DependencyAcyclic` with "no cycle" for finite
  multigraphs: open, not needed.
- **ES2022 Def 6.1, Def 6.13, Thm 6.14 as printed**, and the thesis: not claimed.

## Recommendation

- **Record on #58** (not posted; the user decides). In the reconstructed `𝒰ᵒ`, for every
  MIX-free cut-free derivation of the library's calculus, its polarised vehicle lies in `⟦⊢ Γ⟧ᵒ`
  (Lean: `sequent_osequent`). `typed_osequent`, `nested_osequent` and identity soundness for every
  `C` are instances (Lean), and so are proof nets, through the library's sequentialisation (Lean:
  `correctMLL_osequent`).
- **The ⊗ law.** The two context-free laws of the scoping note suffice, as stated there: partition
  crossing (Law P, `links_tree`) and star-local freedom (Law S, `solve_oriented`). CROSS is not
  used.
- **Promote later, after review.** `MLLSequentPartitions` and `OrientedSolving` use only library
  notions and check with auto-bound implicits off; nothing in the library uses them yet.
  `V0SequentSoundness` rests on `𝒰ᵒ`'s definitions (`OU`, `PreTest`, `Iface`), which are not in
  the library.
- **The C3 plan.** No change is decided here. (V0) stays a research track; (c) stays the
  established reconstruction.
