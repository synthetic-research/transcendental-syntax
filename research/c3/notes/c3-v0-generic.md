# C3 experiment: one generic connective step for (V0) in `𝒰ᵒ`

*2026-11-22. Worktree `$S/f-generic` (detached at main `11db7e4`). Follows `c3-v0-nested.md` (issuecomment-7080349040 and its correction). Experiment only: no PR, nothing pushed, no comments, no library module changed.*

**Evidence labels.**
- *Probe (name)*: `$S/f-generic/Probe/V0Generic.lean` (about 2300 lines), namespace `ProbeV0Generic`. It imports `Probe/V0Nested.lean` and the earlier probes, all unchanged.
  - To check it: `$S/f-generic/.probe/chk-g.sh Probe/V0Generic.lean` (the f-generic copy of `chk.sh`, whose path still names `f-nested`). The earlier `.olean`s are in `$S/f-generic/.probe/Probe/`.
  - No `sorry`, no `native_decide`, no new axiom, no warnings.
  - `Probe/V0GenericAxioms.lean` prints the axioms. Every headline fact below gives `propext, Classical.choice, Quot.sound`.
- *Probe-prev (name)*: a declaration of `V0Nested.lean` or earlier. *Lean (name)*: on main. *By hand*: argued here only.

## Scope

- **The universe.** `OU` is the *reconstructed objective-instance universe*: selected site rays `±ℓ(t)` with plain `t`, plus uncoloured padding. It is **narrower** than ES2022's objective fragment (the restriction after Def 2.2), which also allows prefix rays of other colours.
- **The claim.** Everything here is about `OU`, with counting classes, the library's ray-injective execution, #292's linear base and stable sites. It is not ES2022 Def 6.1, Def 6.13 or Thm 6.14 as printed.
- **Status.** (V0) is a serious but experimental research direction; (c), syntactic typing under `JoinsDual`, remains the established reconstruction.
- **Direction.** The interface gives *necessary* conditions on tests. It does not claim that its witnesses are all the members, nor that the conditions characterise the tests. There is no proof-net (vehicle) induction.

## The interface (Probe: `Iface`, `GenSide`, `Twin`, `OneOff`, `Typed`, `Cons`, `Iface.tests`)

`Iface M S σ Wit` is defined for a behaviour `M` at sites `S`, whose members carry the sign `σ ℓ` at `ℓ`. `Wit W G` pairs a witness `W` with its generic twin `G`.
- **(i) Structural.** Each `G` is a `GenSide`: one ray per site of `S`, variable payloads that are distinct inside a star, and any star partition. Several generic members, with different partitions, may serve different witnesses.
  - **On tests** (Probe `Iface.tests`). Every test `T ∈ M^⊥` is a `PreTest`: at most one opposite ray per site, padding allowed, rays optional, `T = ∅` allowed where orthogonality permits.
  - `G ⊎ T` is a tree (acyclic) in which every star reaches every star.
- **(iii) Observational.** Each witness `W ∈ M` is a `Twin` of its `G`: the same stars and sites, any plain payloads. For each ray of `W`, a `OneOff` member carries that payload alone (`G` elsewhere). These members are the witnesses of the constraints.
- **(ii) Constraint, derived on every test from (iii)** (Probe `Iface.tests`):
  - `Typed W T`: each ray of `T` unifies, on its own, with `W`'s ray at its site. It comes from the one-off members by **`forcing`**: otherwise `G`'s solution still solves `W₁ ⊎ T`, its one class makes it connected, and the missing link of the tree `G ⊎ T` would close a cycle (**`cut_edge`**).
  - `Cons W T`: one substitution per star, on **both** sides, makes every pair of opposite rays equal. Variables shared inside a witness star or a test star get one value. It comes from orthogonality to `W` by **`bridge`**: on a typed twin of a generic member, `OOneAt W T ↔ Cons W T`.
  - **The two directions of `bridge`.** (⇒) is **`class_solution`**: a one-class tree is solved by one substitution per star, via #151's `TreeComponent.vertex_injective`. (⇐) is Probe-prev `tree_singleClass`.

## The `⊗`/`⅋` step: proved, generic in `A` and `B` (Probe)

- **`Iface.tensor`.** Interfaces of `A` at `SA` and `B` at `SB`, with `SA`, `SB` disjoint, give one of `A ⊗ B = (A ⊙ B)^⊥⊥` at `SA ∪ SB`.
  - The witnesses are unions (`WitT`); the one-off members are unions with the other side's generic member.
  - Nothing is assumed of `A`'s or `B`'s tests.
- **`Iface.par`.** The same data, with non-empty sites, give one of `A ⅋ B = (¬A ⊙ ¬B)^⊥` (`ppar`, which is `ointerp`'s `par` clause).
  - The witnesses are **fusions** `fuse W₁ a W₂ b` (`WitP`), for **any** star `a` of `W₁` and `b` of `W₂`. These are the different partitions.
  - In the fused star, `A`'s variables are renamed `x ↦ 2x` and `B`'s `x ↦ 2x+1`.
- **The key gluings.**
  - **`fuse_glue_gen`.** The fused generic member is orthogonal to every `tA ⊎ tB`.
    - It is solved by the generic solution.
    - It is acyclic by the library's **`DependencyAcyclic.of_sides`** (*Lean*). Each half is acyclic by **`acyclic_transfer`**, from `G₁ ⊎ tA` and `G₂ ⊎ tB` (the library's `Contraction` with no internal colour); the halves meet only at the fused star.
    - It is connected through each half's tree.
  - **`fuse_glue`.** The fused witness is orthogonal to every `tA ⊎ tB`.
    - Typing transfers through the renaming.
    - The two halves' substitutions merge into one substitution for the fused star, and `bridge` concludes.
    - **This is the transport of constraints across sites with shared-variable consistency.** One star now carries `A`-site and `B`-site constraints, and the halves' witness stars keep their sharing.
- **No counterexample was found.** Every field of the interface is preserved.
- **Generality achieved.** Fully generic in `A` and `B`. With `Iface.atom` (`Ωᵒ_i` and `¬Ωᵒ_i`; witnesses are all one-ray members `[cℓ(w)]`), induction on *formulas* gives **`iface_all`** and **`tests_all`**:
  - every MLL formula at every address has an interface;
  - every test of it satisfies (i) and (ii), against the explicit witness families built by unions and fusions.

## Sanity check: earlier shape lemmas recovered (Probe)

- **`tensor_joint`.** From `iface01`, the `⊗` step on two atoms. A test star of `X₀ ⊗ X₁` holding `−u₀(t₀)` and `−u₁(t₁)` is jointly solvable against `(0·X, 1·X)`. This is Probe-prev `tside_joint`'s conclusion, as used by `tensor_test_shape`.
- **`left_joint`, `left_typed`, `left_exclusion`.** From `ifaceFL`, the `⅋` step over the `⊗` step. These are three clauses of Probe-prev `left_shape` for `(X₀ ⊗ X₁) ⅋ X₂`:
  - the joint clause for a star holding `−u₀` and `−u₁`;
  - `t₂ ~ 2·X`;
  - no star holds `−uᵢ` with `−u₂` (`no_double` against the fused generic member `[+uᵢ, +u₂] ⊎ …`).
- **`right_joint`.** From `ifaceFR`. This is Probe-prev `kk_ground`'s conclusion for `(X₀^⊥ ⅋ X₁^⊥) ⊗ X₂^⊥`: for ground `g₀`, `g₁` and any plain `q₂ ~ 2·X`, each star maps `+v₀`, `+v₁`, `+v₂` to `0·g₀`, `1·g₁` and an instance of `q₂`.
  - `kk_ground` needs `right_shape`'s shape hypotheses (`split`, `cov`); `right_joint` needs none.
  - The witness `[−v₀(0·g₀), −v₁(1·g₁)] ⊎ [−v₂(q₂)]` carries an arbitrary transported payload `q₂`.
- **`B3_excluded`.** `V0Nested`'s Q3 witness `B₃` is not a test. The proof is `right_joint`'s joint clause, on `B₃`'s permitted-shape star `[+v₀(0·X), +v₂(2·X)]`, as in the correction to the nested note.
- **Not recovered.** `typed_osequent` and `nested_osequent` themselves need the vehicle gluing (below). The partition clauses of `left_shape` and `right_shape` (the "main star", `cov`) were not re-derived. By hand: they follow from the trees of (i) with the unfused generic members.

## Status of the gluing frame (by hand, from the proofs)

- **General execution structure** (any constellation, any colours), candidates for the library beside #359/#360:
  - `class_solution`;
  - `cut_edge`;
  - `acyclic_transfer`;
  - `no_double`;
  - `reach_mono` and `reach_map`;
  - with Probe-prev `tree_singleClass`, `acyclic_of_tree`, `star_solution`.
- **Reusable located-interaction semantics.**
  - **What it is:** `VSide`, `PreTest`, `Gl`, `gl_links`, `gl_partner`, `preTest_of`, `gl_solved`, `GenSide`, `Twin`, `OneOff`, `Typed`, `Cons`, `forcing`, `bridge`, `fuse` and its lemmas.
  - **What it uses:** rays `±ℓ(t)` at stable sites, and that every ray of a test is such a ray or inert (`OLocated`, through `dual_obj`).
  - **What it does not use:** the basis, `Ωᵒ`, or any formula.
- **Specifics of `OU`:**
  - the packaging into `OOneAt`/`oneg` (the conclusions of `gl_glue` and `bridge`, `OU_union`, `OU_fuse`);
  - `Iface` itself, stated with `oneg`;
  - the atom instances (`OΩ`).

  Transport to ES2022's wider fragment depends on `gl_links`: there, tests may carry other prefix colours.
- **Status.** Nothing is promoted here.

## What a full induction (over proof nets) would still need (by hand)

1. **Transport lemma.** A solved test of `C` at `u`, relocated through the wires, must be a *witness* of `C^⊥` at `v`. That needs two things:
   - witness families with arbitrary plain payloads at every atom. Negative atoms have them here; positive atoms only have `X` and `i·X`.
   - every test partition of `C` must be a witness partition of `C^⊥`: generated from atoms by unions and single-star fusions. This is open; I expect it from Danos–Regnier, but it is unchecked.
2. **Vehicle acyclicity.** Wires join each formula's test tree to the others at *several* stars, so `of_sides` (one meeting star) is not enough. The ranks or acyclicity must come from the linking's switching correctness.
3. **Grounding versus `Cons`.** `Cons` gives non-ground joint solutions. The nested proof grounded the `⅋`-side stars first; a general proof must decide where to ground.
4. **Universe.** Everything is in `𝒰ᵒ` (see Scope).

## Recommendation

- **Record on #58.** In the reconstructed `𝒰ᵒ`, the interaction interface (structural generic members, typed and jointly solved witnesses, one-off members) is preserved by `⊗` and by `⅋`, generically in the premises, in Lean (`Iface.tensor`, `Iface.par`). Hence every MLL formula has one (`tests_all`). The shared-variable transport is the fused gluing (`fuse_glue`). Clauses of the earlier shape lemmas are recovered from it, and `B₃` is excluded by the joint clause.
- **Next bounded step.** The transport lemma (item 1) for one connective, then re-derive `nested_osequent` from `tests_all` plus that lemma.
- **Promote later, after review.** The general execution facts above. The located frame waits until the transport lemma shows its final shape.
- **The C3 plan.** No change is decided here. (V0) stays a research track; (c) stays the established reconstruction.
