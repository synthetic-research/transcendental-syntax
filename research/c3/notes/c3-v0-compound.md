# C3 experiment: (V0) on `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥` (gates 2 and 3)

*2026-11-22. Base: main `82f49b5`, worktree `$S/f-v0b` (detached). Follows `c3-v0-experiment.md` (issuecomment-7076588946). This is an experiment only: no PR, nothing pushed, no comments, and no library module changed.*

**Evidence labels.**
- *Probe (name)*: `$S/f-v0b/Probe/V0Compound.lean` (1319 lines), namespace `ProbeV0C`. It imports the previous probe `Probe/V0Experiment.lean` unchanged, compiled to `$S/f-v0b/.probe/Probe/V0Experiment.olean`. To check it, run `$S/f-v0b/.probe/chk.sh`. There is no `sorry`, no `native_decide` and no new axiom, and the file compiles without warnings. `#print axioms` gives `propext, Classical.choice, Quot.sound` for every headline fact; `LinkPath.solvable_of_linksSolvedBy` uses only `propext`.
- *Lean (name)*: a declaration on main. *By hand*: argued here, not formalised.

**Scope.** This is a reconstruction (#58's label 6). It counts classes, uses the library's ray-injective execution, and works at stable sites with instance payloads (`IU`, `IOneAt`, `ineg`). It is not ES2022 Def 6.1, Def 6.13 or Thm 6.14 as printed.

## 1. Gate 2: a paired class interface for links that are not renamings

Both lemmas are generic: any signature, any selection `B`.
- **Paths of links** *(Probe: `LinkPath`, `LinkPath.Solvable`)*. A path is a sequence of stars `j₀ … j_n`, where the `k`-th link joins a ray of `j_k` to a dual ray of `j_{k+1}`. Each link is a dual pair, so it is pairwise unifiable by construction. `Solvable` means one term `x_k` per position solves all the links at once. It is the path-local form of `ExecutionMatching`'s `RawConstellation.LinksSolvedBy`.
- **How the two notions relate** *(Probe: `LinkPath.solvable_of_linksSolvedBy`)*. If some assignment `κ` on the stars satisfies `LinksSolvedBy`, every path is solvable, with `x_k = κ(j_k)`. So an unsolvable path rules out every `κ`. On a path through distinct stars the two notions coincide (by hand).
- **Negative lemma** *(Probe: `LinkPath.solvable_of_class`, `LinkPath.no_class`, `LinkPath.not_singleClass`)*.
  - Hypotheses: one variable per ray (`OneVariable`), at most one partner per ray (`AtMostOnePartner`), and the path's first star reachable from every star. That reachability is the only connectivity asked; there is no tree or acyclicity hypothesis.
  - Conclusion: every correct saturated ray-injective diagram solves the path.
  - So a jointly inconsistent path leaves **zero** classes: `¬ SingleClass`, and `FiniteClasses` holds with the empty list.
  - Proof: saturation follows links (`exists_vertex_of_reach`, `step_of_link`). These are `ProbeV0.edge_at_port` and `incident_of_dual`, restated for any signature and selection. The diagram's solution, read at the variable `0`, then gives the `x_k`. This generalises `ProbeV0.unif_of_class`, which handled one wire.
- **Positive lemma** *(Probe: `singleClass_of_solvedTree`, which is `ProbeV0.singleClass_iff` read right to left)*.
  - Hypotheses: `SupportBelow`, `AtMostOnePartner`, `DependencyAcyclic`, nonempty and connected (a tree), `OneVariable`, **and** some `κ` with `LinksSolvedBy κ`.
  - Conclusion: exactly one correct saturated class.
  - Solvability is a hypothesis. It is not derived from the tree.
- **A tree alone does not suffice** *(Probe: `mismatch_no_class`)*.
  - `MatchingExamples.ΦK g₁ g₂`, for `g₁ ≠ g₂`, is a tree (*Lean, `cut_dependencyAcyclic`*). It has one partner per linked ray and one variable per ray, and every link is a matching.
  - Its links have no solving assignment (*Lean, `mismatch_not_linksSolvedBy`*).
  - The negative lemma, applied to the path `0 → 1 → 2`, upgrades that to: **no correct saturated class at all**. The calibration only showed the absence of a solving assignment.
- **No dependence on the universe.** The gate-2 lemmas concern raw constellations and never mention `IU` or `InstanceAt`. They are unaffected by gate 1's ghost (non-objective) rays.

## 2. Gate 3: the compound test

**The compound interpretation is new and minimal.** The previous probe interprets only one axiom (`axiomPar'`). *Probe: `itensor`, `iinterp`, `itests`, `iplacedTests`, `isequent`* is #350's `OneClassBasis.interp`, `tests`, `placedTests`, `placed` and `sequent`, the same in shape. It uses `IU`, `IOneAt` and `ineg` in place of `𝒰`, `O¹` and `negOneAt`, and `Ω'_i` at each address.

**The setting.**
- Leaves: `u₀, u₁` for `X₀ ⊗ X₁` at root `r₀`, and `v₀, v₁` for `X₀^⊥ ⅋ X₁^⊥` at root `r₁`.
- Vehicles: `typedV = [+u₀,−v₀] ⊎ [+u₁,−v₁]` and `crossedV = [+u₀,−v₁] ⊎ [+u₁,−v₀]` (#350's `oneLinkingVehicle`).

**How the test of the sequent is built** *(Probe: `seqTest`)*. `T = tensorTest t₀ t₁ ⊎ (parTest s₀ s₁ ⊎ ∅)`, a member of `iplacedTests` as in #350.
- **⅋ part:** `[+v₀(s₀)] ⊎ [+v₁(s₁)]`, a leaf test at each leaf, assembled by union. It is **proved** to be a test of `X₀^⊥ ⅋ X₁^⊥` for generators `s₀ ∈ {X, 0·Y}`, `s₁ ∈ {X, 1·Y}` *(Probe: `parTest_mem`)*.
- **⊗ part:** the leaf tests `[−u₀(t₀)]` and `[−u₁(t₁)]` fused into one star `[−u₀(t₀), −u₁(t₁)]` whose two rays share the variable `0`. This is #307's `locatedTest_tensor` shape. Separate leaf stars cannot be tensor tests: the union would have two components.
- **That the ⊗ part is a test is a hypothesis `hT` in Lean, and holds by hand.**
  - *Lean support* *(Probe: `tensorTest_gens`)*: `[−u₀(0·U), −u₁(1·U)]` is orthogonal to all four generator pairs `{[+u₀(X)],[+u₀(0·Y)]} ⊙ {[+u₁(X)],[+u₁(1·Y)]}`.
  - *By hand:* it is orthogonal to all of `Ω'₀ ⊙ Ω'₁`. This uses the previous note's §2: a member is `[+ℓ(s), r⃗]` with `i·Z` an instance of `s`. Then `x = Z` fresh solves both links.
  - *Why the Lean proof stops there:* proving `hT` needs that classification, or a fusion law in `𝒰ⁱ`. The library's `singleClass_fuse` does not transfer, because a fused star's shared variable can make the joint equations unsolvable (§3).
  - *Lean:* the generic `[−u₀(U), −u₁(U)]` is **not** a test: it fails `(0·Y, 1·Y)` *(Probe: `genericTensor_not_test`)*.

**The class theorem behind both vehicles** *(Probe: `twoWires_singleClass_iff`, `twoWires_iu`)*.
- Both unions `T ⊎ V` present the five-star tree `U = [+v_A(s_A)] — W — [−u₀(t₀), −u₁(t₁)] — W — [+v_B(s_B)]` *(Probe: `typedEquiv`, `crossedEquiv`)*.
- `U` is in `𝒰ⁱ` at the four leaf sites, and is one class **iff** `JointSol t₀ t₁ s_A s_B`, that is, `∃ x`, `t₀[x] ≤ s_A ∧ t₁[x] ≤ s_B`. The ends' variables are kept apart.
- Right to left, by the positive lemma. The tree facts come from a stable proxy: star fusion of two copies of #350's `oneAt_linkGen` (*Lean, `singleClass_fuse`*).
- Left to right, by the negative lemma on the path through all five stars.
- So *(Probe: `typed_iff`, `crossed_iff`)*: typed passes `T` iff `JointSol t₀ t₁ s₀ s₁`. Crossed passes `T` iff `JointSol t₀ t₁ s₁ s₀`, with the ends swapped.

**Verdicts.**
- **The discriminating test** is `T* = [−u₀(0·U), −u₁(1·U)] ⊎ ([+v₀(0·Y)] ⊎ [+v₁(1·Y)] ⊎ ∅)`.
- **Crossed fails `T*`** *(Probe: `crossed_fails_disc`)*.
  - The union is a tree in `𝒰ⁱ`. Every link (`+u₀(X)`–`−u₀(0·U)`, `−v₁(X)`–`+v₁(1·Y)`, …) is pairwise unifiable.
  - Yet it has **no** class: on `[+v₁(1·Y)] — W_{u₀,v₁} — [−u₀(0·U), …]` the wire's `X` would be both `1·_` and `0·_`.
- **Crossed rejected** *(Probe: `crossed_rejected`)*: `hT → ¬ isequent Γ crossedV`. This is conditional on `hT` only, which is by hand as above.
- **Typed passes `T*`** *(Probe: `typed_passes_disc`)*.
- **Typed passes the natural family** *(Probe: `typed_passes_gens`)*: with the ⊗ part `[−u₀(0·U), −u₁(1·U)]`, typed passes all four generator choices at the ⅋ leaves.
- **Crossed against the same family** *(Probe: `crossed_gens_iff`)*: crossed passes exactly the choice `s₀ = s₁ = X`, and fails the other three.
- **Compound transport, for these shapes** *(Probe: `genPair_iOneAt_iff` against `typed_iff`)*. Take the ⊗ part against a pair placed at the u-sites, with the leaf links pairwise unifiable. It is one class under exactly the same `JointSol` as the typed linking against the ⅋ pair at the v-sites. So typed passes `T` iff the ⊗ part passes the relocated pair, for one-ray leaves with one-variable payloads.

**A finding (by hand, from the iff).**
- With one-variable payloads, crossed rejection always factors through **one wire path** (test star — `W_{u₀,v₁}` — `[+v₁(s₁)]`). Over `Ω'` the only members are `[+ℓ(s), r⃗]` with `i·Z ≤ s` (by hand), so they cannot pin the shared variable.
- So the crossed linking fails here because its wires are mistyped. Its joint inconsistency has the single-axiom shape (`mistyped_rejected`), reached through the tensor test's indices.
- No test of this sequent was found where each wire path is consistent alone but the shared variable makes the paths jointly inconsistent. An argument that the generators cannot produce one is sketched by hand above, and the full test space is not excluded.

**Proved and not proved.**
- **Proved in Lean:**
  - the two gate-2 lemmas and `mismatch_no_class`;
  - the exact one-class condition for both linkings, for all one-ray, one-variable leaf payloads;
  - crossed rejected, given `hT`;
  - typed accepted on `T*` and on the generator family;
  - the par part is a test;
  - the ⊗ part against all generator pairs.
- **By hand:** `hT`, i.e. that `[−u₀(0·U), −u₁(1·U)]` is a test of `X₀ ⊗ X₁`.
- **Not attempted:** typed against *every* compound test. It needs gate 1 and the compositional laws.

**Gate 1's ghost rays (coordinator's question).**
1. **What does not depend on non-objective rays.** Every ray the gate-3 constellations use is objective: `ray b ℓ t` with a plain payload. So the class theorems (`twoWires_singleClass_iff`, `genPair_iOneAt_iff`) and the rejection of `T*` (`crossed_fails_disc`) do not depend on the relaxed `InstanceAt`. Rejection by the concrete test is unaffected.
2. **What does depend on the universe:**
   - membership in `𝒰ⁱ`, `parTest_mem` and `tensorTest_gens`, through `IU` and `Ω'`;
   - `hT`'s by-hand argument, through the members of `Ω'`. Ghost rays have a plain head, so they cannot link the test's coloured rays. I expect `hT` to be unaffected, but I have not checked it.
3. **Under the objective restriction (by hand, not re-run in Lean).**
   - Every constellation above stays in the restricted universe.
   - `parTest_mem` and `tensorTest_gens` use only `A ⊆ A^⊥⊥` and classes of objective constellations, so the same proofs go through.
   - Gate 2 is unchanged.

## 3. Recommendation

- **Gate 2 is ready to promote.** Promote `LinkPath` with `solvable_of_class` and `no_class`, together with `singleClass_of_solvedTree`, as one library lemma pair next to `ExecutionMatching`. Add `mismatch_no_class` to `MatchingExamples`. The cost is small:
  - the proofs reuse `LinksSolvedBy`, the `ProbeV0` component argument and the saturation lemmas;
  - the only new piece is `step_of_link`.
- **On #58, record:**
  - with the minimal compound interpretation, (V0) separates the typed and crossed linkings of `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥` on a concrete test;
  - the separation is proved in Lean, except that the tensor part being a test is by hand;
  - the rejection has the single-axiom shape, through a tree whose links are pairwise unifiable but jointly inconsistent.
- **The next bounded step is `hT` in Lean.** Either prove the §2 member classification for `Ω'`, under gate 1's objective restriction, or prove an `𝒰ⁱ` fusion law conditional on joint solvability. This is the gap between "a test of the generators" and "a test of the sequent".
- **No change to the C3 plan.** (c), syntactic typing under `JoinsDual`, stays the next PR, and (V0) stays a research track. Nothing here decides that fork.
