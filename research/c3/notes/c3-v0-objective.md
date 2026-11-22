# C3 experiment: (V0) in the objective instance-located universe (gates 1 and 3)

*2026-11-22. Base: main `82f49b5`, worktree `$S/f-v0obj` (detached). Follows `c3-v0-axiom-gate.md` and `c3-v0-compound.md` (issuecomments 7076981697, 7076981988). Experiment only: no PR, nothing pushed, no comments, no library module changed.*

**Evidence labels.**
- *Probe (name)*: `$S/f-v0obj/Probe/V0Objective.lean` (1443 lines), namespace `ProbeV0Obj`. It imports `Probe/V0AxiomRealised.lean` and `Probe/V0Compound.lean` unchanged, compiled to `$S/f-v0obj/.probe/Probe/*.olean`. To check it, run `$S/f-v0obj/.probe/chk.sh Probe/V0Objective.lean`.
  - No `sorry`, no `native_decide`, no new axiom, no warnings.
  - `#print axioms` gives `propext, Classical.choice, Quot.sound` for every headline fact below.
- *Probe-prev (name)*: a declaration of the earlier probes. *Lean (name)*: a declaration on main. *By hand*: argued here only.
- **Gate 2.** I used the probe copies on `82f49b5`, not #359's `ExecutionLinkPaths`; nothing here depends on which.

**Scope.** A reconstruction (#58's label 6): counting classes, the library's ray-injective execution, #292's linear base, stable sites. It is not ES2022 Def 6.1, Def 6.13 or Thm 6.14 as printed.

## 1. The universe `𝒰ᵒ_L`

**Source.** ES2022, just after Def 2.2: "in this paper, only rays with colours as prefix will be used, hence rays c(t₁, …, tₙ) such that c ∈ C and the terms tᵢ are uncoloured."

**Definition** *(Probe: `ObjAt`, `OLocated`, `OU`, `OOneAt`, `oneg`)*. `OU L Φ` holds when `Φ` is in `linearBase` and every ray of every star is one of:
- **a selected ray** `±ℓ(t)` (`ray b ℓ t`) with `L ℓ` and `PlainTerm t`. The payload may have any first-order structure and any variables, and no colour;
- **padding**: a `PlainTerm`, with no colour at all. Padding is never linked (`plain_not_selected`).

**Applies to everything.** `OOneAt` asks `OU` of the union, and `oneg` is `orthogonalIn OU OOneAt`. Every behaviour is built in `𝒰ᵒ`: the basis `Ωᵒ_i(ℓ) = {[+ℓ(X)], [+ℓ(i·Y)]}^⊥⊥` (`OΩ`), the tests `otests`, `otestsNeg`, the axiom `oaxiomPar` and the compound `ointerp`, `oitests`, `osequent`. So every member and every test is restricted.

**Relations to the earlier universes and to the library** *(Probe)*.
- `OU.iu`: `𝒰ᵒ ⊆ 𝒰ⁱ`.
- `OU.objective`: members are `RawConstellation.Objective` (*Lean*, thesis §48.7).
- `𝒰ᵒ` is **stricter** than "objective". A prefix ray coloured `c` or `t` (unselected colours) is objective but not admitted here: such a ray is neither a selected ray nor padding. This is a choice, stated here.

**What lies in it** *(Probe)*.
- the generators (`gens_OU`);
- the wire `W_{u,v}` (`wire_OU`);
- `T*`'s two parts (inside `hT_O` and `parTest_memO`);
- the typed union `T* ⊎ typedV` (`typed_passes_discO`).

**The ghost is excluded** *(Probe: `ghost_not_OU`)*: `ℓ°(+ℓ(l·X))` is neither a selected ray nor plain.

## 2. Gate 1: verdict, realised (Lean)

**Theorem** *(Probe: `typed_realised`)*. For all `i` and all `u ≠ v`, `oaxiomPar i i u v (wire u v)`.
- **The notion.** This is #350's `AxiomRealised` membership (`OneClassBasis.placed` at `[(Xᵢ,u),(Xᵢ^⊥,v)]`), with `OU`, `OOneAt`, `oneg` in place of `𝒰`, `O¹`, `negOneAt`.
- **What is tested.** The wire is tested against every `a ⊎ (b ⊎ ∅)`, where `a` is any test of `Xᵢ` at `u` (`¬Ωᵒ_i`) and `b` any member of `¬¬Ωᵒ_i` at `v`.

**The route: a direct gluing theorem** *(Probe: `glue_oneClass`)*. `A ⊎ (M ⊎ B)` is in `𝒰ᵒ_{ℓ₁,ℓ₂}` and has one class under these hypotheses:
- `M = [c₁ℓ₁(w₁), c₂ℓ₂(w₂)]` with `ℓ₁ ≠ ℓ₂`;
- `A` and `B` are **sides** (`Side`): every star sits at one index, the one ray of the opposite sign (the "special" ray) is at one reference, and no ray of the other sign unifies with it;
- `B` is non-empty (`A` may be empty);
- some `α`, `μ`, `β` (one substitution per star) satisfy `t_A[α] = w₁[μ]` and `w₂[μ] = t_B[β]`.

The four obligations:
1. **At most one partner at each wire end** (`glue_links`, giving `AtMostOnePartner`).
2. **No other link.** No link joins `A` to `B` (`cross_site`). No link lies inside a side (`side_internal`). No link joins the two rays of `M` (`mid_dual`). `glue_links` lists the links: exactly `A*–M₀` and `M₁–B*`.
3. **A compatible solution** (`LinksSolvedByS` with `α`, `μ`, `β`).
4. **Exactly one class**, from the positive lemma with star-scoped solutions (`singleClass_iffS`). Acyclicity comes from `acyclic_of_grading` (grades 0/1/2), and connectivity through `M`.

**Several variables per star** *(Probe: `LinksSolvedByS`, `diagramsCorrect_of_linksSolvedByS`, `classes_componentsS`, `singleClass_iffS`, `finiteClasses_of_acyclicS`, `acyclic_of_singleClassS`)*.
- Each star gets its own substitution `κ i : Nat → Term`. It preserves the sharing of variables within the star. `OneVariable` is dropped.
- The two obligations stay separate:
  - **Correctness**: every diagram is solved by `fromTerm o (κ (vertex v) x)`.
  - **Class counting**: the library's component argument (`componentClassOf`, through `eraseUnlinked`) carries saturation.
- No general substitution framework was built.

**The classification lemmas used** (only the necessary direction, not a full classification of the behaviours):
- **Tests** *(Probe: `side_of_orth`, `test_side`)*. Orthogonality to `[+u(X)]` makes a test a side with negative special ray: no star, or one star with exactly one `−u(t)` and no positive ray unifying with `t`. Padding and other positive rays are allowed. `[+u(i·Y)]` adds that `t ~ i·Y`.
- **Members** *(Probe: `member_side`, `member_side_of`)*.
  - Orthogonality to `[−v(X)]` and to `∅` makes a member one star with exactly one `+v(s)`. Negative rays and padding are allowed, but none unifies with `s`.
  - The tests `[−v(t)]`, for **every plain** `t ~ i·Y` (`negS_gensTestO` and `pair_oneAt`, any variables), give `t ~ s`.
- **Joint solution.** Take `t` from the test. If the test is empty, `side_empty` replaces `t` by `X`.

**No counterexample:** none exists in `𝒰ᵒ`, since the theorem is universal.

**Atom discrimination also holds in `𝒰ᵒ`** *(Probe: `mistyped_rejectedO`)*: for `i ≠ j` and `u ≠ v`, `¬ oaxiomPar i j u v W`.

## 3. Gate 3: `hT` proved, crossed rejection unconditional (Lean)

**`hT` in `𝒰ᵒ`** *(Probe: `hT_O`)*. `[−u₀(0·U), −u₁(1·U)]` is a test of `X₀ ⊗ X₁` at `r₀`.
- **The route: the member classification, not closure transport.**
  - Members of `Ωᵒ_i` are sides with positive special ray `+uᵢ(sᵢ)` (`member_sideΩ`).
  - The ground test `[−uᵢ(i·g)]`, with `g = r`, forces `sᵢ[βᵢ] = i·g`.
  - So `U := g` solves both links, and `glue_oneClass` applies with `M` the tensor star (`tensorTest_eq`, `listStar_two`).
  - `A^⊥ ⊆ A^⊥⊥⊥` then lifts orthogonality to `Ωᵒ_0 ⊙ Ωᵒ_1` up to the test of `X₀ ⊗ X₁`.
- **Closure transport was not attempted.** The direct route made it unnecessary. #345's pole-free inner-closure and between lemmas were not used. The obstacle of differing site universes was neither met nor solved.

**Crossed rejection without `hT`** *(Probe: `discTest_memO`, `parTest_memO`, `crossed_rejectedO`)*. `¬ osequent Γc crossedV` holds. The failing test is `T*`. Its failure is Probe-prev `crossed_fails_disc` (a class count), with `OU.iu`.

**Typed passes `T*` in `𝒰ᵒ`** *(Probe: `typed_passes_discO`)*.

**Which discrimination this shows.**
- `mistyped_rejectedO` is **atom discrimination**.
- `crossed_rejectedO` also fails through **one** wire path, `[+v₁(1·Y)] — W_{u₀,v₁} — tensor star`: the wire is mistyped, reached through the tensor test's indices (as found in `c3-v0-compound.md`).
- So **no compositional discrimination is shown**: no assembly of individually consistent wires is rejected.

## 4. What carries over from gates 2–3

- **Unchanged: class counts of concrete constellations** (Probe-prev). These do not mention the universe:
  - `twoWires_singleClass_iff`, `typed_iff`/`crossed_iff` (their `SingleClass` halves), `crossed_fails_disc`;
  - `typed_passes_gens`, `crossed_gens_iff`, `genPair_iOneAt_iff`, `mismatch_no_class`.
- **Re-checked in `𝒰ᵒ`** (each depends on the universe):
  - `parTest_mem` becomes `parTest_memO`;
  - `tensorTest_gens` is superseded by `hT_O`;
  - `typed_passes_disc` becomes `typed_passes_discO` (it needs `OLocated` of the union).
- **Same proof, not re-run** (by hand): the `IOneAt` facts for the other generator choices, which need only `OLocated` of the union.
- **Gate 2.** Its negative lemma (`LinkPath.solvable_of_class`) still needs `OneVariable`. It is used only through `crossed_fails_disc`, whose payloads have one variable. Its positive lemma is generalised here (`singleClass_iffS`: one substitution per star, no `OneVariable`).
- **Does not carry: gate 1's ghost facts** (`ghost_mem_tests`, `ghost_passes_generators`). The ghost is not in `𝒰ᵒ`.

## 5. Out of scope: typed linking against every compound test

This would need three things (by hand):
1. **A necessary-shape lemma for tests of `X₀ ⊗ X₁` and of `X₀^⊥ ⅋ X₁^⊥` in `𝒰ᵒ`.** Tests of a tensor need not be one star, and tests of a par are unions over two sites.
2. **A gluing theorem for trees.** `acyclic_of_grading` covers paths (at most one link up and one down per star). A typed vehicle against a compound test gives a tree with branching at the test stars.
3. **Joint solvability across wires that share a test star's variables.** This is where compositional discrimination, if any, would appear.

## 6. Recommendation

- **Record on #58.** In the objective universe (ES2022's restriction after Def 2.2, with padding uncoloured), (V0) passes all of these in Lean:
  - gate 1: the typed atomic axiom is realised against **all** tests and members (`typed_realised`), and the mistyped one is rejected (`mistyped_rejectedO`);
  - gate 3: `hT` (`hT_O`), and crossed rejection without hypotheses (`crossed_rejectedO`).
  - The rejections shown are atom discrimination only.
- **Promote the star-scoped class theory.** `LinksSolvedByS`, `singleClass_iffS` and `acyclic_of_singleClassS` subsume `OneVariable` plus `LinksSolvedBy`. Put them beside #359's `ExecutionLinkPaths`. `acyclic_of_grading` is a small general lemma worth keeping with them.
- **Next bounded step:** a gluing theorem for trees (§5, item 2), then the typed linking of `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥` against every test. That step is where atom and compositional discrimination can be told apart.
- **The C3 plan.** No change is decided here. (V0) stays a research track.
