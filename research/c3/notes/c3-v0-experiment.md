# C3 experiment: (V0), the generic generator added to the basis

*2026-11-22. Base: main `82f49b5` (#358), worktree `$S/f-v0` (detached). Experiment for #58's C3 programme, following `c3-b2-experiment.md` (issuecomment-7075959200): no PR, nothing pushed, no comments, no library module changed.*

**Evidence labels.**
- *Probe (name)*: `$S/f-v0/Probe/V0Experiment.lean`, checked with `lake env lean` against `82f49b5`. It copies `B2Experiment.lean` verbatim (namespace `ProbeB2`) and adds the namespace `ProbeV0`. No `sorry`, no `native_decide`, no new axioms; `#print axioms` gives `propext, Classical.choice, Quot.sound` for every headline fact below.
- *Lean (name)*: a library declaration on main. *By hand*: argued here, not formalised.

**Scope.** A reconstruction (#58's label 6): counting classes, the library's ray-injective execution, #292's linear base, stable sites. Not ES2022 Def 6.1 or Thm 6.14 as printed.

## 1. Setting: what was relaxed

- **Unchanged from the previous experiment.** The one relaxation is `InstanceAt` (a located ray is an *instance* `ℓ(t)` of `ℓ(X)`), giving `IU`, `IOneAt`, `ineg`. `Dual`, `AtMostOnePartner`, the linear base, `SingleClass`, `orthogonalIn` and `pretensor` are the library's.
- **The basis.** `Ω'_i(ℓ) := {[+ℓ(X)], [+ℓ(i·Y)]}^⊥⊥` in `𝒰ⁱ_ℓ` *(Probe: `Ω'`, `gens`)*. The wire is the library's `oneLinkingVehicle [(u, v)] = [+s_u(X), −s_v(X)]`.
- **Axiom realisation** is #350's `AxiomRealised` with `ineg`: `axiomPar' i j u v` is `(¬Ω'_i(u) ⊙ (¬¬Ω'_j(v) ⊙ {∅}))^⊥` at `placedSites [(Xᵢ,u),(Xⱼ^⊥,v)]`; `i = j` is the typed axiom.
- **The missing foundation, supplied for these shapes.** The library reads classes as components only under renaming links (*Lean, `AtMostOnePartner.singleClass_iff`*). Its proof uses renaming links once, to make every diagram correct. The probe replaces that by one variable per ray plus an assignment on the stars solving every link (*Lean, `RawConstellation.LinksSolvedBy`, `DiagramOver.correct2022_of_linksSolvedBy`*). That gives `classes_components`, `singleClass_iff` and `finiteClasses_of_acyclic` for links that unify without being renamings *(Probe)*.
  - The dependency graph, partners and reachability are taken from a stable proxy with the same pattern of links (*Lean, `RawConstellation.LinkPattern`*). The proxies are #350's `oneAt_linkGen`, #342's `oneAt_atom`, and the previous experiment's `[+ℓ(i·Y)] ⊎ T_ij`.
  - The negative direction ("no class") is a direct saturated-diagram argument (`unif_of_class`, after `LocatedBehavioursExamples.Q_no_class`).

## 2. `Ω'_i` and its orthogonal at one site (by hand, with Lean instances)

Write `t ~ s` for "unify once their variables are kept apart" (*Probe: `Unif`*; `Dual` on `±ℓ(t)`, `∓ℓ(s)` is exactly `ℓ = ℓ'`, opposite signs and `t ~ s`, *Probe: `dual_ray_iff`*).

- **Tests `¬Ω'_i(ℓ) = {gens}^⊥`** are exactly *(by hand)*:
  - `∅`;
  - one star `[−ℓ(t), +ℓ(p₁), …, +ℓ(p_k), r⃗]`, with `t ~ i·Y`, every `p_m ≁ t`, and `r⃗` rays of no selected colour.
  - **Why.** `+ℓ(X)` partners every negative `ℓ`-ray, so there is at most one. Without one, `[+ℓ(X)]` is isolated, so the test is `∅`. A second star could link only through `−ℓ(t)`, which would then have two partners, so it is isolated and adds a class. `[+ℓ(i·Y)]` forces `t ~ i·Y`.
  - **Lean instances.**
    - One-ray tests: `[−ℓ(t)]` is a test iff `t ~ i·Y` *(Probe: `negS_test_iff`)*. So `[−ℓ(j·U)]` is a test iff `j = i` *(Probe: `test_idx_iff`)*: the indexed generator does the cutting.
    - Tests may carry a positive ray of another index: `[−ℓ(i·U), +ℓ(j·U)]`, `j ≠ i`, is a test *(Probe: `twoTest_mem`)*.
    - `T_ij` is no longer a test *(Probe, previous: `test_not_mem_neg_augmented`)*.
- **Members `Ω'_i(ℓ)`** are exactly *(by hand)* one star `[+ℓ(s), r⃗]` with `s ∈ S_i := {s | s ~ t for every t ~ i·Y}`.
  - **Why.**
    - `∅` is a test, so a member is one class.
    - The test `[−ℓ(U)]` allows exactly one positive `ℓ`-ray `+ℓ(s)`, with no partner inside the member.
    - A negative ray `−ℓ(q)` is excluded either way. If `q ≁ i·U`, the test `[−ℓ(i·U), +ℓ(q')]` closes a cycle, which gives 0 or infinitely many classes, never one. If `q ~ i·U`, then `s ~ q`, a second partner.
    - So no star is linked, and one class means one star.
  - `S_i` holds, for example, `X`, `i·Y` and `Z·Y`, and excludes `i·c` and `Z·Z` (by hand; an exact syntactic description is not attempted).
  - **Lean.** The generators are members *(Probe: `gens_mem`)*. `[+ℓ(i·(1·X))] ∉ Ω'_i`: it fails the test `[−ℓ(i·(0·X))]`, although its payload unifies with `i·Y` *(Probe: `not_mem_instance`)*.
- **Consequence.** `Ω'_i` and `Ω'_j` share `[+ℓ(X)]` and `[+ℓ(Z·Y)]`, so they are not set-disjoint. Their *tests* are what separate the indices: the negative payloads `~ i·Y`.

## 3. Item 1: generic-wire transport. Verdict: holds, with two conditions; proved for one-ray stars

- **Lean, one-ray stars** *(Probe: `transport_iff`, from `wire_iff` and `reloc_iff`)*. Take `u ≠ v`, and payloads `t`, `s` that are plain with exactly the variable `0`. Then
  `IOneAt_{u,v} [−s_u(t)] (W ⊎ [+s_v(s)])` ↔ `IOneAt_u [−s_u(t)] [+s_u(s)]` ↔ `t ~ s`.
  - **Wire side, `t ~ s`** *(Probe: `wire_iOneAt`)*. Both links are pairwise links for any `t`, `s` (`wire_dual_iff`), and they are not renamings. The assignment `α`, `t[α]`, `β` on the three stars solves both links, so every diagram is correct and the path is one class.
  - **Wire side, `t ≁ s`** *(Probe: `unif_of_class`)*. Saturation forces a wire vertex linked on both sides. A solution would give the wire's `X` one value that is an instance of both `t` and `s`. So there are **zero** correct saturated classes.
  - **Relocated side** *(Probe: `reloc_iff`)*. With `t ≁ s` there is no link and two classes.
- **Not covered in Lean:** padding rays, payloads with other variables or no variable (the `OneVariable` machinery needs exactly `0` in every ray), and stars with several rays at a site.
- **The conditions in general (by hand).** Contracting `W`, a degree-2 vertex whose `X` occurs only in its two rays, gives a class-for-class correspondence when:
  1. **(Linearity, partner counting.)** Each wire end has at most one partner: `a` has at most one negative `u`-ray, and `b` at most one positive `v`-ray. The generic end sees every payload, while the relocated ray sees only unifiable ones. `T_ij ⊎ [+s_v(i·Y)]` is the previous experiment's failure of exactly this condition.
  2. **(No new links.)** Relocation creates no link between the remaining rays of `a` and `b`.
     - Counterexample, by hand: `a = [−u(i·U), +u(j·V)]`, `b = [+v(i·Y), −v(j·Z)]`. The wire union is a path, with one class. The relocated union has two links between two stars, a cycle.
     - Under `Ω'` this never arises: members have no negative ray (§2).
  - **Degenerate ends.** If `a = ∅`, or `a` has no negative `u`-ray, both sides agree (by hand).

## 4. Item 2: typed acceptance against every test. Verdict: holds (by hand); Lean for one-ray tests and the generators

- **By hand, from §2.** Take `a` a test of `Xᵢ` at `u` and `b ∈ ¬¬Ω'_i(v) = Ω'_i(v)`.
  - If `a = ∅`: `W ⊎ b` has the one link `−v(X)`–`+v(s)`. It is one class.
  - Otherwise: the links are `+u(X)`–`−u(t)` and `−v(X)`–`+v(s)`. The positive `u`-rays of `a` have no partner, since the only negative `u`-ray is `−u(t)`.
  - So the union is the path `a — W — b`, correct iff `t ~ s`, which holds since `t ~ i·Y` and `s ∈ S_i`.
  - The vehicle itself is in `𝒰ⁱ` (no links). So `axiomPar' i i u v W`. No failing test exists.
- **Lean** *(Probe: `typed_passes_oneRay`, `typed_generator_passes`)*. For every one-ray test `[−s_u(t)]` of `Xᵢ` at `u` (`t` with the one variable `0`), and both generators at `v`, the wire is one class with `[−s_u(t)] ⊎ ([+s_v(s)] ⊎ ∅)` at the axiom's sites.
- **Open in Lean.** The full `∀`-statement, which needs the §2 classification. That classification quantifies over arbitrary constellations, beyond the probe's fixed shapes.

## 5. Item 3: mistyped rejection. Verdict: rejected, proved in Lean

- **The pieces are tests** *(Probe: `mistyped_pieces`)*. `[−s_u(i·U)]` is a test of `Xᵢ` at `u`. `[+s_v(j·V)]` is a test of `Xⱼ^⊥` at `v`, as a generator of `Ω'_j`.
- **The joint failure** *(Probe: `mistyped_iu`, `mistyped_no_class`)*. For `i ≠ j`, both links of `[−s_u(i·U)] ⊎ (W ⊎ [+s_v(j·V)])` exist pairwise. Each ray has one partner. The union is in `𝒰ⁱ_{u,v}`, with finitely many (zero) classes. But no correct saturated class exists.
- **So the mistyped axiom is not realised** *(Probe: `mistyped_rejected`: `¬ axiomPar' i j u v W` for `i ≠ j`, `u ≠ v`)*. With `i = j`, the same pair passes (`typed_generator_passes`).

## 6. Where this leaves (V0), and the recommendation

- **(V0) survives all three items at the single axiom.**
  - Typed: realised against every test (by hand). The Lean proof covers the one-ray tests with one-variable payloads and both generator members.
  - Mistyped: rejected (Lean).
  - The previous failure is removed by the basis, not by the vehicle. The generic generator bounds the tests to one negative ray, and the member test `[−ℓ(U)]` bounds members to one positive ray. So partner counting at the wire is fine, and joint consistency is left to `SingleClass`, where it belongs.
- **What remains open (none decided here):**
  - **(O1) Compound formulas and whole sequents.** The ⅋/⊗ tests share variables across leaves, and several wires meet in one diagram. The study's §3(b2) "rejection: yes" for `Γx` needs a class theory for trees whose links unify pairwise but not jointly. On such trees no assignment on the stars exists (*Lean, `MatchingExamples.mismatch_not_linksSolvedBy`*), so the probe's `singleClass_iff` does not apply. Rejection there must come from a no-class argument like `unif_of_class`, generalised beyond one wire.
  - **(O2) A general `LinksSolvedBy` construction for tree components.** The probe supplies the assignment by hand for each shape.
  - **(O3) Library cost.** As in the atom-index study (§3(b2)), it is a parallel instance-payload stack. The step proved here is the class theory without renaming links. It reuses #209's `LinksSolvedBy` and the library's component argument nearly verbatim, so it is cheap.
- **Recommendation.**
  - Keep (c), syntactic typing under `JoinsDual`, as the next PR, as both studies proposed. (V0) is a research track, not a replacement.
  - Record on #58 that (V0) passes items 1–3 at a single axiom (`mistyped_rejected`, `transport_iff`). This settles, at a single axiom, the (V0) route the previous experiment left open.
  - If pursued, the next bounded step is two-fold:
    - promote `ProbeV0.singleClass_iff` (classes are components under one variable plus `LinksSolvedBy`) to a library lemma;
    - test (V0) on `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥` with the typed and the crossed linking. The crossed linking must fail there through a *tree* whose joint equations are inconsistent, the open (O1).
