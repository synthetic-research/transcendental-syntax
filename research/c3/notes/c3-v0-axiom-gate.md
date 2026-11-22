# C3 gate 1 for (V0): full atomic axiom realisation

*2026-11-22. Base: main `82f49b5`, worktree `$S/f-v0a` (detached). Experiment for #58's C3 programme, following `c3-v0-experiment.md` (issuecomment-7076588946). No PR, nothing pushed, no comments, no library module changed.*

**Evidence labels.**
- *Probe (name)*: `$S/f-v0a/Probe/V0AxiomRealised.lean`, which imports `Probe/V0Experiment.lean` (compiled to `$S/f-v0a/.probe-build`). Checked with `lake env lean` against `82f49b5`. No `sorry`, no `native_decide`, no new axioms.
  - `#print axioms`: `pray_dual_iff` and `ghost_no_negative` give `propext, Quot.sound`. `ghost_noClass`, `ghost_mem_tests`, `wireGen_facts` and `ghost_passes_generators` give `propext, Classical.choice, Quot.sound`.
- *By hand*: argued here, not formalised. *Open*: neither.

**Scope.** As before: counting classes, the library's ray-injective execution, the linear base, stable sites, with the probe's instance relaxation (`IU`, `IOneAt`, `ineg`, `Ω'`, `axiomPar'`). This is not ES2022 Def 6.1 or Thm 6.14 as printed.

## 1. Verdict

- **Gate 1 is not closed in Lean.** The `∀`-statement "`W_{u,v} ∈ axiomPar' i i u v` for every `i` and every `u ≠ v`" is not proved.
- **Route (a) is blocked: its characterisation is false.** Tests of `Ω'_i` need not be `∅` or a single star with one negative ray. The probe gives a non-empty test with no negative ray at all *(Probe: `ghost_mem_tests`)*.
- **That test does not break realisation.** The wire passes it against both generators *(Probe: `ghost_passes_generators`)*.
- **Realisation still holds, by hand** (§3), through a corrected argument. It needs class theory that neither the library nor the probe has (§4).
- **No counterexample to realisation was found.**

## 2. What the probe proves

- **The relaxation admits rays with a plain head and a selected colour inside.**
  - `InstanceAt ℓ r` asks only that `underlying r` be an instance of `ℓ(X)`. So `ℓ°(±ℓ(t))` is located at `ℓ`: the plain symbol of `ℓ` at the head, with `±ℓ(t)` as its argument *(Probe: `pray_instanceAt`, `pray_selected`)*.
  - The library's `𝒰_ℓ` (renamings of `ℓ(X)`) excludes such rays.
  - Two such rays are linked exactly when their inner signs are opposite and their payloads unify *(Probe: `pray_dual_iff`)*.
  - Such a ray is never linked to a ray `±ℓ'(s)` *(Probe: `not_dual_pray_ray`, `not_dual_ray_pray`)*.
- **The ghost** is `G = [ℓ°(+ℓ(l·X)), ℓ°(−ℓ(X·r))]`: one star whose two rays share `X` and are each other's partner.
  - **No class** *(Probe: `ghost_noClass`)*. Every vertex at `G` in a saturated diagram is linked at both rays. One link puts its `X` to `r`, the other to `l`.
  - **`G ∈ 𝒰ⁱ_ℓ`** *(Probe: `ghost_iu`)*: at most one partner each, no class (so finitely many), located.
  - **`G` is a test of `Ω'_i`, for every `i`** *(Probe: `ghost_gensTest`, `ghost_mem_tests`)*.
    - Neither generator has a link with `G`. So `[+ℓ(X)] ⊎ G` and `[+ℓ(i·Y)] ⊎ G` have exactly the generator's class.
    - Lean: the library's `singleClass_disjointUnion_iff` and `finiteClasses_disjointUnion_iff` (ContextualFreshening), with `AtMostOnePartner.disjointUnion`.
  - **It is outside the hand classification.**
    - It is non-empty *(Probe: `ghost_nonempty`)*.
    - No ray of `G` is linked to `+ℓ(X)` or to any ray `±ℓ'(t)` *(Probe: `ghost_no_negative`)*.
    - The hand step "without a negative ray, `[+ℓ(X)]` is isolated, so the test is `∅`" is wrong: an isolated generator plus a classless rest is one class.
- **The wire passes `G`** *(Probe: `ghost_passes_generators`)*.
  - The statement: for `u ≠ v`, `G_u ∈ tests' i u`, `[+s_v(s)] ∈ testsNeg' i v` and `IOneAt (placedSites [(Xᵢ,u),(Xᵢ^⊥,v)]) (G_u ⊎ ([+s_v(s)] ⊎ ∅)) W`, for `s = X` and `s = i·Y`.
  - The proof: `W ⊎ [+s_v(s)]` is in `𝒰ⁱ_{u,v}` with one class *(Probe: `wireGen_facts`)*. Its acyclicity is taken from the stable proxy of `proxy_facts`, and its class count from `ProbeV0.singleClass_iff`.
- **Exactly what is proved of realisation.** The notion is `axiomPar'` (#350's `AxiomRealised` with `ineg`), membership tested against `tests' i u ⊗ (testsNeg' i v ⊗ {∅})`. Lean now covers these pairs:
  - the one-ray tests with a one-variable payload and the ghost `G`, at `u`;
  - against the two generators, at `v`.
  - (The earlier pairs are from `typed_passes_oneRay`, `typed_generator_passes`.)

## 3. Realisation by hand, with the corrected classification

Write `C_A` for the component of a test `a` that contains its negative `u`-ray, and `rest_a` for the rest. Define `C_B` and `rest_b` alike for a member `b`, with its positive `v`-ray. Read "cls" as the number of correct saturated classes.

- **What tests and members are (by hand).**
  - A test `a` at `u` has at most one ray with head `−u`, since `+u(X)` partners all of them.
    - **Ghost:** no such ray, and `cls(a) = 0`. Example: `G`.
    - **Dead:** `cls(C_A) = 0` and `cls(rest_a) = 1`. Example: `[−u(X), u°(+u(l·Y)), u°(−u(Y·r))] ⊎ [r]`.
    - **Live:** `C_A` is a tree with one class, and `cls(rest_a) = 0`. Example: `[−u(i·U), u°(+u(U))] ⊎ [u°(−u(c))]`, a two-star test.
  - A member `b` at `v` has exactly one ray with head `+v`. It is unlinked inside `b`, because `[−v(X)]` is a test.
    - Members are **live**. A member with `cls(C_B) = 0` fails the dead test at `v`: either a link appears with a second partner, or there are 2 classes.
  - Live components with one class are trees. A component with a cycle and one correct cover has correct covers of every multiple degree, so it has 0 or infinitely many classes.
- **The wire union** `a ⊎ W ⊎ b` has the links of `a`, those of `b`, and `+u(X)`–`−u(t)`, `−v(X)`–`+v(s)`. There is nothing across: different site symbols never unify.
  - **Ghost `a`:** `0 + cls(W ⊎ b)`. `W ⊎ b` is `[−v(X)] ⊎ b` plus an unlinked ray, so this is 1.
  - **Dead `a`:** `0 + 1 + cls(rest_b) = 1`.
  - **Live `a`:**
    - Take a solution `θ` of `[+u(i·Y)] ⊎ C_A`. The underlying payload `t[θ]` is then `i·w`, since index symbols are not colourable.
    - So `[−v(t[θ])]` is a one-ray test at `v`. The member `b` passes it, which gives a solution on `C_B` that agrees with an instance of `t[θ]`.
    - Together these solve the glued tree `C_A — W — C_B`. Its only cover is itself, so it has one class, and `cls = 1 + 0 + 0`.
  - The union is linear (each end of `W` has one partner) and located at `{u, v}`.
- **Why the hand classification in issuecomment-7076588946 §2 fails.**
  - The ghost case. Live tests may also have several stars, with internal links that constrain the payload, as in the example above.
  - The member side of that classification is close to right for the realisation argument. It never needs the claim "members have no negative ray": `−v(q)` rays of `b` have no partner in the wire union.

## 4. What remains

- **Open in Lean (the general statement).** It needs three things the library proves only under renaming links or `DiagramsCorrect`:
  - **(G1)** classes of components whose diagrams may be incorrect: dead components, and "cyclic gives 0 or infinitely many" without `DiagramsCorrect`;
  - **(G2)** a gluing theorem: the classes of `C_A — W — C_B` from those of `[+u(X)] ⊎ C_A` and `[−v(X)] ⊎ C_B`, including composing solutions;
  - **(G3)** one-ray tests `[−v(t)]` for any payload (several variables, inner colours), which extends `negS_test_iff`.
- **Bounded steps.** (G3), and the dead test at `v` used in §3, are the same kind of work as the ghost. (G1) and (G2) are a class theory for arbitrary constellations, not a bounded probe.
- **By hand:** the whole of §3.

## 5. Recommendation

- **Do not attempt (G1)–(G2) for the instance universe as it stands.** The ghost and the dead tests come from rays with a selected colour under a plain head. The relaxation admits these, and the library's `𝒰_ℓ` never did.
- **If (V0) is pursued, restrict `InstanceAt` to objective rays:** a coloured head `±ℓ` with a plain payload. This matches the reading of Def 2.11 recorded on #135 (objective rays, selections closed under `op`).
  - Then every selected ray of a test is `±u(t)`. A link inside the test would give its one `−u` ray a second partner. So tests have no internal links, and the hand classification holds: `∅`, or one star `[−u(t), +u(p⃗), r⃗]`.
  - Members are likewise one star with exactly one `+v` ray. Every union in the realisation proof is then a tree of at most three stars.
  - Gate 1 becomes route (a): extend `transport_iff` and `negS_test_iff` to padding rays and to payloads with several variables. That replaces `OneVariable` by an assignment per star in `diagramsCorrect_of_linksSolvedBy`, plus the two classification inclusions. It is a bounded probe.
- **Record on #58:**
  - The hand classification of `Ω'_i`'s tests is refuted in Lean (`ghost_mem_tests`), as (b2)'s was. The refuting test does not break realisation (`ghost_passes_generators`).
  - Realisation for (V0) as defined is by hand only.
- **Unchanged:** (c), syntactic typing under `JoinsDual`, stays the next PR. (V0) stays a research track.
