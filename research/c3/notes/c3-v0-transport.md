# C3 experiment: relational transport of tests to dual witnesses in `𝒰ᵒ`

*2026-11-22. Worktree `$S/f-transport` (detached at main `08def59`). Follows `c3-v0-generic.md` (issuecomment-7081034371). Experiment only: no PR, nothing pushed, no comments, no library module changed.*

**Evidence labels.**
- *Probe (name)*: `$S/f-transport/Probe/V0Transport.lean` (about 1060 lines), namespace `ProbeV0Transport`. It imports `V0Generic` and the earlier probes, all unchanged.
  - To check it: `$S/f-transport/.probe/chk.sh Probe/V0Transport.lean`. The earlier `.olean`s loaded without a rebuild; `V0Transport.olean` is in `.probe/Probe/`.
  - No `sorry`, no `native_decide`, no new axiom, no warnings.
  - `Probe/V0TransportAxioms.lean` prints the axioms. Every headline fact below gives `propext, Classical.choice, Quot.sound`; `compat_union` gives `propext, Quot.sound`.
- *Probe-prev (name)*: a declaration of `V0Generic.lean` or earlier. *By hand*: argued here only.

## Scope

- **The universe.** `OU` is the reconstructed objective-instance universe: selected site rays `±ℓ(t)` with plain `t`, plus uncoloured padding. It is **narrower** than ES2022's objective fragment (the restriction after Def 2.2).
- **The claim.** Everything is about `OU`, with counting classes, the library's ray-injective execution, #292's linear base and stable sites. It is not ES2022 Def 6.1, Def 6.13 or Thm 6.14 as printed.
- **Status.** (V0) is experimental; (c), syntactic typing under `JoinsDual`, remains the established reconstruction.

## Why the literal form fails (Probe: `literal_fails`, `Iface.wit_ray`)

- `∅` is a test of `Xᵢ` at `u`. Every witness of every interface has a ray at every site (a twin of a generic member), so no witness of `Xᵢ^⊥` is empty.
- The same holds for any test that misses a ray. Padding and rays of the member sign are not witness rays either (`VSide`).
- So a test cannot be relocated unchanged. The relation must drop what the linking ignores, complete missing rays, and allow instances.

## `CompatibleInterface` (Probe: `Compat ρ σ T W f θ`)

`T` is a test of `C` at `u` (rays `!σℓ ℓ(t)`). `W` is a witness of `C^⊥` at `v`. `ρ` maps each `u`-site to the site its wire reaches.
- **`fwd`.** Each located ray of `T`'s star `k` reappears in `W`'s star `f k` at `ρ ℓ`, with payload `θ k (t)`: one **per-star instance** (equality when `θ k` is the identity).
- **`bwd`.** `W`'s star `f k` has no other ray.
- **`occ`, `inj`.** Distinct stars of `T` go to distinct stars of `W`.
- **`compl`.** Every other star of `W` has one ray: the **completion** of a ray missing from `T`.

These are exactly the constraints a wire-contracted gluing uses:
- the partition (`fwd`, `inj`) gives acyclicity and connectivity;
- the instances (`θ`) give the solution: `κ_T = κ_W ∘ θ`;
- completions become dangling wires.

`Transports C D u v ρ` says every test of `C` at `u` has a compatible witness in `WitF D v`. `WitF` is the explicit witness family: `iface_allF` is `iface_all` with the family named.

## Step 1, atoms. Verdict: holds in Lean, by equality or completion

- **`transport_atom`.** A test of `Xᵢ` at `u` is `∅` or one star whose `−u(t)` has `t ∼ i·Y` (Probe-prev `test_side`). Its witness is `[−v(t)]` (**equality**) or the completion `[−v(X)]`.
- **`transport_negAtom`.** A test of `Xᵢ^⊥` has `+u(s)`, with `s` unifying with every plain `t ∼ i·Y` (Probe-prev `member_side`). Its witness is `[+v(s)]`, by equality.
- **The positive witness family.** `WitAtom` already ranges over all one-ray members. The restriction "only `X` and `i·X`" concerned which members had been *proved*.
  - `posS_memO_iff`: `[+ℓ(s)] ∈ Ωᵒ_i` iff `s` unifies with every plain `t ∼ i·Y`. These are exactly the payloads that tests of `Xᵢ^⊥` carry, so the family is enough.
  - `posS_not_memO`: arbitrary payloads are neither needed nor available; for example `[+ℓ(j·X)] ∉ Ωᵒ_i` when `j ≠ i`.
- **Instances are not needed at atoms. They are needed one level up** (step 2).
  - `A3_no_equality`: `A₃` (Probe-prev `A3_test`) shares `X` between its `−u₀` and `−u₁` payloads. A fused witness star renames its sides apart (`x ↦ 2x`, `2x+1`), so no witness of `FR` is compatible with `A₃` by equality.
  - `A3_instance`: grounding the main star (`X ↦ c`) gives a compatible witness.

## Step 2, one connective. Verdict: `⅋` holds for split tests; `⊗` fails (Lean counterexample)

- **`⅋`, generic (Probe: `par_test_split`, `par_tests_split`).** No star of a test of `A ⅋ B` holds both an `A`-site ray and a `B`-site ray. Otherwise the fused generic witness at those two stars links twice to it (`no_double`).
- **The relation passes to unions (Probe: `compat_union`, `transport_par_union`).** If tests of `A` and `B` transport, so does every union `tA ⊎ tB`. The witness is `WA ⊎ WB ∈ WitT`, with per-star instances, so variable sharing is carried star by star.
  - **Gap.** A test of `A ⅋ B` lies in `(¬A ⊙ ¬B)^⊥⊥`. It splits by sites, but I did not prove that its two parts are tests of `A` and `B`.
- **`⊗`: the counterexample.** Take `C = (X₀ ⊗ X₁) ⊗ (X₂ ⅋ X₃)` and `Tx = [−u₀(X), −u₂(Y)] ⊎ [−u₁(X), −u₃(Y)]`.
  - **`tx_test`: `Tx` is a test of `C` at `r₀`.** The member shapes come from the interface itself.
    - A member of `X₀ ⊗ X₁` is a test of `X₀^⊥ ⅋ X₁^⊥` (`memA_test`). So each of its stars holds exactly one of `+u₀`, `+u₁` (`mA_noDouble`, `mA_ray`).
    - A member of `X₂ ⅋ X₃` is a test of `X₂^⊥ ⊗ X₃^⊥` (`memB_test`). So it is one star holding `+u₂` and `+u₃` (`mB_both`, `mB_one`).
    - The union is the tree `a₀ — T₀ — b — T₁ — a₁`, and `Tx` is generic (`glue_x`).
  - **`tx_no_compat`: no witness of `C^⊥` at `r₁` is compatible with `Tx`, for any wiring `uᵢ ↦ vᵢ`, any `f` and any instances `θ`.**
    - Every witness puts `v₀, v₁` in one star and `v₂, v₃` in different stars (`Dx_shape`). Its partitions are `{0,1,2 | 3}` and `{0,1,3 | 2}`.
    - `fwd` alone, which only asks that each star of `Tx` lies inside one star of the witness, is impossible.
  - **The relation holds for the operands (by hand).** Tests of `X₀ ⊗ X₁` are one star (Probe-prev `tensor_test_shape`), and tests of `X₂ ⅋ X₃` split (`par_tests_split`). So `⊗` does **not** preserve the relation.
- **Why it fails.** Witness families are generated by unions and fusions, so they carry only the "switching" partitions of `C^⊥`. Tests of `C` can carry any partition that forms a tree with `C`'s switchings, such as `{0,2 | 1,3}`.
- **Not repaired by turning the direction around (by hand, partition level only).**
  - For `⊢ C, C^⊥`, the reverse transport (tests of `C^⊥` to witnesses of `C`) works: those tests have partition `{0}{1}{23}`.
  - For `D = C ⊗ C^⊥` both directions fail. The test `{0,2,4}{1,3}{5}{6,7}` of `D` and the split test `{0}{1}{2,3} ∪ {4,6}{5,7}` of `D^⊥` are trees with every switching of `D` and of `D^⊥` respectively. Neither is a dual switching.
  - Whether these are real tests (payloads, padding) is unchecked; `tx_test` suggests it.

## Step 3, recover `nested_osequent`. Verdict: not re-derived

- **Where the transport stands for `Γn`.**
  - **Transport holds (by hand).** `FL`'s test partition `{u₀u₁ | u₂}` (with `u₂` possibly missing) is a switching of `FR`.
  - **The instance pattern is in Lean** (`A3_instance`). The joint instance of the main star comes from `Cons` against `FL`'s union witnesses, then grounding (by hand, generically).
- **Partition of `FL`'s tests from `tests_all`.**
  - `par_tests_split` (Lean, generic) gives "no `{u₀,u₁}`/`{u₂}` mixing".
  - The remaining clause, one star holding `u₀` and `u₁`, is a small connectivity argument for `⊗` of atoms (by hand).
  - So most of `left_shape`'s partition clause no longer needs case analysis.
- **What is missing.** A generic vehicle gluing: `Compat T W`, `G_W ⊎ B` a tree that reaches everywhere, and `Cons W B` give `V ⊎ (T ⊎ B)` one class.
  - The plan (by hand): the library's `Contraction` with the `u`-site colours internal. Each cluster (a star of `T` with its wires) maps to `f k`; each dangling wire maps to its completion star.
  - Reachability lifts along wires. `κ_wire = κ_W(f k) ∘ θ k`.
  - Not built; I estimate it at several hundred lines.
- **What `Iface.tests`/`tests_all` lost, precisely.**
  1. **The witness family.** It is hidden behind `∃` in `iface_all`; restored here as `WitF` (Probe).
  2. **The reachability clause.** `tests_all` drops it; `Iface.tests` keeps it, and `tx_test` uses it.
  3. **Decisive: the test's own partition.** `tests_all` only says that a test forms a tree with each *switching* generic member. A test's partition need not be a dual switching (`Tx`). `Wit(C^⊥)` therefore cannot receive all tests of `C`, and no compatibility notion that transports `Cons` star by star can bridge this (`tx_no_compat` uses `fwd` only).
  4. **Cross-operand sharing in fused stars.** This needs instances or grounding (`A3_no_equality` / `A3_instance`). `Compat`'s `θ` handles it.

## What this implies for proof-net soundness

- **The interface works as a necessary-condition tool.** It yielded member shapes of compound formulas cheaply (`tx_test`) and the generic `⅋` split.
- **It is not an induction hypothesis for soundness.** Witness-based transport fails at `⊗` already in a 4-atom identity-style setting.
- **A full proof-net induction through `Iface` would need more.** `Wit(C^⊥)` would have to be closed under every partition that is a tree with `C`'s switchings. Preserving that closure under `⊗`/`⅋` is a partition-orthogonality theorem: combinatorics of the Danos–Regnier kind, out of scope here.
- **A member-based route avoids partitions for identity vehicles (by hand).**
  - Relocation invariance: `⟦C^⊥⟧_v = ρ(oitests C u)`. The induction uses `¬¬⟦A⟧ = ⟦A⟧` (`triorthogonalIn`) and the fact that relocation commutes with `⊙`, `OU`, `OOneAt`.
  - So `ρ(T) ⊥ B` holds for every test `T` of `C` and `B` of `C^⊥`. A wire-contraction lemma then gives `V ⊎ T ⊎ B` one class. This covers `Γn` and `⊢ Cx, Cx^⊥` without case analysis.
  - Open obligation: each wire must meet `T` or `B`, otherwise it is an isolated star (unchecked).

## Recommendation

- **Record on #58.**
  - In the reconstructed `𝒰ᵒ`, relational transport into the interface's witness families holds at the atoms (by equality or completion) and passes to unions at `⅋` (Lean).
  - It fails at `⊗`: `Tx` is a test of `(X₀⊗X₁)⊗(X₂⅋X₃)` with no compatible dual witness for any instances (`tx_test`, `tx_no_compat`).
  - Instances are needed at fused stars (`A3_no_equality`, `A3_instance`).
  - `nested_osequent` was not re-derived.
- **Next bounded step.** The member-based identity route:
  1. prove relocation invariance of `ointerp`;
  2. prove one wire-contraction gluing lemma (library `Contraction`, internal `u`-colours);
  3. derive `nested_osequent` and `⊢ Cx, Cx^⊥` from them.
- **Promote later, after review.** The general facts `star_has_ray`, `par_test_split` and `compat_union`. Nothing is promoted here.
- **The C3 plan.** No change is decided here. (V0) stays a research track; (c) stays the established reconstruction.
