# C3 experiment: does the atom-index study's (b2) survive the `T_ij` test?

*2026-11-22. Base: main `82f49b5` (#358), worktree `$S/f-b2` (detached). Experiment for #58's C3 programme, following the correction posted on #58: no PR, nothing pushed, no comments, no library module changed.*

**Evidence labels.**
- *Probe (name)*: `$S/f-b2/Probe/B2Experiment.lean`, checked with `lake env lean` against `82f49b5`. No `sorry`, no `native_decide`, no new axioms. `#print axioms` shows `propext, Classical.choice, Quot.sound` for the class and orthogonality facts, and `propext, Quot.sound` for `idxRay_dual_iff` and `test_generic_two_partners`.
- *Lean (name)*: a library declaration on main.
- *By hand*: argued here, not formalised.

**Scope.** This is a reconstruction (#58's label 6): counting classes, the library's ray-injective execution, #292's linear base, stable sites, and #342's `O¹`, with the one relaxation below. It is not ES2022 Def 6.1 or Thm 6.14 as printed.

## 1. Setting: exactly what was relaxed

- **Changed: one thing.** `Locations.At ℓ r` asks that `underlying r` be the pattern `ℓ(X)` *renamed*. The probe's `InstanceAt ℓ r` asks that it be an *instance*: `∃ θ, underlying r = subst θ (ℓ(X))`.
  - `InstanceLocatedAt L` is `stableLocations.LocatedAt L selectStable` with `InstanceAt` in place of `At`.
  - The universe is `IU L Φ := linearBase Φ ∧ InstanceLocatedAt L Φ`, the relation is `IOneAt L X Y := IU L (X ⊎ Y) ∧ SingleClass (X ⊎ Y)`, and the negation is `ineg L := orthogonalIn (IU L) (IOneAt L)`. These are the library's `UniverseAt … linearBase`, `OneAt` and `negOneAt` with that one substitution.
  - It is a relaxation: `𝒰_L ⊆ 𝒰ⁱ_L` *(Probe: `iu_of_universeAt`)*.
- **Unchanged.** `Dual`, `AtMostOnePartner`, `LinearConstellations`/`linearBase`, `SingleClass` (correct saturated classes), `orthogonalIn` and `pretensor`. The wire is the library's `oneLinkingVehicle [(u, v)] = [+s_u(X), −s_v(X)]`.
- **The basis.** `Ω i ℓ := {[+ℓ(i·Y)]}^⊥⊥` in `𝒰ⁱ_ℓ`, and `IAxiomRealised` is `OneClassBasis.AxiomRealised` with `ineg` for `negOneAt`, at `placedSites [(Xᵢ, u), (Xᵢ^⊥, v)]`.
- **Links are not syntactic.** `Dual` (*Lean, `RayDuality.Dual`*) asks that the two rays unify after renaming apart: `+ℓ(i·X)` and `−ℓ(j·X)` are linked iff `i = j` *(Probe: `idxRay_dual_iff`)*.
  - But links are **pairwise**. `AtMostOnePartner`, the dependency graph and the linear base count pairwise links. Joint consistency across a diagram enters only through `SingleClass`.
  - This is what the counterexample uses.
- **A tool, not a change.** `indexedLocations` (from `AtomIndex.lean`) is used only to show that `[+ℓ(i·Y)] ⊎ T_ij` has renaming links, so that #301/#342's merge lemmas apply.

## 2. Obligation 1: the candidate counterexample. Verdict: confirmed, proved in Lean

Take `i ≠ j`, a site `ℓ`, and `T_ij = [−ℓ(i·U), −ℓ(j·V)]`.

- **`T_ij ∈ Ω_i^⊥`.** *(Probe: `iOneAt_gen_test`, `test_iu`, `test_mem_neg`.)*
  - `[+ℓ(i·Y)] ⊎ T_ij` is in `𝒰ⁱ_ℓ` and has exactly one correct saturated class.
  - Its only link is `+ℓ(i·Y)`–`−ℓ(i·U)` (`genTest_dual`), and it is a `MergeSetup` (`genTest_merge`).
  - The merge `[Z, Z, −ℓ(j·V)]` is one star with no link (`linear_single_of_noDual`).
  - So `MergeSetup.linearConstellations_iff` and `MergeSetup.singleClass_iff` (*Lean*) transfer membership and the class count back.
- **`[+ℓ(X)] ⊎ T_ij` fails.** *(Probe: `test_generic_two_partners`, `not_iOneAt_test_generic`.)*
  - `+ℓ(X)` is dual to both `−ℓ(i·U)` and `−ℓ(j·V)`. So `AtMostOnePartner` fails, and the union is not in the linear base.
  - The same holds for any `i, j`, `i = j` included.
- **`[+ℓ(X)] ∉ Ω_i`.** *(Probe: `generic_not_mem`.)* This holds although `[+ℓ(X)] ∈ 𝒰ⁱ_ℓ` *(Probe: `generic_iu`)*. Also `[+ℓ(i·Y)] ∈ Ω_i` *(Probe: `gen_mem`)*.
- **Consequence for the study.** Its sentence "`[+w(Y)]` lies in every `Ω i w` above" (§3(b2)) is false for the generator-only basis.

## 3. Obligation 2: axiom realisation. Verdict: fails, refuted in Lean

- **The failing test.** Take `a = T_ij` at `u` and `b = [+s_v(i·Y)]` at `v`.
  - `a ∈ ¬Ω_i(u)` *(Probe: `test_mem_iTestsAtom`)*.
  - `b ∈ ¬¬Ω_i(v)` *(Probe: `gen_mem_iTestsNegAtom`)*.
  - So `a ⊎ (b ⊎ ∅)` lies in the pre-tensor of the tests *(Probe: `wireTest_mem`)*.
- **The failure.** In `(a ⊎ b ⊎ ∅) ⊎ [+s_u(X), −s_v(X)]`, the wire's positive end `+s_u(X)` has two partners *(Probe: `wire_two_partners`)*. Hence:
  - `¬ iAxiomPar i u v (oneLinkingVehicle [(u, v)])` for every `j ≠ i` and every `u, v` *(Probe: `wire_not_realised`)*;
  - `¬ IAxiomRealised` *(Probe: `not_iAxiomRealised`)*.
- **The precise reason.** The wire's ends are generic, the basis is indexed, and partners are pairwise.
  - `+s_u(X)` unifies with every index, so it partners every negative `u`-ray of a test.
  - The generator `+s_u(i·Y)` partners only the index-`i` rays. So a test of `Ω_i` may carry negative `u`-rays of other indices, which the generator does not see.
  - Dually, a member of `Ω_i(v)` with two positive `v`-rays would give `−s_v(X)` two partners (*by hand*).
  - The study's "contract the wire" argument (§3(b2), axioms) assumed each wire end has at most one partner. Under this basis that assumption fails.

**Variants (one line each, by hand unless marked).**
- **(V0) Add the generic generator**, `Ω'_i = {[+ℓ(i·Y)], [+ℓ(X)]}^⊥⊥`.
  - `T_ij` is no longer a test *(Probe: `test_not_mem_neg_augmented`)*.
  - By hand, the generic test `[−ℓ(U)]` is then a test of `Ω'_i`, so members have at most one positive `ℓ`-ray. The index-`i` test `[−u(i·U)]` survives, so discrimination is not lost.
  - **Library change:** none to the definitions. But the class theorems need renaming links (`RenamingLinked`, through `LocatedAt.renamingLinked`), and links such as `+ℓ(X)`–`−ℓ(i·U)` are not renaming links. So even `[−ℓ(U)] ⊥ [+ℓ(i·Y)]` is out of reach of `AtMostOnePartner.singleClass_iff` and of the merge lemmas. A class theory for non-renaming links is needed first.
  - **Status:** open, and the most promising variant.
- **(V1) Exclude multi-index stars** from the universe (no star with two rays at one site whose payloads do not unify).
  - This excludes `T_ij`.
  - Whether it excludes every test that gives a wire end two partners is open (for example, tests whose stars are joined through internal positive rays).
  - **Library change:** a new star-wise predicate in the base. It is stable under `⊎` and presentations (`BaseUniverse` plausibly survives), and it is not implied by the library's universe. Small in definitions, but it leaves (V0)'s missing class theory in place.
- **(V2) Count partners only within correct saturated diagrams.**
  - Against `T_ij ⊎ [+s_v(i·Y)]` the `j`-link lies only in an incorrect diagram, so the wire would pass (by hand).
  - **Library change:** this replaces #292's linear base (`AtMostOnePartner`) and the classes-are-components theorems (`singleClass_iff`, `finiteClasses_iff_dependencyAcyclic`, #342's merges, #357's fusion). It is the largest rebuild of the three.
- **(V3) The index carried by the wire**, `[+s_u(i·X), −s_v(i·X)]`.
  - `+s_u(i·X)` has one partner in `T_ij` (from `idxRay_dual_iff`), so the failure goes.
  - Built from each leaf's own index, the mistyped wire `[+u(0·X), −v(1·X)]` meets its own tests at both ends and is accepted (the study's (b1) argument).
  - Built from one index per link, the vehicle encodes `JoinsDual`, so rejection is circular, as in (c) and (d1). It also departs from ES2022 Def 4.17's index-free axiom star.

## 4. Obligation 3: not attempted

Obligation 2 fails, so the rejection of `⊢ X₀, X₁^⊥` and of #339's crossed `Γx` linking was not attempted. Note also that the probe has no Lean route to `¬ SingleClass` for the three-star wire union. Its links (`+u(X)`–`−u(0·U)`) are not renaming links, which is the (V0) gap again.

## 5. Does ES2022 Def 5.14's reading of disjointness bear on this?

No, not on obligations 1–2.
- Neither the counterexample nor the wire failure uses disjointness. Both concern a *single* index `i`: Def 6.1's first clause (`Ω(A,i,t) + [+t.p_A(t), +t.p_B(u)] = Ω(B,j,u)` when `i = j`), read as #350's `AxiomRealised`. Def 6.1's second clause, disjointness for `i ≠ j`, is not involved.
- The library's `PreBehaviour.Disjoint` is the Def 5.14 reading (`NoLinkAcross`, *Lean*). Whether `Ω_i(u)` and `Ω_j(u)` are disjoint in that sense at one site was not checked.
- This also leaves the #58 correction standing: the study's set-disjointness remark does not decide anything here.

## 6. Conclusion and recommendation

- **(b2) as the study stated it fails at obligation 2** (*Lean*), with an index-free wire, an index-carrying generator-only basis and pairwise partners. The study's §3(b2) "axioms realised, plausible" and "`[+w(Y)]` in every `Ω i w`" should be read as refuted for that basis.
- **The representation change it points to.** Either the basis must be closed under the wire's generic ends ((V0): `[+ℓ(X)]` in each `Ω_i`), or partner counting must become joint ((V2)), or the wire must carry the index ((V3), circular).
  - Only (V0) keeps both the index-free vehicle and the linear base.
  - (V0) needs a missing foundation first: a classes-are-components theorem for linear constellations whose links are unifiable but not renamings ("one class iff a tree with solvable equations").
- **Recommendation:**
  - Keep (c) (syntactic typing, `JoinsDual`) as the next PR, as the study proposed. This experiment strengthens that choice.
  - Record on #58 that (b2) with a generator-only basis is refuted in Lean (`not_iAxiomRealised`), and that (V0) is the only open (b2) route.
  - If index sensitivity is pursued later, the next experiment is the non-renaming class lemma on two- and three-star examples, before any (V0) realisation proof.
