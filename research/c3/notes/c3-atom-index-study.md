# C3 study: can the located semantics discriminate atom indices?

*2026-11-22. Base: main `50290da` (after #356). #357 merged during the study (`ab1164c`); its results are cited as merged. Scoping study for #58's C3 programme: no PR, nothing pushed, no comments.*

**Evidence labels.**
- *Lean (name)*: a library declaration on main.
- *Probe (file: name)*: checked with `lake env lean` in `$S/f-index/Probe/` against `50290da`. No `sorry`, no `native_decide`, no new axioms. `#print axioms` shows a subset of `propext`, `Classical.choice`, `Quot.sound`.
- *By hand*: argued here, not formalised.
- *Source*: ES2022 = Eng–Seiller, arXiv 2207.08465v1, rendered page numbers.

**Scope.** Every claim is a reconstruction (#58's evidence label 6): the library's ray-injective execution, counting classes, #292's linear base, stable sites, #342's `O¹_L` (`OneAt`) for the one-class semantics `⟦⊢Γ⟧¹` and #302's `O_L` for the MLL+MIX semantics `⟦⊢Γ⟧`. It is not ES2022 Def 6.1, Lemma 6.8, Def 6.13 or Thm 6.14 as printed.

## 1. The question

`⟦⊢Γ⟧` and `⟦⊢Γ⟧¹` see leaf sites and polarity, not atom indices.
- `⊢ X₀, X₁^⊥` is accepted: *Lean (`LocatedOneClassCompletenessExamples.mistyped_sequent`, #357)*, re-checked as *Probe (AtomBlind: `mistyped_sequent`)*. For MIX, *Lean (`MismatchedLiteralExamples.mismatched_mem_untyped`, #318)*.
- So #357's `mem_iff_correctMLL` and #337's `strictOne_iff_mixFree_derivable` take `JoinsDual Γ L` as a hypothesis. The reviews of #356 and #357 rate this "atom-index adequacy" as the top open issue for C3.

**Question.** What change to the located setting would make membership, together with the tests, imply `JoinsDual`? At what cost to the existing theorems?

## 2. Why the present setting cannot discriminate: the wire factorises

This argument decides between the candidates.

1. **Payloads are variables.** `Locations.At ℓ r` asks that `underlying r` be the pattern `ℓ(X)` *renamed* (*Lean, `Locations.At`, `stableLocations`*). So a located ray is `±ℓ(x)` (*Lean, `underlying_of_stableAt`*), and an index payload `±ℓ(i·X)` is located nowhere (*Probe (AtomIndex: `idxRay_not_at`)*; #304's `constRay_not_at` is the constant case).
2. **So every diagram unifies.** Links are between variants (*Lean, `LocatedAt.renamingLinked`*). Classes are components (*Lean, `AtMostOnePartner.singleClass_iff`*), and `OneAt` is graph theory (one-class study §2).
3. **The wire is a cut vertex.** The vehicle star `[+s_u(X), −s_v(X)]` shares `X` across its two rays, but by (2) that sharing never constrains anything. Against a test `a ⊎ b`, with `a` at `u` and `b` at `v`, the union is a tree iff the `a`-side and the `b`-side are trees through the wire.
   - MIX: *Lean (`ConnectorAdequate.mix`, `linearBase_glued`, #304)*.
   - One class: star fusion (*Lean, `singleClass_fuse`, #357*) for one direction. The converse, splitting at the wire, is *by hand*.
4. **So realisation is rectangular.** "`[+u, −v]` realises atom `i` at `u` against atom `j` at `v`" is `A(i) ∧ B(j)` for nondegenerate indices.
   - For one class: `A(i)` is `[+s_u] ∈ Ω i u` and `B(j)` is `[−s_v] ∈ ¬Ω j v` (one-class study §5; *by hand*).
   - Hence realising `(i,i)` and `(j,j)` realises `(i,j)`. For MIX this is *Lean (`LocatedBasis.not_separates`)*. For one class it is *by hand* from (3).

**Consequence.** Discrimination needs the wire to carry a constraint between its two ends. #304's docstring names the options: "a pole that observes a coupled constraint, a connector carrying a relevant typed or unification relation, or locations ... that keep the source's atom". Each candidate below is judged by whether it breaks (1)–(4).

## 3. The candidates

### (a) Sites labelled by (address, atom index)

**Definition.**
- `StableSite.address (w : SequentVertex) (i : Nat)`, colour keyed injectively on `(w, i)`.
- `leafSites Γ ℓ := ∃ x, IsLeaf Γ x ∧ ℓ = .address x (atomIndex Γ x)`.
- The vehicle star is `[+s_{(u,idx u)}(X), −s_{(v,idx v)}(X)]`, so the vehicle now depends on `Γ`.
- The basis is `Ω i (w, i)`.

**Verdict: no discrimination (by hand).**
- For a fixed `Γ`, each leaf `x` has exactly one index. So `ρ_Γ : .address x ↦ .address x (idx x)` is injective on `leafSites Γ`.
- Sites enter `OneAt` and `LinearAt` only through colour equality (*Lean, `dual_stableRay_iff`*). So both relations are invariant under an injective renaming of sites, applied to both sides (*by hand*; the same pattern as #312's `flipAt`).
- Vehicle, tests and basis all transport along `ρ_Γ`: (a)'s basis is the old basis `Ω' i w := ρ⁻¹(Ω i (w, i))`. So every membership fact is the same as today. In particular the mistyped `[+s_{(u,0)}, −s_{(v,1)}]` is accepted over the transported `atomBasis`.
- The task's caution is right: a linking star *always* joins two different sites. Index labels only rename them. The test pieces at `(u,0)` and `(v,1)` still meet the wire independently, as in §2(3).

**A side effect.** ES2022 Def 6.1's "otherwise disjoint" becomes trivially satisfiable at distinct sites: `{[+s_{(w,0)}]}` and `{[+s_{(w,1)}]}` share no member. Yet nothing is rejected. So disjointness at *different* locations is not what types axioms (*by hand*). See §5.

**Theorems.** All survive up to the renaming. Every statement mentioning `leafSites`, `linkingVehicle`, `oneLinkingVehicle`, `switchingTest`, `polarisedTest`, `formulaSites` or `placedSites` would need re-plumbing with `Γ`, from #307/#319 to #357. **Cost:** large churn for no gain.

### (b) Patterns `ℓ(i·X)`: an index term inside the ray

There are two readings, and they behave differently.

**(b1) Index as part of the location.** Locations are `StableSite × ℕ`, with pattern `(ℓ, i) ↦ ℓ(i·X)`. This is admitted by the library's `Locations`: one variable, and distinct locations have no common instance (*Probe (AtomIndex: `indexedLocations`)*). `At (ℓ,i)` allows exactly `±ℓ(i·Y)` (*Probe: `idxRay_at_indexed`*).
- **Links.** `+ℓ(i·X)` and `−ℓ(j·X)` link iff `i = j` (*Probe: `idxRay_dual_iff`*). So unification does refuse cross-index links.
- **But the vehicle's rays carry their own leaf's index.** The mistyped wire is `[+u(0·X), −v(1·X)]`, and its rays meet tests at `(u,0)` and `(v,1)`, where they do link. This is (a) with the index moved from the colour to the argument, and the same renaming argument applies (*by hand*).
- **Worse than (a).** `(ℓ,0)` and `(ℓ,1)` share a colour, so the system is not colour-separated (*Probe: `indexedLocations_not_colourSeparated`*). `Locations.ColourSeparated` is assumed by #292's split (`LinearLocated`), `LinearFreezing`, `ProofStructureAddressColour` and `LocatedCutElimination`.
- **Verdict:** no discrimination, and it breaks cut-side infrastructure.

**(b2) Index in the payload, carried by the basis.** Locations stay `StableSite`, but rays at `ℓ` may be any *instance* of `ℓ(X)`: `InstanceAt ℓ r := ∃ θ, underlying r = subst θ (ℓ(X))`. Then `±ℓ(i·Y)` is located at `ℓ` (*Probe: `idxRay_instanceAt`*).
- **The vehicle is unchanged:** `[+s_u(X), −s_v(X)]` is index-free, as in ES2022 Def 4.17 (p. 36).
- **The basis carries the index.** For example `Ω i w := {[+s_w(i·Y)]}^{⊥¹⊥¹}`, so atomic tests are `[−s_w(i·Y)]`.
- **What changes.** A variable payload links with every index (*Probe: `stableRay_dual_idxRay`*), so pairwise links, partners and the dependency graph are as before. But the diagram `[−u(i·Y)] — [+u(X), −v(X)] — [+v(j·Z)]` has equations `X = i·Y`, `X = j·Z`. These are solvable iff `i = j` (*Probe: `wire_joint_unsat`, `wire_joint_sat`*). The shared `X` now transports the index across the wire, which is exactly the coupled constraint §2 asks for.
- **Rejection, one class: yes (by hand).**
  - `SingleClass` counts *correct* saturated diagrams (*Lean, `RawConstellation.SingleClass`*).
  - Saturation is maximality among *all* ray-injective diagrams, not only correct ones (*Lean, `RayInjectiveSaturated`*). So the unique saturated diagram of a tree-shaped union is the whole component, and a failed unification leaves zero classes.
  - So `⊢ X₀, X₁^⊥`'s wire against `[−u(0·Y)] ⊎ [+v(1·Z)]` is not one class.
  - At `Γx = ⊢ X₀⊗X₁, X₀^⊥⅋X₁^⊥` with the crossed `Lx`: any polarised test carrying `[−a(0·Y)]` at the `X₀` leaf and `[+b'(1·Z)]` at the `X₁^⊥` leaf is joined by the wire `a–b'`, and fails the same way.
  - In general, with payloads `i·(variable)` at leaves, a variable meets a head constant only through a wire. So a one-class component unifies iff every wire joins equal indices, which is `JoinsDual` once polarity is fixed by #356's flip (*by hand*).
  - This needs the ⅋/⊗ test stars to be unaffected by sharing `X` across leaves. They are, because constants sit above variables and variables are equated only with variables or wire variables (*by hand*).
- **Rejection, MIX (`⟦⊢Γ⟧`, `FiniteClasses`): no (by hand).** A failed unification removes correct classes and never adds one, and partners are pairwise and payload-blind at the wire. So it can only help membership. (b2) is a one-class remedy.
- **Axioms realised (by hand, plausible; open in detail).**
  - Contracting the wire (a degree-2 vertex once both ends are partnered) gives: wire `⊥¹ a ⊎ b` iff `a ⊥¹ reloc_{v→u}(b)`, plus degenerate cases where an end has no partner.
  - So `(i,i)` is realised when `Ω i` is relocation-invariant (ES2022 Def 6.1's first clause; #302's adapter).
  - `(i,j)` is rejected as soon as some `a ∈ ¬Ω i u` with a ray `−u(t)` meets some `b ∈ Ω j v` with `+v(s)`, where `t` and `s` don't unify. For the generators above that is `t = i·Y`, `s = j·Z`.
  - So the condition is *non-inclusion of relocated atom behaviours at one location*, not disjointness. `[+w(Y)]` lies in every `Ω i w` above, so they are not disjoint, yet they still discriminate.
  - #304's no-go is avoided because §2(1) fails. It is not refuted: `not_separates` is about `stableLocations`.
- **Theorems.** §2(1)–(2) are foundations.
  - **Break or need re-proof:** `Locations.At.variant`, `underlying_of_stableAt`, `LocatedAt.renamingLinked`. `RenamingLinked` occurs in 39 modules. Everything that reads classes as components needs re-proof with a unification side condition: `AtMostOnePartner.singleClass_iff`, finite classes iff acyclic, #342's `MergeSetup` (merging along a link now substitutes), `sitesEliminable_oneAt`, #345, #350/#354 soundness, #356 `strictOneP_iff` (on the new universe), and #357 star fusion and completeness.
  - **Unchanged, as statements about `stableLocations`:** #319, #321, #327/#328, #337, and #339/#344 certification.
  - **Cost:** a parallel "payload universe" stack. The one-class and located modules it would mirror are about 10k lines (*`wc`*), plus a new lemma that a component is one class iff it is a tree and its equations are solvable. Large.

### (c) Typing is syntactic; the semantics is a skeleton-and-polarity semantics

**Definition.** No change. Atom matching is `JoinsDual`, checked syntactically. The semantic theorems are read as skeleton- (MIX) or skeleton-and-polarity (one class) results.
- **Typed completeness:** *Lean (`mem_iff_correctMLL`, #357; `linkingVehicle_mem_iff_derivable`; `strictOne_iff_mixFree_derivable`)*.
- **Certification exactly under `JoinsDual`:** *Lean (`FixedLabelCertification.mixCertifiedAs_iff_joinsDual_of_proofLike`, `mllCertifiedAs_iff_joinsDual_of_strictOne`; `LocatedProofLikeCertification.exists_derivation_iff_joinsDual`)*.
- **Rejects mistyped:** no, by design. It is recorded, not hidden: `mistyped_sequent`, #339's `typed_candidate_false` at `Γx`.
- **Theorems:** all kept. **Cost:** documentation, plus the one-class certification bridge of §6 (small).

### (d) Other options

- **(d1) Tests per atom index, payload-free.** Add to `¬⟦⊢Γ⟧¹` graphs on leaves that depend on the indices.
  - At `⊢ X₀⊗X₁, X₀^⊥, X₁^⊥`, with leaves `a, b, a', b'`, the typed `{aa', bb'}` and the crossed `{ab', ba'}` are both `CorrectMLL`. The single-edge tests that keep the typed linking a tree are `ab`, `ab'`, `a'b` and `a'b'`. Of these, only `ab'` and `a'b`, the *cross-index* edges, reject the crossed linking (*by hand*).
  - Such tests are not generated from per-atom behaviours by the connectives: §2(4) says compositional tests can't produce them. The natural family is `(typed correct vehicles)^⊥`, which defines tests from `JoinsDual`. That is (c) in semantic dress.
  - **Cost:** moderate. **Value:** circular.
- **(d2) ES2022 Def 6.1's disjoint bases with another site system.** Def 6.1 (p. 53) asks `Ω(A,i,t)` and `Ω(B,j,u)` to be "disjoint" for `i ≠ j`. Two readings:
  - **Set-disjoint:** unsatisfiable under `⊥^fin` as printed (*by hand*). Lemma 6.5's proof (p. 54) puts every uncoloured constellation in every orthogonal, hence in every behaviour.
  - **Def 5.14 (p. 49), no link across:** at different addresses it is free, as in (a), and does not type. At one address it is a payload property, as in (b2).
  - So Def 6.1's discriminating content is (b2)'s, with the source's Def 4.9 addresses `p_A(…)` carrying the formula (p. 34; *by hand*). This is a reading, not a theorem.
- **(d3) A unification-sensitive pole on today's universe.** Payloads are variables, so there is nothing to observe (§2(2)). This is not available without (b2).

## 4. Summary table

Rejects = rejects `⊢ X₀, X₁^⊥` and `Γx`'s crossed `Lx` over some nondegenerate basis.

| Candidate | Rejects (one class) | Rejects (MIX) | Axioms realised / #304 no-go | Theorems kept | Cost |
| --- | --- | --- | --- | --- | --- |
| (a) (address, index) sites | no (by hand: renaming) | no | yes; no-go persists (renamed) | all, after `Γ`-plumbing | large churn, no gain |
| (b1) location `ℓ(i·X)` | no (by hand; probes 4, 6) | no | yes; no-go persists | all but colour separation (probe) | large, and a loss |
| (b2) payload instances, index in basis | **yes** (by hand; probes 2, 3, 5) | no (by hand) | plausibly yes for relocation-invariant `Ω` (by hand, open); no-go avoided | #319–#344 as `stableLocations` statements; one-class stack #342–#357 re-proved | large: a parallel universe |
| (c) syntactic typing | no (recorded) | no | yes (#357) | all | small |
| (d1) per-index tests | yes, if tests are defined from `JoinsDual` | — | trivially | all | moderate, circular |

## 5. Findings

1. **What actually discriminates is transport across the wire.** No site labelling can do it, because a linking star always joins two sites, and with variable payloads the wire is a cut vertex. Interaction then factorises per side, and realisation is rectangular (§2; MIX *Lean*, one class *by hand*).
2. **(a) and (b1) are renamings of today's semantics for each fixed `Γ`** (*by hand*). (b1) also loses colour separation (*probe*).
3. **(b2) is the only candidate here that breaks the factorisation.**
   - It needs a variable-free change to `Locations.At` (instances, not renamings), an index-free vehicle (already the case: the shared `X`), and index-carrying bases.
   - It rejects only under the one-class relation.
   - Its basis condition is non-inclusion of relocated atom behaviours, not Def 6.1's disjointness.
4. **ES2022 Def 6.1's set-disjointness is unsatisfiable under `⊥^fin` as printed** (*by hand*, pp. 53–54). Read via Def 5.14, it is satisfied trivially at distinct addresses and types nothing there.
5. **Open:** whether a basis meeting `AtomicTests` but with different `Ω i` (e.g. `{P}` and `{E,P}`) rejects `Γx`'s crossed vehicle in today's setting. Expected no (*by hand*: test pieces at positive leaves lie in `{E, N}` and at negative leaves in `{E, P}`, whatever the index), but not checked.

## 6. Probes

`$S/f-index/Probe/`, against `50290da`, `lake env lean`, a few seconds each.

- **`AtomIndex.lean`** (imports `Calibration.AtomSeparationExamples`).
  - Index terms: `idxTerm` (ground numerals `r`, `l·r`, …), `idxTerm_injective`, `subst_idxTerm`, `rename_idxTerm`, `subst_dot`, `rename_dot`, `dot_inj`.
  - (1) `idxRay_not_at`: `±ℓ(i·X)` is at no stable site.
  - (2) `InstanceAt`, `idxRay_instanceAt`: it is an instance of `ℓ(X)`.
  - (3) `stableRay_dual_idxRay`: `+ℓ(X)` links `−ℓ(i·X)`.
  - (4) `idxRay_dual_iff`: `+ℓ(i·X)` links `−ℓ(j·X)` iff `i = j`.
  - (5) `wire_joint_unsat` (`i ≠ j`) and `wire_joint_sat`: the wire diagram's equations.
  - (6) `indexedLocations` is a `Locations` system; `idxRay_at_indexed`; `indexedLocations_not_colourSeparated`.
  - Axioms: `propext`, `Quot.sound` only.
- **`AtomBlind.lean`** (from the one-class study, re-checked): `mistyped_sequent` over `atomBasis`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

**Not checked:**
- the site-renaming invariance of `OneAt` (§3(a));
- wire splitting (§2(3), one class);
- "a component is one class iff it is a tree with solvable equations" (b2);
- (b2)'s axiom realisation;
- §5 item 5.

The probes are term-level. They do not show `¬ SingleClass` of the three-star union, only that its equations are unsolvable. The step to `SingleClass` uses the library's definitions as cited, by hand.

## 7. Recommendation

**(c) now, with (b2) recorded as the research route if index-sensitive semantics is wanted later.**

Why:
- (a), (b1) and (d1) cannot or do not type non-circularly (§§3, 5).
- (b2) can, but only for `⊥¹`, and it rebuilds the foundations under the whole one-class stack (§3(b2)). Its own key lemma, axiom realisation by relocation-invariant bases, is still open.
- (c) loses nothing proved. It states the scope the reviews asked for: completeness for *typed* linkings, typing exactly `JoinsDual`.

**Next PR: "One-class certification with fixed labels: typing exactly under `JoinsDual`".** This is the one-class companion of #344's `mllCertifiedAs_iff_joinsDual_of_strictOne`.
- **Module:** P module `LocatedOneClassCertification`, importing `LocatedOneClassCompleteness` and `FixedLabelCertification`.
- **New definition:** `PolarityOriented Γ L` (each link goes from a leaf `Xᵢ` to a leaf `Xⱼ^⊥`, indices free).
- **Statements:**
  1. `flipAt_oneLinkingVehicle_of_oriented`: `flipAt (negLeafSites Γ) (oneLinkingVehicle L) = linkingVehicle L` under `PolarityOriented Γ L`. It generalises #356's `flipAt_orient` from `JoinsDual` to polarity only. *By hand*, small, since `flipAt_linkStar` already asks only for the endpoint signs.
  2. `mllCertifiedAs_typedSequent_of_mem`:
     - Hypotheses: `Ω.AtomicTests`, `IsLinking Γ L`, `PolarityOriented Γ L`, `Ω.sequent Γ (oneLinkingVehicle L)`.
     - Conclusion: `MLLCertifiedAs (structureOf Γ L) (seqLabel (typedSequent Γ L)) (typedSequent Γ L)`.
     - Route: `sequent_subset_strictOneP` (#357), then `strictOneP_iff` (#356), then (1), then #344's `mllCertifiedAs_typedSequent_of_strictOne`.
  3. `mllCertifiedAs_iff_joinsDual_of_mem`: under the same hypotheses, certification as `seqLabel Γ` with `⊢ Γ` holds iff `JoinsDual Γ L`.
- **Calibration** (`LocatedOneClassCertificationExamples`, role `C`):
  - `⊢ X₀, X₁^⊥`: in `⟦⊢Γ⟧¹` over `atomBasis` (#357's `mistyped_sequent`), certified with `⊢ X₀, X₀^⊥`'s labels, and not with its own (`¬ JoinsDual`).
  - `Γx` with the crossed `Lx`: membership over `atomBasis` by soundness on `typedSequent Γx Lx` plus definitional index-blindness (as #339's `Lx_mem`), `CorrectMLL`, and not certified as `seqLabel Γx`.
  - The η linking of `Γx`: certified as `seqLabel Γx`.
- **Docstrings / not claimed:**
  - not ES2022 Thm 6.14 or Def 6.1 as printed;
  - typing is not recovered from interaction; `JoinsDual` is exactly what is missing;
  - no index-sensitive sites or payloads; this study §§3, 5 records why (a)/(b1) cannot help and what (b2) would cost;
  - counting classes, stable sites, cut-free, #321's calculus, list sequents;
  - the refutations are over `atomBasis` only (§5 item 5 open).
- **Doc:** one boundaries line in `docs/located-linear-semantics.md`: "the located semantics is a skeleton-and-polarity semantics; atom typing is `JoinsDual`; index sensitivity would need payload instances (atom-index study)".

**Later, optional research (not a next PR).** A payload-universe calibration in role `C`: a single-site `InstanceAt` universe at two sites, with `OneAt` against the three-star union, showing `¬ SingleClass` for `i ≠ j` and `SingleClass` for `i = j`. It would turn §3(b2)'s rejection claim from *by hand* into *Lean* before anyone commits to the stack.
