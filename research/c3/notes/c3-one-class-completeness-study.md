# C3 study: completeness and nondegeneracy for the one-class located semantics `⟦⊢Γ⟧¹`

*2026-11-21. Base: main `e613f39` (after #354). Scoping study for #58's C3 programme. No PR, nothing pushed, no comments.*

**Evidence labels.**
- *Lean (name)*: a library theorem at `e613f39`.
- *Probe (file: name)*: checked by `lake env lean` in `$S/f-onecomp/Probe/`, outside the library. No `sorry`, no `native_decide`, no new axioms; `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`.
- *By hand*: argued here, not formalised.
- *Source*: ES2022 = Eng–Seiller, arXiv 2207.08465v1, rendered page numbers.

**Scope of every claim.** Each is a reconstruction (#58's evidence label 6). It is read counting classes, on the library's ray-injective execution, at the stable sites (`stableLocations`, `selectStable`), in #292's linear universe `𝒰_L`, with #342's `O¹_L` (`OneAt`). None of it is ES2022 Lemma 6.8, Def 6.13, Thm 6.12 or Thm 6.14 as printed: those use `⊥¹`/`⊥^R` among all constellations with no universe (§6.2, pp. 56–57). Nothing here is on sets of entries.

## 1. The question

#350/#354 give soundness: over a `OneClassBasis` with `AxiomRealised`, the polarised vehicle `[+s_u, −s_v]` of every MIX-free derivation lies in `⟦⊢Γ⟧¹` (*Lean, `OneClassBasis.vehicle_mem'`*). Three gates are open.
- **(a) Completeness**: does `oneVehicle ∈ ⟦⊢Γ⟧¹` imply `CorrectMLL`?
- **(b) Adequacy and nondegeneracy**: does (N) hold over `atomBasis`? Is there a basis that discriminates atoms and still realises the axioms?
- **(c)** Is the by-hand impossibility for #321's all-positive vehicle cheap to formalise?

A side question: is the blank star `[X]` a defect of `𝒰_L`?

## 2. A tool used throughout: `𝒰_w` at one site is a sign count (by hand)

A selected ray located at a stable site `ℓ` is `±ℓ(Y)` for a single variable `Y`. The reason is that `Locations.At` asks for the colour-erased term to be the pattern `ℓ(X)` renamed (*Lean, `stableLocations`, `Locations.At`*).
- **Every diagram unifies.** Links equate variables only, so the diagrams of `𝒰_L` unify whatever their shape.
- **`O¹` is graph theory.** Read stars as vertices and links between opposite signs at one site as edges. Unselected rays never link (*Lean, `blank_noLinkAcross` pattern*).
- **What linearity says at a site.** There are at most one `+` and one `−` there, or rays of one sign only.
- **One class.** With at most one partner, one class means a nonempty connected acyclic graph (*Lean, `AtMostOnePartner.singleClass_iff`*).

**At one site `w`**, a member's relevance to `O¹` is fixed by its stars' sign profiles `(p⁺, p⁻)`; unselected rays are padding. Write:
- `E = ∅`;
- `Bl` = a blank star;
- `P` = one star with one `+s_w`;
- `N` = one star with one `−s_w`;
- `P≥2`, `N≥2` = one star with several rays of one sign;
- `D` = `P ⊎ N`.

Every other member is related to nothing. The relation `O¹_w` is exactly `E ~ {Bl, P, N, P≥2, N≥2, D}` and `P ~ N`, with nothing else. So the one-class behaviours at `w` are eight sets, in four negation pairs:

| `A` | `∅` | `{E}` | `{P}` | `{N}` |
| --- | --- | --- | --- | --- |
| `¬A` | `𝒰_w` | `Λ = 𝒰_w^live ∖ {E}` | `{E, N}` | `{E, P}` |

This matches #345's calibration: `atom = {[+s_w]}^⊥⊥ = {P}` (*Lean, `posAtom_mem`, `negAtom_mem_neg`*). #354's `unitBasis` is `{E}` and its `emptyBasis` is `∅`.

## 3. Item 1: polarised switching tests

**Sign-blindness.** Class counting is invariant under a flip of polarity at any set `M` of sites, applied to both sides. *Probe (PolarisedStrict: `singleClass_flipAt_iff`, `linearAt_flipAt_iff`, `oneAt_flipAt_iff`)*, from #312's `linkCorrespondence_flipAt` and #205's `LinkCorrespondence.singleClass` (*Lean*). The right isomorphism is `flipAt`, an involution that keeps links. #353's `depolarise` is a projection, not invertible, and is not needed.

**Definitions** (*Probe*):
- `negLeafSites Γ`: the sites of the leaves labelled `Xᵢ^⊥`.
- `polarisedTest Γ ϕ := flipAt (negLeafSites Γ) (switchingTest Γ ϕ)`. It has `−s_x` at a leaf of `Xᵢ` and `+s_x` at a leaf of `Xᵢ^⊥`, the opposite of `oneVehicle` at every leaf.
- `StrictOneP Γ V`: `V ∈ 𝒰_{leafSites Γ}`, and one class against every `polarisedTest Γ ϕ`.

**Verdict: the transfer is proved.** All of #337 transfers.
- `strictOneP_iff`: `StrictOneP Γ V ↔ StrictOne Γ (flipAt N V)`. *Probe*
- `flipAt_orient`: for `JoinsDual Γ L`, `flipAt N (linkingVehicle (orient Γ L)) = oneLinkingVehicle (orient Γ L)`. This is an equality, from #353's `orient_typed`. *Probe*
- `correctMLL_iff_strictOneP_of_linking`: for a linking `L` of `⊢Γ` with `JoinsDual Γ L`, `(structureOf Γ L).CorrectMLL ↔ StrictOneP Γ (oneLinkingVehicle (orient Γ L))`. *Probe*
- `Derivation.correctMLL_iff_strictOneP` and `Derivation.strictOneP_of_mixFree`. *Probe*
- The structure form, `p.CorrectMLL ↔ StrictOneP Γ (flipAt N V)` for #337's eligible `p`, is the same one-line transfer. *By hand*

As with `StrictOne`, `StrictOneP` ignores atom indices. It does see polarities, through `N`.

**Lemma 6.8 analogue.** For `V ∈ ⟦⊢Γ⟧¹`, `OneAt V (polarisedTest Γ ϕ)` for every `ϕ`, so `⟦⊢Γ⟧¹ ⊆ StrictOneP Γ`. **Verdict: by hand, under a basis hypothesis.**

The hypothesis is **`AtomicTests¹ Ω`**: `[+s_w] ∈ Ω i w` and `[−s_w] ∈ ¬Ω i w`, for all `i` and `w`. It is the one-class companion of #307's `LocatedBasis.AtomicTests`.

The induction is on formulas: `polarisedTest` of `C` at `w` lies in `Ω.tests C w = ¬⟦C⟧¹_w`.
- **`Xᵢ`**: `[−s_w] ∈ ¬Ω`, by the hypothesis.
- **`Xᵢ^⊥`**: `[+s_w] ∈ Ω = ¬¬Ω`, as `Ω` is a behaviour.
- **⅋**: the test is `test_A ⊎ test_B` (*Lean, `locatedTest_par_left`/`_right`*), in the pre-tensor of `¬A` and `¬B`. That lies in `tensorOneAt (¬A) (¬B) = ¬(A ⅋ B)` (*Lean, `pretensor_subset_tensorOneAt`, `negOneAt_parOneAt`*).
- **⊗**: the test is `[rootA ++ rootB] ⊎ restA ⊎ restB` (*Lean, `locatedTest_tensor`*). It needs a **star-fusion lemma**. Suppose `X ⊎ [s₁]` and `Y ⊎ [s₂]` are one class in `𝒰_{L₁}` and `𝒰_{L₂}`, with `L₁` and `L₂` apart. Then `X ⊎ Y ⊎ [s₁ ++ s₂]` is one class in `𝒰_{L₁∪L₂}`.
  - *Why it holds*: rays and partners are unchanged and no link crosses. Identifying one vertex of each of two trees gives a tree.
  - *How it is used*: apply it with `X = restA ⊎ a` and `Y = restB ⊎ b` for `a ∈ A` and `b ∈ B`. This puts the test in `¬(A ⊙ B) = ¬(A ⊗ B)` (triple orthogonal).
- **Sequent**: `polarisedTest Γ ϕ` lies in `Ω.placedTests (rootPlacement Γ 0)`. Both end in `∅` (`conclusionsTest`), so it lies in `¬⟦⊢Γ⟧¹ = ¬¬placedTests`. This needs `placedSites (rootPlacement Γ 0) = leafSites Γ` for the universe part, an expected small lemma.

The library has no star-fusion lemma. #301's `MergeSetup` fuses two stars *along a link* and erases its rays. Neither `singleClass_of_reach` nor `AtMostOnePartner.singleClass_iff` fuses stars that have no link. This is the one substantial new proof.

**Why the source's obstacle does not arise.** ES2022 p. 56 says Lemma 6.8 fails for `⊥¹` at the base case, which is a general atomic sequent. Here `⟦⊢Γ⟧¹` is *defined* as the orthogonal of the pre-tensor of formula tests (#350's `placed`). So the sequent level is free, and the atomic case becomes the explicit hypothesis `AtomicTests¹`. Under `⊥^fin` the atomic case was automatic, by strong normalisation (Lemma 6.8's proof, p. 55).

**Completeness.** Over `Ω` with `AtomicTests¹`, for a linking `L` with `JoinsDual Γ L`: `Ω.sequent Γ (oneLinkingVehicle (orient Γ L)) → CorrectMLL`.
- **Verdict:** by hand. Its last step is checked: *Probe (`correctMLL_of_mem`)*, which takes the Lemma 6.8 analogue as the hypothesis `h68`.
- **With soundness, an iff** (*by hand*): `Ω.sequent Γ (oneLinkingVehicle (orient Γ L)) ↔ CorrectMLL`, for `Γ ≠ []`, over `Ω` with `AxiomRealised ∧ AtomicTests¹`. The route is #331's `correctMLL_iff_mixFree_derivable`, then `vehicle_mem'`, then #353's `Derivation.oneVehicle_orient`.
- **Unlike Thm 6.14,** it needs no provability hypothesis.
- **Equality with `StrictOneP` fails at a lone positive atom, by hand.** `⟦⊢X⟧¹ = {P}`, while `StrictOneP [X] = {E, P}`, as `∅ ⊎ [−s₀]` is one class. At `X^⊥` both are `{E, N}`. Only the inclusion is claimed.

## 4. Item 2: (N) over `atomBasis`

**Verdict: (N) holds at `X ⅋ Y` (by hand). In general it is by hand, conditional on the Lemma 6.8 analogue.**

- **The witness at `X ⅋ Y`.** `⟦Xᵢ⟧¹_u = {P_u}` and its negation is `{E, N_u}`. So `⟦Xᵢ ⅋ Xⱼ⟧¹_w` is the set of `V` related to `E`, `N_u`, `N_v` and `N_u ⊎ N_v`. That forces exactly one `+s_u`, one `+s_v`, no negative ray and one star. So `⟦Xᵢ ⅋ Xⱼ⟧¹_w = {[+s_u, +s_v, unselected…]}`, which is nonempty: it holds #315's *unpolarised* link star. The tests are nonempty too (`E ⊎ E`).
- **Every formula, by hand.** From the Lemma 6.8 analogue, `polarisedTest` of `C` is a test of `C`. By De Morgan (*Lean, `negOneAt_tensorOneAt`, `negOneAt_parOneAt`, `negOneAt_negOneAt`*), `⟦C⟧¹ = ¬⟦C^⊥⟧¹` holds the polarised test of `C^⊥`. So every formula is proper over every basis with `AtomicTests¹`, and `atomBasis` is one (*Lean, `posAtom_mem`, `negAtom_mem_neg`*). Check at `X⅋Y`: the test of `X^⊥ ⊗ Y^⊥` is `[+s_u, +s_v]`, as above.
- **The blank star.** `atomBasis`'s atomic tests exclude it: `[X] ⊎ P` has two classes, so `Bl ∉ {E, N} = ¬⟦X⟧¹`. `unitBasis = {E}` fails because `¬{E} = Λ` holds `Bl`, `P`, `N` and the rest. That is #354's `[X] ⊎ [X]` (*Lean, `unitBasis_par_empty`*).

## 5. Item 3: a basis that discriminates atoms

**Verdict: refuted at one address, by hand, from §2.** Write `Ω_w = Ω i w`. `AxiomRealised` for `i` and `u ≠ v` means `[+u, −v] ⊥ a ⊎ b` for every `a ∈ ¬Ω_u` and `b ∈ Ω_v`. That holds iff one of three things is true:
- `¬Ω_u = ∅`, or `Ω_v = ∅` (the tests are then `∅^⊥⊥ = ∅`); or
- `¬Ω_u ⊆ {E, N}` and `Ω_v ⊆ {E, P}`, that is, `P ∈ Ω_u` and `Ω_v ⊆ {E, P}`.

With infinitely many addresses this leaves three options for each index: `Ω_i ≡ ∅`, `Ω_i ≡ 𝒰`, or `Ω i w ∈ {{P}, {E,P}}` at every `w`.
- The third option is exactly `AtomicTests¹`. So nondegenerate `AxiomRealised` coincides with `AtomicTests¹`, by hand.
- Any two nondegenerate indices share `[+s_w]` at every address.
- **So** a basis with `⟦Xᵢ⟧¹_w ∩ ⟦Xⱼ⟧¹_w = ∅` for `i ≠ j` realises the axioms only if all but one index is interpreted by `∅` everywhere. This is degenerate: (N) fails there.

**Consequence: the semantics cannot check atom indices.** The mistyped axiom `⊢ X₀, X₁^⊥` is accepted over `atomBasis` (*Probe (AtomBlind: `mistyped_sequent`)*). By hand it is accepted over every nondegenerate axiom-realising basis. Completeness therefore certifies the skeleton and polarities, not the atom indices, just as #337's `StrictOne` does.

**Reading ES2022 Def 6.1 (p. 53).** Its disjointness compares `Ω(A, i, t)` and `Ω(B, j, u)`, which sit at different symbols `p_A`. The library's `.address w` sites do not carry the formula or the atom. The obstruction is the site system: with pattern `ℓ(X)`, nothing at a site can hold `i`.
- **A remedy, not assessed further.** Sites labelled by `(address, atom index)`, or patterns `ℓ(i·X)`. These change `leafSites`, the vehicles and the tests together.

## 6. Item 4: the blank star

**Verdict: not a defect of `𝒰_L`. Keep it, and put nondegeneracy on the basis. By hand.**
- **What it does.** `[X]` is related only to `E`. It is ES2022 Lemma 6.5's uncoloured constellation (p. 54), which under `⊥^fin` lies in every orthogonal and under `⊥¹` in almost none. It matters only for bases holding `E` with no selected ray, that is `{E}` and `Λ`. Under `AtomicTests¹` it lies in no `⟦C⟧¹` and in no test set, by hand.
- **Removing it fixes nothing.** Exclude stars with no selected ray: over `unitBasis`, `⟦X₀ ⅋ X₀⟧¹` is still empty, as `V` must meet both `P_u ⊎ P_v` and `N_u ⊎ N_v`, which asks for exactly one `−s_u` and exactly one `+s_u` without the other (by hand).
- **Excluding uncoloured rays breaks a lot.** #342's elimination erases foreign rays to `X` and merges to `[+s_u, X, X]`, so `sitesEliminable_oneAt`, `biorthogonalIn_extend_oneAt`, `oneAt_cross` and everything downstream (#345 associativity, #350/#354 soundness) would leave the universe.
- **Excluding blank stars only breaks less, but still breaks.** Elimination can produce a blank star from a star whose rays are all foreign. #354's `not_oneAt_blank`, `interp_nonempty_of_placed` and `tests_left_of_tensor` use `[X]` as their witness. They would need another witness pair (`P`, `N` works, by hand).

## 7. Item 5: the impossibility for the all-positive vehicle

**Verdict: by hand, sharpened. Not cheap alone; cheap after a single-site profile lemma.**

The sharpened statement: by §2, `[+u, +v] ∈ Ω_u ⅋ ¬Ω_v` for all `u ≠ v` iff `Ω_i ≡ ∅` or `Ω_i ≡ 𝒰`.
- **Why.** Nonvacuously it needs `P ∈ Ω_u` and `Ω_v ⊆ {E, N}`, and every address plays both roles.
- **So** the all-positive axiom is realised only by indices that are not proper. This is stronger than #350's docstring, which ends at "one of the two sets is `{∅}`". The witness is `{E}`, which fails as well.
- **Cost of a Lean proof.** It needs sign-profile reasoning over arbitrary members of `𝒰_w`: about 300+ lines from scratch. Soundness does not depend on it. Defer it to a "single-site profile" lemma, which would also make §5 and the §4 table checkable.

## 8. Probes

`$S/f-onecomp/Probe/`, checked against `e613f39` with `lake env lean` in about 1 s each, using the built `.lake`.

- **`PolarisedStrict.lean`** (imports `LocatedOneClassOrientation`, `LocatedPolarityFlip`, `LocatedStrictMLL`), 14 declarations:
  - `singleClass_flipAt_iff`, `linearAt_flipAt_iff`, `oneAt_flipAt_iff`;
  - `negLeafSites`, `polarisedTest`, `StrictOneP`, `strictOneP_iff`;
  - `flipAt_linkStar`, `flipAt_linkingVehicle`, `flipAt_orient`;
  - `correctMLL_iff_strictOneP_of_linking`, `Derivation.correctMLL_iff_strictOneP`, `Derivation.strictOneP_of_mixFree`;
  - `correctMLL_of_mem` (conditional on `h68`).
- **`AtomBlind.lean`** (imports `Calibration.LocatedOneClassSoundnessExamples`): `mistyped_placed` and `mistyped_sequent`.

**Not checked anywhere.**
- The star-fusion lemma and the Lemma 6.8 analogue.
- (N) beyond atoms.
- The single-site classification (§2) and everything derived from it in §§5–7.
- `placedSites (rootPlacement Γ 0) = leafSites Γ`.

## 9. Recommendation: two PRs

**PR 1, "Polarised switching tests for the one-class semantics"** (P module `LocatedOneClassTests`, after `LocatedOneClassOrientation` and `LocatedPolarityFlip`). Small, as it is the probe moved in.
- **Statements.** `oneAt_flipAt_iff`, `polarisedTest`, `StrictOneP`, `strictOneP_iff`, `flipAt_orient`, `correctMLL_iff_strictOneP_of_linking`, the eligible-structure form, `Derivation.strictOneP_of_mixFree`.
- **Hypotheses.** `IsLinking Γ L` and `JoinsDual Γ L`, or #337's eligibility. No basis.
- **Calibration.**
  - The polarised test of `tensorAxioms` is `[−s_{0l}, −s_{0r}] ⊎ [+s₁] ⊎ [+s₂]`, and `tensorAxioms.oneVehicle` passes it.
  - `mixAxioms.oneVehicle` fails `StrictOneP`.
  - The unflipped #337 test fails against `oneVehicle` at `⊢ X₀, X₀^⊥`: `[+s₀, −s₁] ⊎ [−s₀] ⊎ [−s₁]` puts two `−` at `s₁`, so `−s₁` has no partner and `[−s₁]` is isolated.
- **Not claimed.** Any relation to `⟦⊢Γ⟧¹`. Atom-index typing. Def 6.13 as printed.

**PR 2, "Completeness of the one-class semantics for MLL linkings"** (P module `LocatedOneClassCompleteness`). This is the gate.
- **Statements.**
  - (i) `singleClass_fuse`: the star-fusion lemma of §3, in `𝒰_{L₁∪L₂}`, for `L₁` and `L₂` apart.
  - (ii) `OneClassBasis.AtomicTests` and `polarisedTest_mem_tests`: the formula-level Lemma 6.8 analogue.
  - (iii) `sequent_subset_strictOneP`.
  - (iv) `mem_iff_correctMLL`: for `Γ ≠ []`, `IsLinking Γ L`, `JoinsDual Γ L`, and `Ω` with `AxiomRealised` and `AtomicTests`, `Ω.sequent Γ (oneLinkingVehicle (orient Γ L)) ↔ (structureOf Γ L).CorrectMLL`.
  - (v) `proper_of_atomicTests`: every formula is proper, via (ii) and De Morgan.
- **Proof route for (i).** Use `AtMostOnePartner.singleClass_iff`: nonempty, reach, acyclic. Fusion keeps rays and partners. Reach composes through the fused star. A cycle would have to pass between the two sides, and no link crosses. An alternative is an auxiliary link at a fresh site, then `MergeSetup.singleClass_iff`, but the erased rays shift ray indices, so the direct route looks cheaper. Expect a few hundred lines.
- **Calibration.**
  - `atomBasis.AtomicTests`.
  - `[+s_u, +s_v] ∈ ⟦X₀ ⅋ X₁⟧¹` over `atomBasis`, closing #354's open item at `atomBasis`.
  - `mixAxioms` rejected through completeness.
  - `unitBasis` and `emptyBasis` fail `AtomicTests`.
  - `mistyped_sequent`: the semantics does not check indices.
- **Not claimed.**
  - Equality `⟦⊢Γ⟧¹ = StrictOneP Γ`: it fails at a lone `X`.
  - Discrimination of atoms: refuted by hand at one address (§5).
  - That `AtomicTests` follows from `AxiomRealised`: by hand only, modulo degenerate indices.
  - ES2022 Lemma 6.8, Def 6.13 and Thm 6.14 as printed.
  - Cut, units, sets of entries, labelled sites.

**Later, optional.** A single-site profile lemma for `𝒰_w` would make §2's table, §5's refutation and §7's impossibility formal (gate (c)). It is not needed for PRs 1 and 2.
