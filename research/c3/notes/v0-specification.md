# (V0): an explicitly localised stellar semantics of MLL (specification, draft)

*2026-11-23. Branch `research/c3-v0-colour-selection` (never merged). Written after the
colour-selection study (`c3-v0-colour-selection.md`, #58 issuecomment-7095535266) and the user's
review of it: (V0) is retained as the chosen localised model, and is not to be forced into
equivalence with ES2022's unrestricted semantics. This note fixes the model's foundational choices
before more work builds on them. It promotes nothing; the definitions stay in the probes. (V0) is
experimental; (c), with syntactic typing under `JoinsDual`, stays the established reconstruction on
`main`. Posted on #58 as issuecomment-7096105061. Updated after the review of the cut study
(`c3-v0-cut.md`, issuecomment-7096695393): its results, a section on established boundaries, and
the open gates in the agreed order. Updated again after the review of cut with proof-net premises
(issuecomment-7097457627): that result, and the canonical-orientation convention (item 10). Then after the
reviews of associativity and completeness (issuecomment-7098578076, issuecomment-7100072727):
their results with their exact hypotheses, the boundaries they establish, the status, and the
approved promotion plan. Now carried on `research/c3-v0-completeness`.*

## The model

Each choice names the definition that realises it (`Probe/V0Objective.lean` unless stated) and the
hypothesis of the colour-selection study it carries (H1–H4).

1. **Constellations and execution.** The library's constellations at stable sites, executed by
   its ray-injective execution. The observation counts correct saturated classes (`SingleClass`).
   [H3]
2. **Rays.** A site ray `±ℓ(t)` (`ray b ℓ t`), with `ℓ` a stable site and `t` plain (any
   first-order payload, no colour), or plain padding (`ObjAt`). [H4]
3. **Selection.** Immaterial: on this universe, the site colours and all colours give the same
   links and the same model (`ProbeV0Colour.sameLinks_all`, `osequentAll_eq`).
4. **The universe at a location `L`**, `𝒰ᵒ_L` (`OU L`): #292's linear base (finite support, at
   most one partner for each ray, finitely many classes) and every ray objective at `L` or padding
   (`OLocated L`). [H3, H4]
5. **Orthogonality** (`OOneAt L X Y`): `X ⊎ Y` lies in `𝒰ᵒ_L` and has exactly one correct saturated
   class. [H3]
6. **Negation is relative** (`oneg L A`): the orthogonal of `A` inside `𝒰ᵒ_L`, with `L` the
   location of the formula negated. It is not the unrestricted orthogonal cut down to `𝒰ᵒ_L`
   (`ProbeV0Colour.onegU_of_oneg` gives one inclusion only). [H1]
7. **Atoms** (`OΩ`): `Ωᵒ_i(ℓ) = ¬¬{[+ℓ(X)], [+ℓ(i·Y)]}` at the leaf site `ℓ`. Occurrences of one
   atom at other sites are relocations of it (`ProbeV0Ident.image_OΩ`), not the printed adapter of
   ES2022 Def 6.1. [H2]
8. **Connectives** (`ointerp`), at an address `w`, with `L_A` the sites of `A` below `w`:
   - `Xᵢ ↦ Ωᵒ_i(w)` and `Xᵢ^⊥ ↦ ¬_w Ωᵒ_i(w)`;
   - `A ⊗ B ↦ (⟦A⟧ ⊙ ⟦B⟧)^⊥⊥`, both negations at `L_A ∪ L_B` (`oitensor`);
   - `A ⅋ B ↦ (¬_{L_A}⟦A⟧ ⊗ ¬_{L_B}⟦B⟧)^⊥` at `L_A ∪ L_B`: each operand negated at its own
     location (the local par).
9. **Sequents** (`osequent`): `⟦⊢ C₁, …, Cₙ⟧ᵒ = (T₁ ⊙ ⋯ ⊙ Tₙ)^⊥` at the sequent's sites, with
   `Tₖ = ¬⟦Cₖ⟧` at `Cₖ`'s root placement. This n-ary form is the definition. It equals the
   iterated ⅋ for two conclusions (by hand); for three or more that is open (associativity, below).
10. **Vehicles of proof nets.** The vehicle of a linking `L` of `Γ` is the polarised vehicle of
    its canonical orientation, `oneLinkingVehicle (orient Γ L)`, with the `Xᵢ` end of each pair
    first (library `orient`). The order of a pair's endpoints carries no meaning before
    orientation, but the polarised vehicle depends on it (library `oneLinkingVehicle_not_swap`).
    For pairs already in that order, `orient` is the identity (`orient_eq_self`). Without
    orientation a reversed axiom pair breaks cut (by hand, in `c3-v0-cut.md`).

## Relationship with ES2022

- **The wording.** (V0) is a localised, restricted reconstruction of ES2022's multiplicative
  connective formulas (Defs 5.15–5.18 and 6.2), using relative orthogonality and a modified basis
  and execution domain. It is not an equivalence with ES2022 as printed.
- **The hypotheses** (assessment from the review):

  | | Hypothesis | Status |
  | --- | --- | --- |
  | H1 | Relative orthogonality, per formula location | Well motivated ([98] Defs 20–26, which §6 cites) and essential: without it Def 5.14 fails at the axiom (Lean) |
  | H2 | Relocation basis | Supported by the locative tradition ([98] Def 52); replaces Def 6.1's printed adapter |
  | H3 | Linear base and one-class counting on ray-injective diagrams | New semantic restrictions, needing their own justification |
  | H4 | Site-ray representation | An encoding choice; its generalisation (address-disciplined colours) is open |

- **[98] is a precedent, not a correspondence.** Seiller's projects and conducts are not
  constellations with ES2022's execution and class counting.
- **In ES2022's own universe**, with this basis, the source's ⅋ is undefined already at the axiom
  sequent (Lean, `axiom_tests_not_disjoint`, `axiom_members_not_disjoint`). This is about this
  basis, not every basis.
- **Def 6.1** is met for disjointness at distinct sites (`basis_disjoint`), not for different atoms
  at one address, which Def 6.2's interpretation never uses.

## What is proved (Lean, research probes)

- **Cut-free soundness** for MIX-free derivations: `ProbeV0SequentSoundness.sequent_osequent`, for
  `osequent`. Corollary: proof nets (`correctMLL_osequent`).
- **Identity** for every formula, by three routes: wire fusion (`identity_osequent_fused`),
  partitions (`identity_osequent_all`), and as a corollary of soundness (`identity_osequent_seq`).
- **Atomic typing:** the typed axiom is realised and the mistyped one rejected
  (`ProbeV0Colour.typed_realisedAll`, `ProbeV0Obj.mistyped_rejectedO`).
- **The partition structure:** test–member unions are spanning trees (`tree_glue`), on the
  Danos–Regnier partition theorem extended to partial partitions (`partition_tree`, `links_tree`).
- **In the library:** wire fusion (`WireFusion`, #362) and oriented solving
  (`RawConstellation.exists_linksSolvedBySubstitutions_of_oriented`, #363).
- **Cut for derivation vehicles** (`ProbeV0Cut.cut_execution`, `cut_osequent`). Take MIX-free
  derivations of `⊢ A, Γ` and `⊢ A^⊥, Δ`, with vehicles `P` and `Q`. Then `Ex(P ⊎ K^pol_A ⊎ Q)`
  presents the vehicle of a MIX-free derivation of `⊢ Γ, Δ`, and lies in `osequent (Γ ++ Δ)`. The
  cut wiring `K^pol_A` is (V0)'s own identity vehicle of `A^⊥` (`oneCutWiring_osequent`).
- **Cut for proof nets** (`ProbeV0CutProofNets.cut_execution_nets`, `cut_osequent_nets`). Take
  typed (`JoinsDual`), MLL-correct linkings of `⊢ A, Γ` and `⊢ A^⊥, Δ`. Cut through `K^pol_A`, their
  canonically oriented vehicles (item 10) execute to the vehicle of a MIX-free derivation of
  `⊢ Γ, Δ`, which lies in `osequent (Γ ++ Δ)`. This completes proof-net cut soundness for the
  model. It is a corollary of the derivation case through MIX-free sequentialisation.
- **The axiom–cut step at the class level** (`ProbeV0Cut.axCut_singleClass_iff`): two wire
  fusions, assuming at most one partner and the payload identification `AxIdent`.

- **Typed proof-like completeness** (`ProbeV0Completeness.osequent_iff`, `completeness`). For a
  linking `L` of a nonempty `Γ` (`IsLinking Γ L`, `Γ ≠ []`) that is `Polarised` (each pair puts a
  positive leaf first and a negative leaf second):
  `oneLinkingVehicle L ∈ osequent Γ ↔ JoinsDual Γ L ∧ CorrectMLL (structureOf Γ L)`.
  Such a member presents the vehicle of a MIX-free derivation of `⊢ Γ` whose linking is `L` up to
  orientation and order.
  - Typing comes from typed-payload tests, with no correctness first (`joinsDual_of_osequent`).
  - Correctness comes from adapted switching tests, which are (V0) tests by construction
    (`wit_vtest`, `vtest_mem`): flipped at negative leaves, one variable per ray (the shared form
    is not a test, `shared_not_test`). It then goes through #356's
    `correctMLL_iff_strictOneP_of_linking`.
- **Balanced sequents** (`completeness_balanced`). Assume `Γ` has as many positive leaves as
  negative ones, `IsLinking Γ L`, and that `V` presents `oneLinkingVehicle L`. Then `V ∈ osequent Γ`
  forces `orient Γ L = L`, `JoinsDual`, `CorrectMLL`, and a MIX-free derivation whose vehicle `V`
  presents.
  - This removes the polarity assumption, but not the proof-like one: `IsLinking` and the
    presentation stay hypotheses.
  - Every sequent with a typed linking is balanced (`balanced_of_joinsDual`), so every provable
    sequent is.
- **Polarity, which `StrictOne` misses** (`Γp_rejected`): (V0) rejects every linking of `Γp` that
  pairs its two `X₀` leaves, including the crossed one that #337's `StrictOne` accepts.
- **The sequent par, as far as it goes.**
  - With two conclusions, `osequent` equals the local par (`ProbeV0Assoc.osequent_two`).
  - With three conclusions, both bracketings lie inside `osequent` (`right_subset_osequent`,
    `left_subset_osequent`).
  - So completeness for `osequent` carries over to both bracketings. Soundness for a bracketing
    needs the reverse inclusion, which is open.

## Established boundaries

These are results about the model, not unfinished work.

- **No unrestricted semantic cut** (`ProbeV0Cut.naive_cut_fails`).
  - `∅` is a member of `⟦⊢ Xᵢ^⊥⟧ᵒ`. Cut against the axiom's vehicle, it leaves a ray at the
    consumed interface site, outside the conclusion's universe.
  - So (V0) has sound proofs, and cuts of proof-derived vehicles that agree with execution. It does
    not have unrestricted cut closure of its semantic inhabitants: membership does not make an
    element a participant in arbitrary cut composition.
  - The stronger problem, cut for cut-compatible members, is stated precisely by K1–K5
    (`c3-v0-cut.md`). It is deferred, and not part of the model's claims.
- **The par must be local** (`ProbeV0Colour.wire_not_gpar`). With the operands' negations taken
  in the joint universe, the axiom is not sound.
- **Not ES2022's universe.** There, with this basis, the source's ⅋ is undefined already at the
  axiom sequent (see the relationship above).

- **No associativity on arbitrary behaviours** (`ProbeV0Assoc.tensor_not_assoc`,
  `par_not_assoc`).
  - With `⟦Xᵢ⟧`, `⟦Xⱼ^⊥⟧` and `{∅}^⊥⊥` at a third site, the two bracketings differ.
  - Closure at a formula's sites does not extend to a larger location
    (`tensor_closure_not_local`, `closure_extension_fails`). The cause is a black hole: a star
    with no correct diagram, invisible to one-class counting (`hole_noClass`).
  - The third operand is not shown to interpret any formula. So this does not show that three
    formulas' interpretations differ under bracketing; that question is open (below).
- **Polarity is needed off balanced sequents** (`ProbeV0Completeness.osequent_Cnn`,
  `Lnn_not_joinsDual`, `Lnn_not_correctMLL`). In `⊢ X₀^⊥ ⊗ X₀^⊥`, the vehicle linking its two
  negative leaves is a member, though neither typed nor correct. The balance hypothesis has
  content.
- **No completeness for arbitrary members.** `∅ ∈ ⟦Xᵢ ⊗ Xⱼ^⊥⟧`; the characterisation is about
  proof-like vehicles.

## Status, 2026-11-23

In the reconstructed (V0), not unrestricted ES2022:

| Result | Status |
| --- | --- |
| Cut-free soundness | proved |
| Identity for every formula | proved |
| Cut of derivation and proof-net vehicles | proved |
| Typed proof-like completeness, balanced sequents | proved |
| Unrestricted semantic cut | refuted |
| Associativity on arbitrary behaviours | refuted |
| Formula-level associative interpretation | open |
| Equivalence with unrestricted ES2022 | not claimed |

**The centre of the narrative.** (V0) characterises exactly the well-typed, MLL-correct
(polarised) linking vehicles: soundness and completeness together. Eng–Seiller's completeness
programme is the precedent, so novelty claims are source-qualified. What is distinctive is the
formal reconstruction, the discrimination of atomic typing, and the treatment of unification
within the one-class semantics.

## Next: promotion (approved)

Separate, reviewable PRs. Dependencies run from general mathematics, to the model, to its
metatheory, and nothing promoted depends on `Probe`.

1. **PR 1: general MLL partition mathematics.** `MLLPartitions` (partial partitions, orthogonality,
   `partition_tree`) and then `MLLSequentPartitions` (derivation-indexed partitions, `links_tree`),
   with source-qualified documentation.
2. **PR 2: the cut-linking bridges.** `moveLeft`, `moveRight` and the five lemmas of
   `V0CutProofNets`, beside derivation and linking theory.
3. **PR 3: the localised model** as its own module hierarchy, named by its assumptions (for
   example `MLL/LocalisedStellar`). H1–H4 and item 10 become a stable contract there.
4. **Then the metatheory and the counterexamples**, in their own modules: soundness, identity,
   proof-derived cut, completeness, and the cut and associativity counterexamples.

## Open

- **The principal open theorem.** Does `osequent` equal the formula-built iterated pars for three
  or more conclusions? That would make the interpretation compositional and associative, beyond
  its n-ary sequent form.
  - Investigate it after the promotion foundation is stable.
  - Start from the par-test decomposition (A5 of `c3-v0-associativity.md`), not from repairing
    closure extension.
- **Deferred:**
  - Def 6.9's duplicate-pair reading, and placements other than the root, unless a theorem needs
    them;
  - cut for arbitrary members under K1–K5, and a class-level cut simulation against tests;
  - address-disciplined extensions (H4), and Def 6.1's same-address clause.
