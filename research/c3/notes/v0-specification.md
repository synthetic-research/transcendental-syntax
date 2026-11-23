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
(issuecomment-7097457627): that result, and the canonical-orientation convention (item 10). Now
carried on `research/c3-v0-associativity`.*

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

## Open gates, in order

1. **Associativity: studied** (`c3-v0-associativity.md`, issuecomment-7098578076), and under
   review. Closure at a formula's sites does not extend to a larger location, and the
   connectives are not associative on behaviours (both Lean). At the sequent level, both
   bracketings of three conclusions lie inside `osequent` (Lean), and equality is open.
   Until it is settled, soundness is soundness for `osequent`.
2. **Soundness at arbitrary placements**, when associativity or completeness needs it.
3. **Typed proof-like completeness** (running, `research/c3-v0-completeness`), the next major
   milestone. Completeness for `osequent` carries over to every bracketing. Two targets:
   - **Membership implies switching correctness.** The proposed route (unproved) is to show that
     the switching tests are admissible (V0) tests. Then `osequent Γ ⊆ StrictOne Γ` on linking
     vehicles, and #337's `correctMLL_iff_strictOne_of_linking` gives `CorrectMLL`.
     - By hand, (c)'s located switching tests (`LocatedSwitchingTests.locatedTest`) need two
       adaptations. They must be flipped at negative leaves, as the cut wiring is. And they need
       one variable per ray rather than one per star, since a shared variable forces payload
       equalities that (V0)'s typed atoms break.
     - For linking vehicles, neither adaptation changes the class count.
   - **Membership implies atomic typing** (`JoinsDual`). `StrictOne` sees only the skeleton.
4. **A class-level cut simulation against tests**, only with an explicit, useful statement.
5. **Deferred:**
   - cut for arbitrary members under K1–K5;
   - address-disciplined extensions (H4);
   - Def 6.1's same-address clause.

## Eventual hierarchy (no promotion yet)

1. General execution and MLL partition mathematics, independent of (V0) (for example
   `MLLPartitions`, `MLLSequentPartitions`).
2. The (V0) model: universe, atomic basis, relative orthogonality, connectives, sequents, proof-net vehicles (this
   note's ten items).
3. Its metatheory: identity, soundness, cut, associativity, completeness, source correspondence.
