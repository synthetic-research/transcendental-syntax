# C3 experiment: no new links and wire contraction for identity vehicles in `𝒰ᵒ`

*2026-11-22. Branch `research/c3-v0-contraction` (never merged), based on the archive `cd719d8`, with
`research/c3-v0-coverage` merged for coverage. Follows `c3-v0-identity.md` and `c3-v0-coverage.md`.
Not posted.*

**Evidence labels.** *Lean (name)*: a declaration of `Probe/V0Contraction.lean` (namespace
`ProbeV0Contraction`), or of an earlier probe where named. `Probe/V0ContractionAxioms.lean`
prints the axioms: every headline fact depends on `propext`, `Classical.choice`, `Quot.sound`
only; no `sorry`, no `native_decide`. *By hand*: argued here only. *Open*: neither.

## Scope

- **The universe.** `OU`, the reconstructed objective-instance universe with a site-only
  selection, narrower than ES2022's objective fragment after Def 2.2. Counting classes, the
  library's ray-injective execution, #292's linear base, stable sites. Not ES2022 Def 6.1,
  Def 6.13 or Thm 6.14 as printed. (V0) stays a research track; (c) the established reconstruction.
- **The setting.** `T` is a test of `C` at `w`. `M` is a member, and `B = ρ(M)` is the
  corresponding test of `C^⊥` at `w'` (`oitests_dual_reloc`). `V_C` has one wire
  `[σℓ ℓ(X), !σℓ ρℓ(X)]` per leaf `ℓ`, with `σ` the member signs of `C` (Lean: `idVehicle`).

## Part A, no new links. Verdict: holds, for every `C`, `w` and leaf

- **The one-sided invariant** (Lean: `nf_all`).
  - At a leaf with a positive literal, no member of `⟦C⟧_w` carries a ray `−ℓ(·)`.
  - At a leaf with a negative literal, no test of `C` at `w` carries one.
- **The consequence** (Lean: `no_new_links`). For every test `T` and member `M`, a ray of `T` of
  the member sign at `ℓ` and a ray of `M` of the test sign at `ℓ` never coexist. Tests of `Xᵢ` do
  carry `+ℓ(·)` rays (`twoTest_mem`), but no member carries a matching one: `M ⊎ T` has no link
  that the wires lose.
- **The proof.** Induction on `C`; the `⅋` step is the `⊗` step of the dual (Lean: `nf_dual`,
  `nf_tensor`, `nf_atom`). The atoms and the `⊗` step use one forcing lemma (Lean: `no_wrong_ray`,
  `fl_core`).
  - Take a one-off generic member `W` whose ray at `ℓ` has a ground payload `m`, from `i·r` or
    `i·(l·r)` (Lean: `oneoff_ground`, `rich`).
  - Append the wrong-sign ray `+ℓ(q')`, with `q'` a ground instance of the offending payload. The
    result stays in the orthogonal by the induction hypothesis (Lean: `closure_add`, `closure_mem`).
  - Solving `W ⊎ Φ` by one substitution per star (Lean: `gen_solve`), the new link closes a cycle
    (`cut_edge`). `q' ≠ m` by `PreTest.free` when the test side's own ray shares the star, else by
    the choice of `m`.

## Right-sign pairs unify. Verdict: holds (Lean: `right_links`)

- **The statement.** `T`'s ray of the test sign at `ℓ` and `M`'s ray of the member sign at `ℓ`
  always unify.
- **The proof.** `forcing` twice (Lean: `force_leaf`, `rich_lit`): at a positive leaf the test's
  payload unifies with `i·Y`, so the one-off test carrying it forces the member's payload; negative
  leaves by duality. This is the identification that Part B needs.

## Part B, wire contraction

- **Without the identification, it fails** (Lean: `contraction_needs_identification`).
  - The constellation: a wire `[+a(X), −b(X)]` whose two rays each have exactly one partner,
    between `[−a(0·X)]` and `[+b(1·X)]`, beside a padding star.
  - With the wire it has exactly one class, the path through the wire being jointly inconsistent
    (`LinkPath.no_class`). Contracted (the `a`-partner moved to `b`) it has not one class: the
    partners do not unify (three classes, by hand).
  - So the classes correspond only if the two partners, identified by relocation, are dual.
- **With the identification, per-star level.** Verdict: holds in Lean, one direction (Lean:
  `wire_glue`).
  - All the wires at once: `V ⊎ (T ⊎ B)` is in `𝒰ᵒ` with one class whenever `M ⊎ T` is, with a
    family solving its links.
  - Further hypotheses: no wrong-sign coexistence, unifying right-sign pairs, and a partner for
    every wire.
  - The family extends through the wires (Lean: `wire_solved`); links lift to paths
    (`lift_reach`); closed walks project back (`wire_pair`, `wire_walk`, `wire_acyclic`).
  - Classes are components on both sides (`singleClass_iffS`).
- **With the identification, diagram level.** Verdict: by hand; not formalised.
  - **The matching.** In a saturated ray-injective diagram, every copy of the partner `z`'s star is
    linked at `z` to exactly one copy of the wire, and every wire copy to one `z`-copy. The two
    rays are each other's only partners, and a port is in at most one edge.
  - **The contraction.** Contract those matched edges. The merged vertex carries `z` moved to the
    far site, and the wire's other edge.
  - **Correctness.** The wire's equation `X = t` eliminates `X`; joint solvability is equivalent.
    **Saturation.** A free port is linkable on one side exactly when it is on the other, by the
    identification. Splitting is the inverse; repeated copies of stars are matched pair by pair.
  - **Hypotheses.** The identification, the two partners in different stars, and `X` private to
    the wire.
  - **Not formalised.** The library contracts one diagram edge (`ContractionGraph`), not a
    matching with its reindexing, nor transports equations and saturation across one.
- **No general merge lemma for unifying links.** By hand: #301's erasing merge drops the link's
  equation and puts both stars' variables in one scope, harmless only when every diagram is
  correct. A general merge needs the link's unifier, so MGUs (`hMGU`); a wire's is `X ↦ t`.

## Part C, identity soundness

- **For every `C`, given joint solvability** (Lean: `identity_osequent`). `V_C ∈ ⟦⊢ C, C^⊥⟧ᵒ`
  if `JointlySolved C r₀`: every test/member pair of `C` at the root has one substitution per star
  solving the links of `M ⊎ T`.
  - Part A, `right_links` and coverage discharge the other hypotheses of `wire_glue` (Lean:
    `identity_glue`).
  - Coverage is the merged `ProbeV0Coverage.identity_coverage`.
- **The `Γn` check.** `idVehicle FL r₀ (swapRel 0 1) = typedN`, by `rfl` (Lean: `idVehicle_FL`). So
  `nested_osequent` would follow from `JointlySolved FL r₀` (Lean: `nested_of_jointlySolved`).
  `nested_osequent` is not re-derived: that hypothesis is not proved.
- **What `JointlySolved` is.** By hand, given Part A and `right_links`: for an orthogonal pair it
  says that the graph of right-sign pairs is a tree reaching every star, a partition-level
  orthogonality of test and member skeletons, of Danos–Regnier type. Open in general. For `Γn` it
  holds by hand, from `left_shape` and the member shapes forced by `FR`'s generic member.
- **Without `JointlySolved`.** By hand, the diagram-level contraction removes the hypothesis (a
  component without a class corresponds to one without a class): identity soundness would hold
  given coverage, Part A and `right_links`, all three proved.

## Open

- `JointlySolved` (skeleton orthogonality); the diagram-level contraction in Lean; the converse of
  `wire_glue`. Whether `M ⊎ T` can have a cycle in a component without a class is unknown; if not,
  a census of acyclic constellations by live components would replace the diagram-level bijection.

## Recommendation

- **Record on #58.** In the reconstructed `𝒰ᵒ`, identity wires meet no new links
  (`no_new_links`) and their two partners always unify (`right_links`); wire contraction keeps
  one class given per-star solutions (`wire_glue`), and without the identification it does not
  (`contraction_needs_identification`); identity soundness holds for every `C` given
  `JointlySolved` (`identity_osequent`).
- **Next bounded step.** Prove `JointlySolved` for `Γn` in Lean, which re-derives
  `nested_osequent` through `nested_of_jointlySolved`. Then attempt the general skeleton
  orthogonality, or else the diagram-level contraction.
- **Promote later, after review.** Nothing yet: `nf_all`, `right_links`, `wire_glue` and
  `gen_solve` use `𝒰ᵒ`'s notions (`OU`, `PreTest`, `VSide`, `GenSide`), which are not in the
  library. Only `cut_edge` (`V0Generic`: a link of an acyclic constellation is a bridge) is stated
  for any constellation.
