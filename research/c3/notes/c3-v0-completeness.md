# C3 study: typed proof-like completeness for (V0)

*2026-11-23. Branch `research/c3-v0-completeness` (never merged), from `400da66`, the head of
`research/c3-v0-cut`. A scoping study of open gate 4 of `v0-specification.md`, with Lean for the
decisive parts and the assemblies: `Probe/V0Completeness.lean`, first committed at `b4cae7c`, with
the balanced-sequent extension (section H) at `56362a7`. It answers P1–P3 of the brief. Posted
on #58 as issuecomment-7100072727.*

**Evidence labels.**
- *Lean (name)*: a declaration of `Probe/V0Completeness.lean`, namespace `ProbeV0Completeness`.
  - `Probe/V0CompletenessAxioms.lean` prints the axioms of its 31 headline facts. Each depends on
    `propext`, `Classical.choice` and `Quot.sound` at most.
  - No `sorry`, no `native_decide`, no new axiom. `bash research/c3/check.sh` passes at this
    branch's head.
- *Probe-prev (name)*: a declaration of an earlier probe on this branch (`V0Objective`,
  `V0Generic`, `V0Transport`, `V0Ident`, `V0Contraction`, `V0Partitions`, `V0SequentSoundness`,
  `V0Associativity`, …).
- *Library (name)*: a declaration on `main`, in `TranscendentalSyntax`.
- *Source (page)*: ES2022 (arXiv 2207.08465), as `c3-proof-like-completeness-study.md` quotes the
  rendered PDF, with its page numbers.
- *By hand*: argued here only. *Open*: not settled here.

**Scope.**
- **The universe:** the reconstructed `OU` (`𝒰ᵒ`), each formula's orthogonal at its own sites, the
  linear base, and one class (`OOneAt`).
- **Counting classes**, on the library's ray-injective execution, at stable sites.
- **The sequent interpretation** is `osequent`, the n-ary `(T₁ ⊙ ⋯ ⊙ Tₙ ⊙ {∅})^⊥` at the root
  placement.
- **Not ES2022 as printed:** not Def 6.9's proof-likeness, not Thms 6.11 or 6.14, not Lemma 6.8.
- **Equality** of vehicles is presentation equivalence (`RawConstellation.PresentationEquivalent`);
  linkings are equal up to orientation and order (`LinkEquiv`).
- **Status:** (V0) is experimental. (c), syntactic typing under `JoinsDual`, stays the established
  reconstruction.

**Labels.** P-A1–P-A6 are this study's statements (below), apart from the model's H1–H4, the cut
rule's K1–K5 and associativity's A1–A5.

## Verdicts

| | Question | Verdict | Evidence |
| --- | --- | --- | --- |
| P1 | Membership gives `CorrectMLL` for proof-like vehicles | **Holds under polarity, fails without it.** Under P-A2 (each pair joins a positive leaf, first, to a negative one), via the brief's route. Without it, `⊢ X₀^⊥ ⊗ X₀^⊥` is a counterexample. On a balanced sequent (as many positive as negative leaves; every provable sequent is one) polarity is recovered, so P1 holds there for every linking. The counterexample is unbalanced. | Lean |
| P2 | Membership gives `JoinsDual`, up to orientation, polarity included | **Same shape.** Typing holds under P-A2, with no correctness needed first. The same counterexample refutes it without polarity. On a balanced sequent it holds for every linking, and the orientation is recovered. On an unbalanced sequent no linking joins dual atoms, so P2 can hold there only vacuously. | Lean |
| P3 | The combined theorem | **Holds**, in the form P-A6: a member presenting a linking vehicle of a balanced `⊢ Γ` presents the polarised vehicle of a MIX-free derivation of `⊢ Γ` with that linking, positive leaf first in each pair. | Lean |

Nothing is left to formalise for P1–P3 in these forms. What remains is listed in the last section.

## Proof-like, made precise

**The natural reading is too weak.** "`V` presents `oneLinkingVehicle L` for some `IsLinking Γ L`,
in some orientation" admits a member with no proof (Lean `osequent_Cnn`, below).

**The hypotheses** (Lean definitions):
- **P-A1 (`IsLinking`):** the ends of `L` are the leaves of `⊢ Γ`, each once (Library `IsLinking`).
- **P-A2 (`Polarised Γ L`):** each pair `(u, v)` has `u` a leaf of some `Xᵢ` and `v` a leaf of some
  `Xⱼ^⊥`. Indices are not compared. This fixes the orientation of `oneLinkingVehicle`: `+` at the
  positive leaf.
- **P-A3 (`Mixed Γ L`):** each pair joins a positive and a negative leaf, in either order.
- **P-A4 (`Balanced Γ`):** `⊢ Γ` has as many leaves of positive literals as of negative ones. A
  condition on the sequent, not on the linking.
- Given P-A1, P-A2 implies P-A3, and P-A3 implies P-A4: a mixed pair spends one leaf of each
  polarity (by hand).

**Proof-like, as decided here:** `V` presents `oneLinkingVehicle L` with P-A1, on a sequent with
P-A4. P-A2 and P-A3 are then conclusions, not hypotheses (Lean `polarised_of_balanced`; for mixed
pairs directly, Lean `polarised_of_mixed`).

**Orientation: recovered on balanced sequents, not in general.**
- **Mixed pairs** (Lean `polarised_of_mixed`). A pair with its negative leaf first gives the star
  `[+v(X), −u(X)]`: `+` at a negative leaf and `−` at a positive one. Against the adapted switching
  test neither ray has a partner, since the test's ray at a leaf has the same sign as such a ray.
  The star is isolated. Against the generic test the union is a spanning tree (Probe-prev
  `gen_tree`), so this cannot happen.
- **Pairs of two positive leaves** are rejected whatever the orientation (Lean `no_neg_at_pos`): a
  member carries no negative ray at a positive leaf.
- **Pairs of two negative leaves** can be accepted. In the counterexample one orientation is a
  member (Lean `osequent_Cnn`), and the other is by the symmetry of `X₀^⊥ ⊗ X₀^⊥` (by hand).
- **On a balanced sequent** such pairs are excluded by a count (Lean `polarised_of_balanced`), so the
  orientation is recovered there too.
- So orientation need not be a hypothesis. Polarity is the hypothesis that matters, and balance
  supplies it.

**Why polarity is asymmetric** (Probe-prev `nf_all`, and its sequent form Lean `no_neg_at_pos`):
- At a **positive leaf**, members carry no negative ray. A test may carry ground positive junk
  there, and it would close a consistent cycle with such a ray (Probe-prev `no_wrong_ray`).
- At a **negative leaf**, tests carry no negative ray, so a member's positive junk there links
  nothing. It is invisible to every test. This invisible junk is what the counterexample exploits.

## The route and the brief's four checks

**The route works.**
- The adapted switching tests are admissible (V0) tests (Lean `vtest_mem`, `vseq_mem`).
- So membership gives one class against each of them.
- That class count transfers to #356's polarised switching tests (Lean `strictOneP_of_osequent`).
- #356's `correctMLL_iff_strictOneP_of_linking` gives `CorrectMLL` (Library).

**The adapted test** (Lean `vtestP`, `vtest`, `vtestT`, `vseqP`).
- It is built from one-ray stars:
  - at a leaf `w` of `Xᵢ`, `[−w(pay i)]`; at a leaf of `Xᵢ^⊥`, `[+w(pay i)]`;
  - at a `⊗`, the two premises' root stars fused (Probe-prev `fuse`, variables renamed apart);
  - at a `⅋`, the union, its root the premise the switching keeps.
- `vtest` has `pay i = X`; `vtestT` has `pay i = i·Y`.
- Its star partition is that of #307's `locatedTest` (Lean `blocks_tests`, below).

**Check 1, the flip: needed** (by hand, from Probe-prev `member_side`).
- The tests of `Xᵢ^⊥` are the members of `¬¬Ωᵒ_i`, each of which holds a positive ray.
- So (c)'s unflipped `[−v(X)]` at a negative leaf is not a test.
- The flip is the one `ProbeV0Cut.oneCutWiring` makes (Probe-prev `oneCutWiring_eq_flipAt`).

**Check 2, one variable per ray: needed, and harmless for linking vehicles.**
- **Needed** (Lean `shared_not_test`). `[−u₀(X), −u₁(X)]` is not a test of `X₀ ⊗ X₁`.
  - Against the member `[+u₀(0·Y)] ⊎ [+u₁(1·Y)]`, it forces `0·Y₁ = X = 1·Y₂`.
  - Flipped at `u₀`, the union is the mistyped axiom's, which has no class (Probe-prev
    `mistyped_no_class`).
- **Harmless for linking vehicles** (Lean, inside `strictOneP_of_osequent`).
  - Against the vehicle, both tests have only variable payloads, so every diagram is correct.
  - So one class means a spanning tree in both cases. The two link graphs are the bipartite graph
    of one pair of partitions (Probe-prev `TwoSided`).
  - Lean proves the direction completeness uses: one class against the adapted test gives one
    class against the library's. The converse is the same argument (by hand).

**Check 3, the reduction to single formulas: holds, by another route than the brief's.**
- **The brief's induction** (`⊗` joins two trees, `⅋` is a pretensor) is not run here.
- **The adapted test of `C` is a generic witness of `C^⊥`'s interaction interface** (Lean
  `wit_vtest`, for Probe-prev `WitF`):
  - a `⊗` of `C` is a `⅋` of `C^⊥`, whose witnesses fuse one star of each side;
  - a `⅋` of `C` is a `⊗` of `C^⊥`, whose witnesses are unions.
- So it is a member of `⟦C^⊥⟧` (Probe-prev `iface_allF`), and `⟦C^⊥⟧ = oitests C` (Probe-prev
  `ointerp_dual`).
- The brief's star fusion is Probe-prev `par_mem` and `fuse_glue`, already proved there for typed
  twins of generic members.
- **The typed test** `vtestT` is a typed witness over the same twin, so it is a test too (Lean
  `vtestT_mem`).
- **The sequent level** is the pretensor, by definition of `osequent` (Lean `vseq_mem`,
  `vseqT_mem`).
- **ES2022's obstacle does not arise.** The source says Lemma 6.8's proof fails for MLL at its
  base case: "a general sequent `⊢ A₁, …, Aₙ` for `Aᵢ` being atomic formulas is used for the base
  case" (source, §6.2, pp. 56–57). Here the base case is one atom at a time (Probe-prev
  `negS_testO`, `gens_memO`), and the sequent is a pretensor of formula tests.
- **Junk members: they exist, and they do not matter here.**
  - Members of `⟦Xᵢ^⊥⟧` may carry positive junk (by hand, from Probe-prev `test_side`).
  - In the counterexample the vehicle itself carries junk.
  - But no member of a formula has a classless part against a test: every test–member union is a
    spanning tree (Probe-prev `tree_glue`).
  - And the adapted test is a test by construction, so no restriction is needed.
  - What does matter is a different kind of junk: rays a member may carry that no test can see
    (above).

**Check 4, typing: holds, and needs no correctness first** (Lean `joinsDual_of_osequent`).
- **The argument.**
  - Probe-prev `bridge`, over the generic test, turns one class against the typed test into one
    substitution per star (`Cons`).
  - At the vehicle's star `[+u(X), −v(X)]` it equates `i·_` with `j·_`, the typed payloads at `u`
    and `v` (Lean `vtestT_ray`).
  - So `i = j`. This is the compound `mistyped_no_class`, at every pair at once.
- **Polarity and the earlier study's `Γp`.**
  - The earlier study's `Γp = ⊢ X₀ ⊗ X₀^⊥, X₀^⊥ ⅋ X₀` with its crossed linking is in #337's
    `StrictOne`.
  - (V0) rejects every linking of `Γp` that pairs its two `X₀` leaves, in either orientation (Lean
    `Γp_rejected`, from P-A6).
  - So (V0)'s orientation and polarity exclude it: such a pair puts `−` at a positive leaf (Lean
    `no_neg_at_pos`).
  - In general they exclude pairs of two positive leaves, but not pairs of two negative ones.

## P1. Switching correctness (Lean)

```lean
theorem strictOneP_of_osequent {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (hp : Polarised Γ L) (h : osequent Γ (oneLinkingVehicle L)) :
    StrictOneP Γ (oneLinkingVehicle L)
theorem correctMLL_of_osequent {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (hp : Polarised Γ L) (h : osequent Γ (oneLinkingVehicle L)) :
    (structureOf Γ L).CorrectMLL = true
```

**The proof.**
1. **The (V0) side.**
   - The generic adapted test is a test (Lean `vseq_mem`).
   - Against it the union with the vehicle is a spanning tree (Probe-prev `gen_tree`; the vehicle
     is a test side, Lean `vehicle_preTest`).
   - So at the partition level the forest and connectivity hold (Probe-prev `TwoSided.forest`,
     `TwoSided.conn`).
2. **One partition** (Lean `blocks_tests`).
   - The adapted test and #356's `polarisedTest Γ ϕ` have the same star partition, with the test
     signs.
   - Both are the switching partition `swP` (Lean `blocks_vtest`, `blocks_locatedTest`): one block
     per component of the switched syntax forest.
   - The flip moves signs only (Lean `blocks_flipAt`).
   - Every ray of the library's test is a leaf ray at its `seqStar`/`seqPos` place (Library
     `switchingTest_ref`, Lean `polarisedTest_ray`).
3. **The library side.**
   - The tree comes down to `V ⊎ polarisedTest Γ ϕ` (Probe-prev `TwoSided.acyclic`,
     `TwoSided.reach`; Lean `polarisedTest_preTest`).
   - All its payloads are `X`, so one substitution solves it, and acyclic and connected is one
     class (Probe-prev `singleClass_iffS`).
   - That is `StrictOneP`. #356's `correctMLL_iff_strictOneP_of_linking` gives `CorrectMLL`, with
     `JoinsDual` from P2 and `orient Γ L = L` from P-A2 (Library `orient_eq_self`).

**The counterexample without polarity** (Lean).

```lean
abbrev Cnn : Formula := .tensor (.negAtom 0) (.negAtom 0)
abbrev Lnn : Links := [((0, [.left]), (0, [.right]))]
theorem osequent_Cnn : osequent [Cnn] (oneLinkingVehicle Lnn)
theorem Lnn_linking : IsLinking [Cnn] Lnn
theorem Lnn_not_joinsDual : ¬ JoinsDual [Cnn] Lnn
theorem Lnn_not_correctMLL : (structureOf [Cnn] Lnn).CorrectMLL = false
```

- **The vehicle** is `[+u(X), −v(X)]` for the two leaves `u`, `v` of `X₀^⊥ ⊗ X₀^⊥`.
- **Why it is a member.**
  - No test of the tensor carries a negative ray at the negative leaf `u` (Probe-prev `nf_all`), so
    `+u(X)` is free.
  - The rest is `[−v(X)]`, a member: `∅ ⊎ [−v(X)]` lies in the pretensor (Lean `base_mem`).
  - Appending a free ray to a member of a spanning tree keeps one class (Lean `oneClass_addFree`,
    with Probe-prev `tree_glue`, `FreeNew`).
- **What it is not.** The linking joins two negative leaves, so it is not typed. Its structure is
  not `CorrectMLL` (Lean `Lnn_not_correctMLL`, by `decide`; by hand, the axiom and the tensor close
  a cycle). And `⊢ X₀^⊥ ⊗ X₀^⊥` is not provable (by hand: it is unbalanced, Lean
  `balanced_of_joinsDual`).
- **Against the adapted test** the union is a tree, `+u(X)` and the test's `+u(Y)` being both dead
  (by hand). So the switching tests do not see the error, and no test can.

## P2. Typing (Lean)

```lean
def Polarised (Γ : List Formula) (L : Links) : Prop :=
  ∀ e ∈ L, (∃ i, IsVertex Γ e.1 (.atom i)) ∧ ∃ j, IsVertex Γ e.2 (.negAtom j)
theorem joinsDual_of_osequent {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (hp : Polarised Γ L) (h : osequent Γ (oneLinkingVehicle L)) : JoinsDual Γ L
```

- Any one switching suffices; the proof uses the switching `fun _ => false`.
- **Up to orientation:** under P-A2 the orientation is fixed, and `JoinsDual` holds of `L` itself.
  Under P-A3 or P-A4 the orientation is a conclusion (P-A6).
- **The (c) comparison.**
  - In (c) typing is a hypothesis: Library `OneClassBasis.mem_iff_correctMLL`
    (`LocatedOneClassCompleteness`) assumes `JoinsDual`, and #337's `StrictOne` is skeleton-only.
  - In (V0) membership supplies it. This is the step (c) cannot take: by the one-class study's §5,
    no nondegenerate basis of (c) discriminates atoms (by hand, `c3-one-class-completeness-study.md`).

## P3. The combined theorem (Lean)

```lean
theorem completeness {Γ : List Formula} {L : Links} {V : RawConstellation signature}
    (hL : IsLinking Γ L) (hp : Polarised Γ L) (hV : V.PresentationEquivalent (oneLinkingVehicle L))
    (h : osequent Γ V) :
    JoinsDual Γ L ∧ (structureOf Γ L).CorrectMLL = true ∧
      ∃ d : Derivation Γ, d.MixFree ∧ LinkEquiv d.linking L ∧ V.PresentationEquivalent d.oneVehicle
theorem completeness_mixed {Γ : List Formula} {L : Links} {V : RawConstellation signature}
    (hL : IsLinking Γ L) (hm : Mixed Γ L) (hV : V.PresentationEquivalent (oneLinkingVehicle L))
    (h : osequent Γ V) :
    orient Γ L = L ∧ JoinsDual Γ L ∧ (structureOf Γ L).CorrectMLL = true ∧
      ∃ d : Derivation Γ, d.MixFree ∧ LinkEquiv d.linking L ∧ V.PresentationEquivalent d.oneVehicle
theorem completeness_balanced {Γ : List Formula} {L : Links} {V : RawConstellation signature}
    (hL : IsLinking Γ L) (hb : Balanced Γ) (hV : V.PresentationEquivalent (oneLinkingVehicle L))
    (h : osequent Γ V) :
    orient Γ L = L ∧ JoinsDual Γ L ∧ (structureOf Γ L).CorrectMLL = true ∧
      ∃ d : Derivation Γ, d.MixFree ∧ LinkEquiv d.linking L ∧ V.PresentationEquivalent d.oneVehicle
theorem osequent_iff {Γ : List Formula} {L : Links} (hne : Γ ≠ []) (hL : IsLinking Γ L)
    (hp : Polarised Γ L) :
    osequent Γ (oneLinkingVehicle L) ↔ JoinsDual Γ L ∧ (structureOf Γ L).CorrectMLL = true
```

**P-A6, the exact form** (`completeness_balanced`).
- **Hypotheses:**
  - `⊢ Γ` is balanced;
  - `L` is a linking of its leaves;
  - `V` presents `oneLinkingVehicle L`;
  - `V ∈ ⟦⊢ Γ⟧ᵒ`.
- **Conclusions:**
  - `L` has its positive leaf first in each pair;
  - it joins dual atoms;
  - its structure is `CorrectMLL`;
  - some MIX-free derivation `d` of `⊢ Γ` has `LinkEquiv d.linking L`, and `V` presents
    `d.oneVehicle`.
- **The proof.**
  - Polarity: Lean `polarised_of_balanced`, then P1 and P2.
  - Sequentialisation: Library `exists_mixFree_derivation_of_correctMLL`.
  - The vehicle: Library `Derivation.oneVehicle_orient`.
- **Where balance comes from.** Every sequent with a typed linking is balanced (Lean
  `balanced_of_joinsDual`), in particular every provable sequent.

**With soundness, an equivalence.**
- For a polarised linking of a nonempty sequent: member iff typed and `CorrectMLL` (Lean
  `osequent_iff`, through Probe-prev `correctMLL_osequent`).
- On a balanced sequent: member iff positive-first, typed and `CorrectMLL` (by hand, from
  `completeness_balanced` and `osequent_iff`).

**P-A5, how balance gives polarity** (Lean `no_neg_at_pos`, `polarised_of_balanced`).
1. **No negative ray at a positive leaf.**
   - The sequent form of Probe-prev `nf_all`, by Probe-prev `no_wrong_ray`.
   - Its family: the generic sequent test, its one-off with a ground payload `i·c` at the leaf, and
     that one-off with a ground ray `+v(q′)` appended (Lean `seq_oneoff`).
   - The one-off and its extensions are formula tests by Probe-prev `oneoff_ground` and
     `closure_mem`, as in Probe-prev `nf_force` (Lean `formula_oneoff`).
2. **So every pair's negative end is at a negative leaf.**
3. **The count.**
   - The positive leaves are then all first ends.
   - Balance gives as many positive leaves as pairs (counted on the linking's ends, which are a
     permutation of the leaves; `List.Perm.countP_eq`, Lean core).
   - So every first end is positive.

**ES2022 Thm 6.14, for comparison** (source, p. 57, as quoted in
`c3-proof-like-completeness-study.md`).
- The source: "If a constellation `Φ ∈ ⟪⊢ Γ⟫^R_Ω` (respectively `Φ ∈ ⟪⊢ Γ⟫¹_Ω`) is proof-like
  w.r.t. a provable sequent `⊢ Γ` of MLL, then there exists an MLL proof-net `⊢ S : Γ` such that
  `Φ = Φ^ax_S`."
- **The analogy.** P-A6's balance is implied by the source's provability. In (V0) that hypothesis
  does real work: it supplies polarity, and the counterexample is unprovable.
- **The contrast with (c).** In (c) provability gives no typing (Probe-prev
  `ProofLikeCompletenessProbe.typed_candidate_false`). In (V0) the typed conclusion follows.
- **Not a correspondence.** (V0)'s `osequent` is not `⟪⊢ Γ⟫¹_Ω`: no `⊥¹` among all constellations,
  no basis of Def 6.1, located sites. P-A6 is not Thm 6.14 as printed.

## What is left, with sizes

| Item | Status | Size |
| --- | --- | --- |
| P1–P3 in the forms above | done | — |
| Def 6.9's set reading: binary stars whose rays are the leaves, duplicates allowed | open, cheap; a duplicate puts two rays at one site, and the adapted test's variable ray there gets two partners (by hand) | 100–150 lines |
| Three or more conclusions under an iterated par | carries over: each bracketing lies in `osequent` (Probe-prev `right_subset_osequent`, `left_subset_osequent` for three; by hand for more), so a member of a bracketing satisfies P-A6 (by hand) | 30 lines for three |
| Other placements (`oplaced Θ`, the cut note's R3) | open; by hand, every step here is placement-generic except `rootPlacement`'s leaf bookkeeping | 200–400 lines |
| Full completeness (every member is a proof) | fails: `∅ ∈ ⟦Xᵢ ⊗ Xⱼ^⊥⟧` (Probe-prev `tensor_closure_not_local`), and `∅ ∈ ⟦Xₐ ⊗ X_b⟧` (by hand, associativity note) | — |
| A library home | not proposed: the witness route needs `V0Generic`'s interface, which is a probe | — |

## Deviations from the brief

- **Lean size.** The probe has 1640 lines, more than "decisive parts and reasonable assemblies".
  By section:
  - the header 65, the adapted tests 65;
  - the free-ray lemma and the one-variable check 95;
  - the counterexample 120;
  - the sequent tests and the vehicle as a test side 125;
  - typing 175;
  - the two partitions and their comparison 445;
  - P1, P3 and the orientation 250;
  - balance 285.

  The bridge to #356's tests needed both tests' partitions. The balanced extension answers the
  brief's question of whether orientation can be recovered, and gives P3 with no hypothesis on the
  linking.
- **The route, check 3.** The single-formula reduction is not proved by the brief's induction.
  The adapted test is shown to be a witness of the dual's interface, whose steps already contain
  that induction.
- **Typing before correctness.** Check 4 proposed testing indices once a switching gives a tree.
  The bridge makes the tree unnecessary: one switching and the generic test suffice.
- **Additions:**
  - the mixed and balanced forms of P3, and the orientation question;
  - the calibration `Γp_rejected`;
  - the one-variable check `shared_not_test`.
- **A naming slip.** The second commit's message calls the calibration `Gamma_p_rejected`; its name
  is `Γp_rejected`.
- **Not posted;** no earlier probe or note changed. The README gets a row, marked "not posted".
