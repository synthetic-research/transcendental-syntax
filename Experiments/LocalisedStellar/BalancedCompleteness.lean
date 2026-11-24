import Experiments.LocalisedStellar.Completeness
import Experiments.LocalisedStellar.TestNormalForms

/-!
# The localised stellar model: completeness on balanced sequents

Completeness of the localised stellar model ((V0) in #58, C3) on balanced sequents, where the tests
themselves recover the polarity of a linking, and its failure on an unbalanced sequent. Like the
rest of the model, this is an experimental alternative in the blueprint's sense (role X); (c) stays
the established reconstruction in the main library.

**What it proves.**
- *Balanced completeness* (`completeness_balanced`), arguably the most important result of the
  model's metatheory. A sequent `⊢ Γ` is balanced (`Balanced Γ`) when it has as many leaves of
  positive literals as of negative ones. Let `L` be a linking of its leaves (`IsLinking Γ L`), and
  let `V` present the polarised vehicle of `L` (`V.PresentationEquivalent (oneLinkingVehicle L)`).
  If `V` is a member of `⟦⊢ Γ⟧ᵒ` (`sequent Γ V`), then
  `orient Γ L = L ∧ JoinsDual Γ L ∧ (structureOf Γ L).CorrectMLL = true ∧`
  `∃ d : Derivation Γ, d.MixFree ∧ LinkEquiv d.linking L ∧ V.PresentationEquivalent d.oneVehicle`:
  each pair of `L` has its leaf of a positive literal first, `L` joins dual atoms, its structure is
  `CorrectMLL`, and `V` presents the polarised vehicle of a MIX-free derivation of `⊢ Γ` whose
  linking is `L` up to orientation and order.
- *What it adds.* Polarised completeness (`completeness` and `oneLinkingVehicle_mem_sequent_iff`,
  in `LocalisedStellar.Completeness`) needs the polarity of the linking fixed in advance
  (`PolarityOriented Γ L`: each pair joins a leaf of some `Xᵢ`, first, to a leaf of some `Xⱼ^⊥`).
  On a balanced sequent the semantic tests themselves recover the orientation and the typing. That
  is substantially stronger than proving correctness after supplying the appropriate orientation.
  The hypotheses on the linking are still that it is one (`IsLinking Γ L`) and that the member
  presents its polarised vehicle (`oneLinkingVehicle L`); there is none on its polarity or its
  orientation.
- *The canonical vehicle* (`vehicle_mem_sequent_iff_of_balanced`). For a nonempty, balanced `⊢ Γ`
  and a linking `L` of its leaves, with no hypothesis on the polarity of `L`:
  `sequent Γ (vehicle Γ L) ↔ JoinsDual Γ L ∧ (structureOf Γ L).CorrectMLL = true`.
- *The polarity is recovered* (`no_negativeRay_at_atom`, `polarityOriented_of_balanced`). A member
  of `⟦⊢ Γ⟧ᵒ` that is the polarised vehicle of a linking carries no negative ray at a leaf of a
  positive literal, so the second end of each pair, where the vehicle's negative ray is, is a leaf
  of a negative literal. On a balanced sequent a count then puts every first end at a leaf of a
  positive literal: the linking is `PolarityOriented`.
- *Every provable sequent is balanced* (`balanced_of_joinsDual`): every sequent with a linking that
  joins dual atoms is, each pair joining one positive and one negative leaf, and so every provable
  one. Balance is implied by the provability that ES2022 Thm 6.14 assumes, and on an unbalanced
  sequent no linking joins dual atoms.
- *The unbalanced counterexample* (`negLeavesLinking_mem_sequent`), as important as the theorem: it
  explains why the balance condition cannot simply be omitted. The sequent `⊢ X₀^⊥ ⊗ X₀^⊥`
  (`negAtomTensor`) is unbalanced. The pair `(u, v)` of its two negative leaves
  (`negLeavesLinking`) is a linking of it (`isLinking_negLeavesLinking`), and its polarised vehicle
  `[+u(X), −v(X)]` is a member of `⟦⊢ X₀^⊥ ⊗ X₀^⊥⟧ᵒ`, though the linking joins no dual atoms
  (`negLeavesLinking_not_joinsDual`) and its structure is not `CorrectMLL`
  (`negLeavesLinking_not_correctMLL`). The vehicle passes every test of the formula
  (`orthogonal_negLeavesLinking`): its ray `+u(X)` is at a negative leaf, where no test carries a
  negative ray, so no test sees it. So without balance membership need not give typing or
  correctness.
- *The calibration* (`LocalisedStellarExamples.polaritySequent_rejected`, in
  `LocalisedStellar.BalancedCompletenessExamples`). The model rejects the polarised vehicle of
  every linking of the balanced `⊢ X₀ ⊗ X₀^⊥, X₀^⊥ ⅋ X₀` that pairs its two leaves `X₀`, in either
  orientation, though #337's `StrictOne` accepts the crossed linking, which pairs them
  (`ProofLikeTypingExamples.Lx_strictOne_p` and `Lx_untyped_p`, in `Calibration`): a member would
  join dual atoms (`completeness_balanced`).

**What the typing shows, and what it does not.** The basis `Ωᵒ_i(ℓ) = ¬¬{[+ℓ(X)], [+ℓ(i·Y)]}`
already encodes the identity of each atom in a payload, `i·Y`. What is recovered, here as in
`LocalisedStellar.Completeness`, is typing from that encoding, by unification and the observation
by one class; it is not shown that typing emerges from untyped interaction
(`LocalisedStellar.Atoms` says the same of the axiom). What balance adds is the polarity: the
orientation of each pair is read off the tests, not supplied.

**Completeness for linking vehicles only.** The theorems here are about the polarised vehicles of
linkings, and the constellations that present them. Being a linking vehicle is an essential
hypothesis: the interpretation has members that are no proof's vehicle, `∅ ∈ ⟦⊢ Xᵢ^⊥⟧ᵒ` among
them (`LocalisedStellarExamples.empty_mem_sequent_negAtom`), so membership alone is not
provability.

**The proof.**
- *One-off tests* (`exists_payloadChange_tests`, `exists_payloadChange_placedTests`). A leaf `v` of
  `Xᵢ` in `C` is a leaf of `Xᵢ^⊥` in `C^⊥` (`negAtomAt_dual_of_at`). There a generic test `G` of
  `C` has a payload change `W` with any ground plain payload `i·c` at `v` that is a test too
  (`exists_payloadChange_negAtomAt`, through `interp_dual`), and so is `W` with any other ground
  ray `+v(q')` appended to the changed star (`addRay_mem_neg`: the members of `C` carry no negative
  ray at `v`, by the sign normal form `signNormalForm_and_dual`, and are test sides,
  `member_facts`). Beside the generic adapted tests of the other formulas
  (`placedAdaptedTest_sides`), they are tests of the sequent.
- *No negative ray at a positive leaf* (`no_negativeRay_at_atom`). Against these tests, as the
  generic and changed sides, the vehicle is a test side (`oneLinkingVehicle_testSide`), orthogonal
  to all of them; forcing (`no_wrongSign_ray`, at two distinct ground payloads) excludes a
  negative ray of the vehicle at a leaf of a positive literal.
- *The count* (`polarityOriented_of_balanced`). The ends of `L` are a permutation of the leaves
  (`IsLinking`); every second end is a leaf of a negative literal (`isLeaf_atom_or_negAtom`,
  `rayRef_oneLinkingVehicle_one`), so counting the leaves of positive literals over the ends
  (`linkingEnds_countP`, `linkingEnds_length`), balance puts all `L.length` of them among the
  first ends.
- *Completeness* is then `completeness` of `LocalisedStellar.Completeness`, and the orientation
  `orient_eq_self`.
- *The canonical vehicle.* `vehicle Γ L` is the polarised vehicle of `orient Γ L`, a linking
  (`isLinking_orient`). `completeness_balanced` there, transported back along `linkEquiv_orient`
  with the main library's `joinsDual_of_linkEquiv` and `Derivation.correctMLL_of_linkEquiv`, gives
  the forward direction; the converse is soundness, `vehicle_mem_sequent`.
- *The counterexample.* `[−v(X)]` is a member of `⟦X₀^⊥ ⊗ X₀^⊥⟧ᵒ`
  (`oneRay_rightNegLeaf_mem_interp`: `∅ ⊎ [−v(X)]` lies in the pre-tensor of `⟦X₀^⊥⟧_u` and
  `⟦X₀^⊥⟧_v`), and `+u(X)` appended to it is the vehicle, up to presentation
  (`addRay_oneRay_rightNegLeaf`, `addRay_oneRay_rightNegLeaf_equiv`). Against a test `T` the
  member's union is a tree (`member_test_tree`, the probe's `tree_glue`); the appended ray is
  unlinked (`AddedRayUnlinked`), since `T` carries no negative ray at the negative leaf `u`
  (`signNormalForm_and_dual`); and an unlinked ray appended to a tree keeps one class
  (`orthogonal_addRay_of_tree`). The counterexample uses `member_test_tree`, of
  `LocalisedStellar.TestNormalForms`; `completeness_balanced` does not, and `member_test_tree` is
  in the promotion for the counterexample (#58 issuecomment-7107526399).

**The key bound.** `exists_payloadChange_tests` takes the bound `N` of `member_facts` from
`SitePartition.keys_bounded`, and `member_test_tree` takes its own, so no statement here has `N` in
it.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: correct saturated classes of the library's ray-injective execution: one substitution
  per star from one class
  (`RawConstellation.AtMostOnePartner.exists_linksSolvedBySubstitutions_of_singleClass`) and one
  class from a solved tree (`singleClass_of_solvedTreeBySubstitutions`), in
  `orthogonal_addRay_of_tree`, and the forcing of `LocalisedStellar.TestNormalForms`.
- Item 2 [H4]: site rays and their links (`dual_siteRay_iff`, `dual_located`), through the frames
  of `LocalisedStellar.TestFrames`.
- Item 4 [H3, H4] and item 5 [H3]: the universe `𝒰ᵒ` at the sites of a formula and of a sequent
  (`Universe.union`, `oneRay_universe`, `empty_universe`), and orthogonality.
- Items 6–8 [H1, H2]: relative negation, the basis (`empty_test`, `oneRay_test`) and the
  interpretation of every formula, with its tests (`interp_dual`), its interfaces
  (`LocalisedStellar.FormulaInterfaces`) and the sign normal form of
  `LocalisedStellar.TestNormalForms`; relocation is not used.
- Item 9: the n-ary interpretation of sequents (`sequent`, `placedTests`), at the root placement.
- Item 10: the polarised vehicle of a linking (`oneLinkingVehicle`), and the canonical vehicle
  (`vehicle`) in `vehicle_mem_sequent_iff_of_balanced`.
Item 3 (the selection) is not used: the statements are for the site colours.

**Changes from the research proofs.** The statements are those of the probe, under new names, with
these changes of form, none of content:
- The probe's `Polarised` is the main library's `PolarityOriented` (`LocatedOneClassCertification`),
  the same definition, as in `LocalisedStellar.Completeness`: in `polarityOriented_of_balanced`.
- A ground term is the library's structural `Term.Ground`, not the probes'
  `Ground g := ∀ θ, Term.subst θ g = g` (as in `LocalisedStellar.TestFrames`). The two agree on
  every term of the model's signature (`ground_iff_forall_subst_eq`), so the two statements that
  mention them, `exists_payloadChange_tests` and `exists_payloadChange_placedTests`, change form,
  not content.
- `leftNegLeaf` and `rightNegLeaf` (the probe's `nu` and `nv`) are `Calibration`'s
  `ProofLikeTypingExamples.a` and `b`, as values: `abbrev`s here, as in the probe, and `def`s
  there. They are defined again because the model's modules do not import `Calibration`.
The other changes are in proofs only:
- the probe's `negAtom_empty_member` gives way to #367's `empty_test`, which is its first
  conjunct; neither it nor its `HasSignedRayAt` is promoted;
- the probes' lemmas on the rays of a union give way to the library's
  (`RawConstellation.rayRef_disjointUnion`, `ProofStructure.rayRef_even`), their union of two
  members of the universe at apart sites to #367's `Universe.union`, with its arguments in another
  order, and their facts on a constellation with no link (`noLinks_facts`) to
  `RawConstellation.linearConstellations_of_noLink`;
- one class on a solved tree, with its finiteness of classes, comes from the library
  (`singleClass_of_solvedTreeBySubstitutions`, `RawConstellation.SingleClass.finiteClasses`), not
  from the probes' `tree_singleClass`; the probes' `class_solution`, `reach_mono`,
  `oneg_of_equiv`, `osequent_of_equiv` and `ends_length` are used under their names in the library
  and the model
  (`RawConstellation.AtMostOnePartner.exists_linksSolvedBySubstitutions_of_singleClass`,
  `RawConstellation.LinkReach.mono_linked`, `neg_of_equiv`, `sequent_of_equiv`,
  `linkingEnds_length`).
Not in the probe's statements: `vehicle_mem_sequent_iff_of_balanced`, new. Two of the probe's
declarations outside the promotion's essential closure are ported to back claims above:
`balanced_of_joinsDual`, and `isLinking_negLeavesLinking` (the probe's `Lnn_linking`).

**Scope.** Cut-free MLL without units, MIX-free derivations, sequents at their root placement, in
the localised, restricted reconstruction of `LocalisedStellar.Core`, under the hypotheses H1–H4
that its header states with their support: counting classes, on the library's ray-injective
execution, #292's linear base and stable sites. Not ES2022 as printed: not its Thm 6.11 or
Thm 6.14, not Def 6.9's proof-likeness, not Lemma 6.8; and no equivalence with ES2022's semantics
is claimed. Balance plays the part of Thm 6.14's provability, which implies it, but `⟦⊢ Γ⟧ᵒ` is not
Thm 6.14's `⟪⊢ Γ⟫¹_Ω`.

**What is not claimed.**
- *Completeness for linking vehicles only*, as above.
- *Not without balance.* Without balance, membership need not give typing or correctness: the
  counterexample. No linking of an unbalanced sequent joins dual atoms (`balanced_of_joinsDual`),
  so there typing could follow from membership only if no linking vehicle were a member, and the
  counterexample's is one. Only one orientation of its pair is checked; the other follows by the
  symmetry of `X₀^⊥ ⊗ X₀^⊥`, by hand.
- The equivalence `vehicle_mem_sequent_iff_of_balanced` asks `Γ ≠ []`, as soundness does
  (`vehicle_mem_sequent`); `completeness_balanced` does not.
- The probe's mixed pairs (`Mixed`, `polarised_of_mixed`, `completeness_mixed`) and its
  `shared_not_test` stay on the research branch, as `LocalisedStellar.Completeness` says.

**Not here.** The calibration at `⊢ X₀ ⊗ X₀^⊥, X₀^⊥ ⅋ X₀`, in
`LocalisedStellar.BalancedCompletenessExamples`. That no member at all, vehicle of a linking or not,
carries a negative ray at a leaf of a positive literal is `placed_no_negativeRay_at_atom`, in
`LocalisedStellar.SequentMembers`. Statements of the research probe
`Probe/V0Completeness.lean` (its section H, the counterexample of its section B, and
`oneClass_addFree` of its section on free rays; branch `research/c3-v0-completeness`, unchanged),
under the names here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open ProofLikeStructure (JoinsDual)

/-! ## One-off tests of a formula and of a sequent -/

section OneOff

/-- **A payload change is one for any signs that agree at its site.** -/
theorem PayloadChange.congr {W G : RawConstellation signature} {σ σ' : StableSite → Bool}
    {k p : Nat} {ℓ : StableSite} {w : Term signature} (h : PayloadChange W G σ k p ℓ w)
    (e : σ ℓ = σ' ℓ) : PayloadChange W G σ' k p ℓ w :=
  ⟨h.occ, by rw [← e]; exact h.changed, by rw [← e]; exact h.original, h.other⟩

/-- **A one-off test of a formula, and its extensions** (the body of
`noNegativeRayAt_tests_of_eq_neg`, for the tests of `C`): at a positive leaf `v` of `C` of index
`i`, a generic test `G`, its payload change `W` with the ground payload `i·c` at `v`, and `W` with a
ground ray `+v(q')`, `q' ≠ i·c`, appended to the changed star, are tests of `C`. -/
theorem exists_payloadChange_tests (C : Formula) (w : SequentVertex) {v : StableSite} {i : Nat}
    (hi : NegAtomAt C.dual w v i) {c : Term signature} (gc : Term.Ground c) (pc : PlainTerm c) :
    ∃ G W k p, tests C w G ∧ GenericSide G (formulaSites C w) (fun ℓ => !leafSign C w ℓ) ∧
      tests C w W ∧ VehicleSide W (formulaSites C w) (fun ℓ => !leafSign C w ℓ) ∧
      PayloadChange W G (fun ℓ => !leafSign C w ℓ) k p v (dot (indexTerm i) c) ∧
      ∀ q', PlainTerm q' → Term.Ground q' → q' ≠ dot (indexTerm i) c →
        tests C w (addRay W k (siteRay true v q')) := by
  obtain ⟨G, W, k, p, mG, gG, mW, vW, oW⟩ :=
    exists_payloadChange_negAtomAt C.dual w (hasLeafSigns_dual C w) hi gc pc
  rw [interp_dual] at mG mW
  rw [formulaSites_dual] at gG vW
  have hv : formulaSites C w v := by rw [← formulaSites_dual]; exact formulaSites_of_negAtomAt hi
  have hσv : (!leafSign C w v) = false := by
    have := eq_false_of_negAtomAt C.dual w (hasLeafSigns_dual C w) v i hi
    exact this
  obtain ⟨N, hN⟩ := SitePartition.keys_bounded C w
  refine ⟨G, W, k, p, mG, gG, mW, vW, oW, fun q' pq' gq' hne' => ?_⟩
  have hZ : ∀ Y, interp C w Y → TestSide Y (formulaSites C w) (fun ℓ => !leafSign C w ℓ) ∧
      ∀ k p s, Y.rayRef k p ≠ some (siteRay ((fun ℓ => !leafSign C w ℓ) v) v s) := fun Y hY => by
    refine ⟨(member_facts hY hN).1, fun k p s => ?_⟩
    show Y.rayRef k p ≠ some (siteRay (!leafSign C w v) v s)
    rw [hσv]
    have hpos : isNegativeLeaf C w v = false := by
      simpa [leafSign] using hσv
    exact ((signNormalForm_and_dual C).1 w).1 v hv hpos Y hY k p s
  have key := addRay_mem_neg (Z := interp C w) (k := k) vW gG oW.twin mG mW hZ
    (fun Y hY => pairwiseUnifiable_of_payloadChange gG (hZ Y hY).1 (mG.2 Y hY).symm vW oW
      (mW.2 Y hY).symm) hv pq'
    (fun k' p' m' h => by
      have e := vW.uniq h oW.changed
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [oW.changed] at h
      obtain ⟨-, -, rfl⟩ := siteRay_inj (Option.some.inj h)
      exact not_unifiable_of_ground gq' (ground_dot_indexTerm i gc) hne')
  have hneg : isNegativeLeaf C w v = false := by simpa [leafSign] using hσv
  simp only [Bool.not_not, hneg, Bool.not_false] at key
  exact key

/-- **A leaf of `Xᵢ` in `C` is a leaf of `Xᵢ^⊥` in `C^⊥`**, at the same site. -/
theorem negAtomAt_dual_of_at : ∀ (C : Formula) (w : SequentVertex) (π : List Branch) {i : Nat},
    C.at? π = some (.atom i) → NegAtomAt C.dual w (.address (w.1, w.2 ++ π)) i
  | .atom _, w, [], _, h => by cases h; exact ⟨by simp, rfl⟩
  | .negAtom _, _, [], _, h => by cases h
  | .tensor _ _, _, [], _, h => by cases h
  | .par _ _, _, [], _, h => by cases h
  | .atom _, _, _ :: _, _, h => by cases h
  | .negAtom _, _, _ :: _, _, h => by cases h
  | .tensor a _, w, .left :: π, _, h => .inl (by
      simpa [child, List.append_assoc] using negAtomAt_dual_of_at a (child w .left) π h)
  | .tensor _ b, w, .right :: π, _, h => .inr (by
      simpa [child, List.append_assoc] using negAtomAt_dual_of_at b (child w .right) π h)
  | .par a _, w, .left :: π, _, h => .inl (by
      simpa [child, List.append_assoc] using negAtomAt_dual_of_at a (child w .left) π h)
  | .par _ b, w, .right :: π, _, h => .inr (by
      simpa [child, List.append_assoc] using negAtomAt_dual_of_at b (child w .right) π h)

/-- **One-off tests of a sequent**: the formula's one-off, beside generic tests of the other
formulas. -/
theorem exists_payloadChange_placedTests : ∀ (Θ : Placement), PlacedApart Θ → ∀ {C : Formula}
    {w : SequentVertex} {v : StableSite} {i : Nat}, (C, w) ∈ Θ → NegAtomAt C.dual w v i →
    ∀ {c : Term signature}, Term.Ground c → PlainTerm c →
    ∃ G W k p, placedTests Θ G ∧ GenericSide G (placedSites Θ) (fun ℓ => !placedSign Θ ℓ) ∧
      placedTests Θ W ∧ VehicleSide W (placedSites Θ) (fun ℓ => !placedSign Θ ℓ) ∧
      PayloadChange W G (fun ℓ => !placedSign Θ ℓ) k p v (dot (indexTerm i) c) ∧
      ∀ q', PlainTerm q' → Term.Ground q' → q' ≠ dot (indexTerm i) c →
        placedTests Θ (addRay W k (siteRay true v q'))
  | [], _, _, _, _, _, hc, _, _, _, _ => by cases hc
  | (C', w') :: Θ, h, C, w, v, i, hc, hi, c, gc, pc => by
      obtain ⟨g', -, -⟩ := placedAdaptedTest_sides (fun _ => false) Θ h.tail
      have apart : ∀ ℓ, formulaSites C' w' ℓ → placedSites Θ ℓ → False :=
        fun ℓ h₁ h₂ => formulaSites_apart_placed h.head ℓ h₁ h₂
      have s₁ : ∀ ℓ, formulaSites C' w' ℓ → (!leafSign C' w' ℓ) = !placedSign ((C', w') :: Θ) ℓ :=
        fun ℓ hℓ => by rw [placedSign_eq_leafSign h List.mem_cons_self hℓ]
      have s' : ∀ ℓ, placedSites Θ ℓ → (!placedSign Θ ℓ) = !placedSign ((C', w') :: Θ) ℓ :=
        fun ℓ hℓ => by rw [placedSign_cons_of_placedSites h hℓ]
      rcases List.mem_cons.mp hc with e | hc
      · cases e
        obtain ⟨G, W, k, p, mG, gG, mW, vW, oW, ext⟩ := exists_payloadChange_tests _ _ hi gc pc
        have hv := formulaSites_of_negAtomAt hi
        rw [formulaSites_dual] at hv
        refine ⟨G.disjointUnion (placedAdaptedTest (fun _ => false) Θ),
          W.disjointUnion (placedAdaptedTest (fun _ => false) Θ), 2 * k, p,
          ⟨_, _, mG, placedAdaptedTest_mem_placedTests _ Θ, rfl⟩, ?_,
          ⟨_, _, mW, placedAdaptedTest_mem_placedTests _ Θ, rfl⟩, ?_, ?_,
          fun q' pq' gq' hne' => ?_⟩
        · rw [placedSites_cons]
          exact (gG.congr s₁).union (g'.congr s') apart
        · rw [placedSites_cons]
          exact (vW.congr s₁).union (g'.vehicleSide.congr s') apart
        · exact oW.union_left.congr (s₁ v hv)
        · rw [addRay_disjointUnion_even]
          exact ⟨_, _, ext q' pq' gq' hne', placedAdaptedTest_mem_placedTests _ Θ, rfl⟩
      · obtain ⟨G, W, k, p, mG, gG, mW, vW, oW, ext⟩ :=
          exists_payloadChange_placedTests Θ h.tail hc hi gc pc
        have hv : placedSites Θ v :=
          ⟨(C, w), hc, by rw [← formulaSites_dual]; exact formulaSites_of_negAtomAt hi⟩
        have gC' : GenericSide (adaptedTest (fun _ => false) C' w') (formulaSites C' w')
            (fun ℓ => !leafSign C' w' ℓ) := by
          have := ((interface_interp_of_hasLeafSigns C'.dual w' (hasLeafSigns_dual C' w')).generic
            (formulaWitness_adaptedTest (fun _ => false) C' w')).2
          rwa [formulaSites_dual] at this
        refine ⟨(adaptedTest (fun _ => false) C' w').disjointUnion G,
          (adaptedTest (fun _ => false) C' w').disjointUnion W, 2 * k + 1, p,
          ⟨_, _, adaptedTest_mem_tests _ C' w', mG, rfl⟩, ?_,
          ⟨_, _, adaptedTest_mem_tests _ C' w', mW, rfl⟩, ?_, ?_, fun q' pq' gq' hne' => ?_⟩
        · rw [placedSites_cons]
          exact (gC'.congr s₁).union (gG.congr s') apart
        · rw [placedSites_cons]
          exact (gC'.vehicleSide.congr s₁).union (vW.congr s') apart
        · exact oW.union_right.congr (s' v hv)
        · rw [addRay_disjointUnion_odd]
          exact ⟨_, _, adaptedTest_mem_tests _ C' w', ext q' pq' gq' hne', rfl⟩

end OneOff

/-! ## No negative ray at a positive leaf -/

section NoNegativeRay

/-- **No negative ray at a positive leaf**, in a member of `⟦⊢ Γ⟧ᵒ` that is a linking vehicle:
`no_wrongSign_ray`, with the generic sequent tests, their one-offs at the leaf and their
extensions as the family. -/
theorem no_negativeRay_at_atom {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (h : sequent Γ (oneLinkingVehicle L)) {x : SequentVertex} {i : Nat}
    (hx : IsVertex Γ x (.atom i)) {k p : Nat} {q : Term signature}
    (hq : (oneLinkingVehicle L).rayRef k p = some (siteRay false (.address x) q)) : False := by
  have hΘ := rootPlacement_apart Γ 0
  obtain ⟨B, hB, hat⟩ := hx
  have hc := mem_rootPlacement_of (Γ := Γ) 0 x.1 hB
  rw [Nat.zero_add] at hc
  have hi : NegAtomAt B.dual (x.1, []) (.address x) i := by
    have := negAtomAt_dual_of_at B (x.1, []) x.2 hat
    simpa using this
  have hσ : (!placedSign (rootPlacement Γ 0) (.address x)) = false := by
    rw [placedSign_of_isVertex_atom ⟨B, hB, hat⟩]; rfl
  refine no_wrongSign_ray (S := placedSites (rootPlacement Γ 0))
    (σ := fun ℓ => !placedSign (rootPlacement Γ 0) ℓ) (oneLinkingVehicle_testSide hL _)
    (ground_dot_indexTerm i (ground_indexTerm 0)) (ground_dot_indexTerm i (ground_indexTerm 1))
    (plainTerm_dot_indexTerm i (plainTerm_indexTerm 0))
    (plainTerm_dot_indexTerm i (plainTerm_indexTerm 1)) (dot_indexTerm_zero_ne_one i)
    (fun m hm => ?_) (show _ = some (siteRay ((fun ℓ => !placedSign (rootPlacement Γ 0) ℓ)
      (.address x)) (.address x) q) by
        show _ = some (siteRay (!placedSign (rootPlacement Γ 0) (.address x)) (.address x) q)
        rw [hσ]; exact hq)
  obtain ⟨c, gc, pc, rfl⟩ := exists_ground_eq_dot_indexTerm hm
  obtain ⟨G, W, k₀, p₀, mG, gG, mW, vW, oW, ext⟩ :=
    exists_payloadChange_placedTests _ hΘ hc hi gc pc
  have hsign : (!(fun ℓ => !placedSign (rootPlacement Γ 0) ℓ) (.address x)) = true := by
    simp only [hσ, Bool.not_false]
  refine ⟨G, W, k₀, p₀, gG, h.2 _ mG, vW, oW, h.2 _ mW, fun q' pq' gq' hne' => ?_⟩
  rw [hsign]
  exact h.2 _ (ext q' pq' gq' hne')

end NoNegativeRay

/-! ## Balanced sequents: the polarity is recovered -/

section Balanced

/-- **A balanced sequent**: as many leaves of positive literals as of negative ones. -/
def Balanced (Γ : List Formula) : Prop :=
  2 * (ProofLikeStructure.leafVertices Γ 0).countP (fun x => (leafLabel Γ x).IsPositiveAtom) =
    (ProofLikeStructure.leafVertices Γ 0).length

/-- **Counting the ends of a linking**, pair by pair. -/
theorem linkingEnds_countP (p : SequentVertex → Bool) (L : Links) :
    (L.flatMap fun e => [e.1, e.2]).countP p =
      L.countP (fun e => p e.1) + L.countP (fun e => p e.2) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
      simp only [List.flatMap_cons, List.countP_append, ih, List.countP_cons, List.countP_nil]
      omega

/-- **A leaf is a leaf of a positive literal or of a negative one**, as its label says. -/
theorem isLeaf_atom_or_negAtom {Γ : List Formula} {x : SequentVertex} (hx : IsLeaf Γ x) :
    ((leafLabel Γ x).IsPositiveAtom = true ∧ ∃ i, IsVertex Γ x (.atom i)) ∨
      ((leafLabel Γ x).IsPositiveAtom = false ∧ ∃ j, IsVertex Γ x (.negAtom j)) := by
  obtain ⟨C, hC, hCa⟩ := hx
  rw [leafLabel_of_isVertex hC]
  cases C with
  | atom i => exact .inl ⟨rfl, i, hC⟩
  | negAtom j => exact .inr ⟨rfl, j, hC⟩
  | tensor _ _ => cases hCa
  | par _ _ => cases hCa

/-- **On a balanced sequent the polarity is recovered**: every negative end is at a negative leaf
(`no_negativeRay_at_atom`), so the positive leaves are among the positive ends, as many as the
pairs. -/
theorem polarityOriented_of_balanced {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (hb : Balanced Γ) (h : sequent Γ (oneLinkingVehicle L)) : PolarityOriented Γ L := by
  let pos : SequentVertex → Bool := fun x => (leafLabel Γ x).IsPositiveAtom
  have leaf : ∀ {x}, x ∈ (L.flatMap fun e => [e.1, e.2]) → IsLeaf Γ x := fun hx =>
    ProofLikeStructure.mem_leafVertices_iff.mp (hL.mem_iff.mp hx)
  have neg₂ : ∀ e ∈ L, pos e.2 = false ∧ ∃ j, IsVertex Γ e.2 (.negAtom j) := fun e he => by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
    rcases isLeaf_atom_or_negAtom
        (leaf (List.mem_flatMap.mpr ⟨_, he, by simp⟩) : IsLeaf Γ L[n].2) with
      ⟨-, i, hi⟩ | H
    · exact (no_negativeRay_at_atom hL h hi (rayRef_oneLinkingVehicle_one L hn)).elim
    · exact H
  have hcount := linkingEnds_countP pos L
  have h0 : L.countP (fun e => pos e.2) = 0 :=
    List.countP_eq_zero.mpr fun e he => by simp [(neg₂ e he).1]
  rw [h0, Nat.add_zero, List.Perm.countP_eq pos hL] at hcount
  have hlen : (ProofLikeStructure.leafVertices Γ 0).length = 2 * L.length := by
    rw [← hL.length_eq, linkingEnds_length]
  have hall : L.countP (fun e => pos e.1) = L.length := by
    have := hb
    unfold Balanced at this
    rw [hlen] at this
    change 2 * (ProofLikeStructure.leafVertices Γ 0).countP pos = _ at this
    omega
  intro e he
  refine ⟨?_, (neg₂ e he).2⟩
  rcases isLeaf_atom_or_negAtom
      (leaf (List.mem_flatMap.mpr ⟨_, he, by simp⟩) : IsLeaf Γ e.1) with
    ⟨-, H⟩ | ⟨hf, -⟩
  · exact H
  · have := List.countP_eq_length.mp hall e he
    simp only [pos] at this
    rw [hf] at this
    cases this

/-- **Every sequent with a typed linking is balanced**, in particular every provable one: each pair
joins one positive and one negative leaf. -/
theorem balanced_of_joinsDual {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (hd : JoinsDual Γ L) : Balanced Γ := by
  let pos : SequentVertex → Bool := fun x => (leafLabel Γ x).IsPositiveAtom
  have one : ∀ e ∈ L, (pos e.1 = true ∧ pos e.2 = false) ∨ (pos e.1 = false ∧ pos e.2 = true) :=
    fun e he => by
      obtain ⟨C, h₁, hC, h₂⟩ := hd e he
      simp only [pos, leafLabel_of_isVertex h₁, leafLabel_of_isVertex h₂]
      cases C with
      | atom i => exact .inl ⟨rfl, rfl⟩
      | negAtom i => exact .inr ⟨rfl, rfl⟩
      | tensor _ _ => cases hC
      | par _ _ => cases hC
  have hsum : ∀ M : Links, (∀ e ∈ M, (pos e.1 = true ∧ pos e.2 = false) ∨
      (pos e.1 = false ∧ pos e.2 = true)) →
      M.countP (fun e => pos e.1) + M.countP (fun e => pos e.2) = M.length := by
    intro M hM
    induction M with
    | nil => rfl
    | cons e M ih =>
        simp only [List.countP_cons, List.length_cons]
        have := ih fun e' he' => hM e' (List.mem_cons_of_mem _ he')
        rcases hM e List.mem_cons_self with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] <;> omega
  unfold Balanced
  rw [← (List.Perm.countP_eq pos hL), linkingEnds_countP, hsum L one, ← hL.length_eq,
    linkingEnds_length]

/-- **Completeness for balanced sequents, with no hypothesis on the linking's polarity.** For a
linking `L` of a balanced `⊢ Γ` and `V` presenting its polarised vehicle, `V ∈ ⟦⊢ Γ⟧ᵒ` forces the
positive-first orientation, dual atoms, `CorrectMLL`, and a MIX-free derivation of `⊢ Γ` with
linking `L` up to orientation and order, whose polarised vehicle presents `V`. Every sequent with a
typed linking is balanced (`balanced_of_joinsDual`). -/
theorem completeness_balanced {Γ : List Formula} {L : Links} {V : RawConstellation signature}
    (hL : IsLinking Γ L) (hb : Balanced Γ) (hV : V.PresentationEquivalent (oneLinkingVehicle L))
    (h : sequent Γ V) :
    orient Γ L = L ∧ JoinsDual Γ L ∧ (structureOf Γ L).CorrectMLL = true ∧
      ∃ d : Derivation Γ, d.MixFree ∧ LinkEquiv d.linking L ∧
        V.PresentationEquivalent d.oneVehicle := by
  obtain ⟨eV⟩ := hV
  have hp := polarityOriented_of_balanced hL hb (sequent_of_equiv h eV)
  exact ⟨orient_eq_self fun e he => (hp e he).1, completeness hL hp ⟨eV⟩ h⟩

/-- **Membership of the canonical vehicle on a balanced sequent**: for a linking `L` of a nonempty,
balanced `⊢ Γ`, its canonical vehicle `vehicle Γ L` is a member of `⟦⊢ Γ⟧ᵒ` exactly when `L` joins
dual atoms and its structure is `CorrectMLL`, with no hypothesis on the polarity of `L`. -/
theorem vehicle_mem_sequent_iff_of_balanced {Γ : List Formula} {L : Links} (hne : Γ ≠ [])
    (hL : IsLinking Γ L) (hb : Balanced Γ) :
    sequent Γ (vehicle Γ L) ↔ JoinsDual Γ L ∧ (structureOf Γ L).CorrectMLL = true := by
  refine ⟨fun h => ?_, fun ⟨hd, hc⟩ => vehicle_mem_sequent hne hL hd hc⟩
  obtain ⟨-, hd, -, d, hm, hdL, -⟩ :=
    completeness_balanced (V := vehicle Γ L) (isLinking_orient hL) hb ⟨.refl _⟩ h
  have hd' : JoinsDual Γ L := joinsDual_of_linkEquiv (linkEquiv_orient Γ L).symm hd
  exact ⟨hd', d.correctMLL_of_linkEquiv hm hL hd' (hdL.trans (linkEquiv_orient Γ L).symm)⟩

end Balanced

/-! ## The unbalanced counterexample: `⊢ X₀^⊥ ⊗ X₀^⊥` -/

section Counterexample

/-- **An unlinked extra ray keeps one class, given the tree**: if `W ⊎ T` is one class in `𝒰ᵒ_S`,
acyclic, with every star reaching every star, and the ray `x` appended to a star of `W` is located
at `S` and dual to no ray of the result, then the result is one class in `𝒰ᵒ_S`. -/
theorem orthogonal_addRay_of_tree {S : StableSite → Prop} {W T : RawConstellation signature}
    {k : Nat} {x : Term signature} (hO : Orthogonal S W T)
    (hac : DependencyAcyclic (frame W T) selectStable)
    (hreach : ∀ o o' : (frame W T).Occurrence, (frame W T).LinkReach selectStable o.val o'.val)
    (hf : AddedRayUnlinked W T k x) (hx : LocatedRay S x) : Orthogonal S (addRay W k x) T := by
  obtain ⟨N, hN⟩ := hO.1.1.1
  have hone : (frame W T).AtMostOnePartner selectStable := hO.1.1.2.1
  obtain ⟨κ, hκ⟩ :=
    RawConstellation.AtMostOnePartner.exists_linksSolvedBySubstitutions_of_singleClass
      hN hone hac hO.2 hreach
  have hN' : (frame (addRay W k x) T).SupportBelow N :=
    fun n hn => hN n ((isSome_frame_addRay n).mp hn)
  have hone' : (frame (addRay W k x) T).AtMostOnePartner selectStable := hf.atMostOnePartner hone
  obtain ⟨⟨o, ho⟩⟩ := hO.2.nonempty
  have hreach' : ∀ o' : (frame (addRay W k x) T).Occurrence,
      (frame (addRay W k x) T).LinkReach selectStable o o'.val :=
    fun o' => RawConstellation.LinkReach.mono_linked (fun i j h => linked_frame_addRay h)
      (hreach ⟨o, ho⟩ ⟨o'.val, (isSome_frame_addRay o'.val).mp o'.property⟩)
  have hsc := singleClass_of_solvedTreeBySubstitutions hN' hone' (hf.dependencyAcyclic hac)
    ⟨⟨o, (isSome_frame_addRay o).mpr ho⟩⟩ (fun o₁ o₂ => (hreach' o₁).symm.trans (hreach' o₂))
    (hf.linksSolvedBySubstitutions hκ)
  refine ⟨⟨⟨⟨N, hN'⟩, hone', hsc.finiteClasses⟩, fun n p y hy => ?_⟩, hsc⟩
  rcases rayRef_frame_addRay hy with hy | ⟨-, -, -, rfl⟩
  · exact hO.1.2 n p y hy
  · exact hx

/-- **`X₀^⊥ ⊗ X₀^⊥`**: two negative leaves under a tensor. -/
abbrev negAtomTensor : Formula := .tensor (.negAtom 0) (.negAtom 0)

/-- **Its left leaf** `u = (0, l)`. -/
abbrev leftNegLeaf : SequentVertex := (0, [.left])

/-- **Its right leaf** `v = (0, r)`. -/
abbrev rightNegLeaf : SequentVertex := (0, [.right])

/-- **The linking `[(u, v)]`**, which joins its two negative leaves. Up to orientation it is the
only linking of `⊢ X₀^⊥ ⊗ X₀^⊥`; its other orientation, `[(v, u)]`, is not checked here. -/
abbrev negLeavesLinking : Links := [(leftNegLeaf, rightNegLeaf)]

/-- **It is a linking of `⊢ X₀^⊥ ⊗ X₀^⊥`.** -/
theorem isLinking_negLeavesLinking : IsLinking [negAtomTensor] negLeavesLinking := by
  unfold IsLinking; decide

/-- **The linking joins no dual atoms.** -/
theorem negLeavesLinking_not_joinsDual : ¬ JoinsDual [negAtomTensor] negLeavesLinking := by
  intro h
  obtain ⟨C, ⟨B, hB, hC⟩, -, ⟨B', hB', hC'⟩⟩ :=
    h (leftNegLeaf, rightNegLeaf) (List.mem_singleton.mpr rfl)
  cases hB; cases hB'; cases hC; cases hC'

/-- **Its structure is not `CorrectMLL`**: the axiom and the tensor close a cycle. -/
theorem negLeavesLinking_not_correctMLL :
    (structureOf [negAtomTensor] negLeavesLinking).CorrectMLL = false := by decide

/-- **The comparison member `[−v(X)]`**: `∅ ⊎ [−v(X)]` is in the pre-tensor of `⟦X₀^⊥⟧_u` and
`⟦X₀^⊥⟧_v`, so in its closure, up to presentation. -/
theorem oneRay_rightNegLeaf_mem_interp :
    interp negAtomTensor (0, []) (oneRay false (.address rightNegLeaf) X) := by
  have hU : Universe (formulaSites negAtomTensor (0, []))
      ((emptyConstellation signature).disjointUnion (oneRay false (.address rightNegLeaf) X)) :=
    Universe.union (fun ℓ h₁ h₂ => by
        have e : StableSite.address leftNegLeaf = .address rightNegLeaf := h₁.symm.trans h₂
        exact absurd (StableSite.address.inj e) (by decide))
      (empty_universe _) (oneRay_universe plainTerm_X)
  have h : tensor (formulaSites (.negAtom 0) (child (0, []) .left))
      (formulaSites (.negAtom 0) (child (0, []) .right)) (interp (.negAtom 0) (child (0, []) .left))
      (interp (.negAtom 0) (child (0, []) .right))
      ((emptyConstellation signature).disjointUnion (oneRay false (.address rightNegLeaf) X)) :=
    mem_neg_neg hU ⟨_, _, empty_test (i := 0) (ℓ := .address (child (0, []) .left)),
      oneRay_test (ℓ := .address rightNegLeaf) (i := 0) plainTerm_X (unifiable_X _), rfl⟩
  exact neg_of_equiv h (RawConstellation.disjointUnion_empty_left _)

/-- **`+u(X)` appended to `[−v(X)]` is the vehicle `[+u(X), −v(X)]`**, its rays swapped. -/
theorem addRay_oneRay_rightNegLeaf :
    addRay (oneRay false (.address rightNegLeaf) X) 0 (siteRay true (.address leftNegLeaf) X) =
      RawConstellation.ofList [binaryStar (siteRay false (.address rightNegLeaf) X)
        (siteRay true (.address leftNegLeaf) X)] := by
  funext j
  unfold addRay
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte]
    show (some (unaryStar (siteRay false (.address rightNegLeaf) X))).map _ = some _
    simp only [Option.map_some, unaryStar, binaryStar, Option.some.injEq]
    congr 1
    funext i
    by_cases hi : i.val = 0
    · simp [hi]
    · simp [hi, show ¬ i.val < 1 by omega]
  · simp only [hj, ↓reduceIte]
    show ([unaryStar _] : List (RawStar signature))[j]? =
      ([binaryStar _ _] : List (RawStar signature))[j]?
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- **It presents the polarised vehicle of `negLeavesLinking`.** -/
noncomputable def addRay_oneRay_rightNegLeaf_equiv :
    (addRay (oneRay false (.address rightNegLeaf) X) 0
      (siteRay true (.address leftNegLeaf) X)).PresentationEquiv
      (oneLinkingVehicle negLeavesLinking) := by
  rw [addRay_oneRay_rightNegLeaf]
  exact ofList_moveToEnd [] [] (binaryStar_swap _ _)

/-- **The vehicle passes every test of `X₀^⊥ ⊗ X₀^⊥`**: its ray `+u(X)` is unlinked, since no test
of the tensor carries a negative ray at the negative leaf `u` (`signNormalForm_and_dual`), and the
rest is the member `[−v(X)]`, whose union with the test is a tree (`member_test_tree`). -/
theorem orthogonal_negLeavesLinking {T : RawConstellation signature}
    (hT : tests negAtomTensor (0, []) T) :
    Orthogonal (formulaSites negAtomTensor (0, [])) (oneLinkingVehicle negLeavesLinking) T := by
  have hM := oneRay_rightNegLeaf_mem_interp
  obtain ⟨hac, hreach⟩ := member_test_tree negAtomTensor (0, []) hT hM
  have hnf : NoNegativeRayAt (tests negAtomTensor (0, [])) (.address leftNegLeaf) :=
    ((signNormalForm_and_dual negAtomTensor).1 (0, [])).2 _ (.inl rfl) (by decide)
  have hf : AddedRayUnlinked (oneRay false (.address rightNegLeaf) X) T 0
      (siteRay true (.address leftNegLeaf) X) := by
    intro b y hy hd
    have hloc : Located (formulaSites negAtomTensor (0, [])) T := hT.1.2
    rcases rayRef_frame_addRay hy with hy | ⟨-, -, -, rfl⟩
    · rw [RawConstellation.rayRef_disjointUnion] at hy
      split at hy
      · obtain ⟨-, -, rfl⟩ := rayRef_ofList_unaryStar hy
        obtain ⟨-, e, -⟩ := (dual_siteRay_iff plainTerm_X plainTerm_X).mp hd
        exact absurd (StableSite.address.inj e) (by decide)
      · obtain ⟨c, ℓ, t, s, -, -, -, -, e1, rfl, -⟩ :=
          dual_located (L := formulaSites negAtomTensor (0, []))
            (.inl ⟨_, _, _, .inl rfl, plainTerm_X, rfl⟩) (hloc _ _ _ hy) hd
        obtain ⟨rfl, rfl, -⟩ := siteRay_inj e1
        exact hnf T hT _ _ _ hy
    · exact not_dual_self _ _ hd
  have h := orthogonal_addRay_of_tree (hT.2 _ hM) hac hreach hf
    (.inl ⟨_, _, _, .inl rfl, plainTerm_X, rfl⟩)
  exact h.of_equiv (addRay_oneRay_rightNegLeaf_equiv.disjointUnion (.refl T)) fun _ h => h

/-- **The counterexample.** The polarised vehicle `[+u(X), −v(X)]` of the linking `[(u, v)]`, up
to orientation the only linking of `⊢ X₀^⊥ ⊗ X₀^⊥`, lies in `⟦⊢ X₀^⊥ ⊗ X₀^⊥⟧ᵒ`, though the linking
does not join dual atoms and its structure is not `CorrectMLL`. -/
theorem negLeavesLinking_mem_sequent :
    sequent [negAtomTensor] (oneLinkingVehicle negLeavesLinking) := by
  have hsites : ∀ ℓ, formulaSites negAtomTensor (0, []) ℓ →
      placedSites (rootPlacement [negAtomTensor] 0) ℓ :=
    fun ℓ h => ⟨(negAtomTensor, (0, [])), List.mem_singleton.mpr rfl, h⟩
  refine ⟨?_, ?_⟩
  · have h := (orthogonal_negLeavesLinking
      (adaptedTest_mem_tests (fun _ => false) negAtomTensor (0, []))).1
    have hV : Universe (formulaSites negAtomTensor (0, []))
        (oneLinkingVehicle negLeavesLinking) := by
      refine ⟨RawConstellation.linearConstellations_of_noLink (fun a b x y hx hy hd => ?_)
        (oneLinkingVehicle_supportBelow negLeavesLinking),
        fun k p x hx => h.2 (2 * k) p x (ProofStructure.rayRef_even hx)⟩
      obtain ⟨hk, H⟩ := oneLinkingVehicle_rayRef hx
      obtain ⟨hk', H'⟩ := oneLinkingVehicle_rayRef hy
      have h0 : a.1 = 0 := by simpa using hk
      have h0' : b.1 = 0 := by simpa using hk'
      simp only [h0, h0', List.getElem_cons_zero] at H H'
      rcases H with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases H' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
        obtain ⟨e1, e2, -⟩ := (dual_siteRay_iff plainTerm_X plainTerm_X).mp hd
      · exact absurd e1 (by decide)
      · exact absurd (StableSite.address.inj e2) (by decide)
      · exact absurd (StableSite.address.inj e2) (by decide)
      · exact absurd e1 (by decide)
    exact hV.of_equiv hsites (.refl _)
  · rintro _ ⟨T₁, _, hT₁, rfl, rfl⟩
    exact (orthogonal_negLeavesLinking hT₁).of_equiv
      ((RawConstellation.disjointUnion_comm _ _).trans
        ((RawConstellation.disjointUnion_empty_right T₁).symm.disjointUnion (.refl _))) hsites

end Counterexample

end TranscendentalSyntax.MLL.LocalisedStellar
