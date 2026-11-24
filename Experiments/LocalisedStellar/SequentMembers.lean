import Experiments.LocalisedStellar.BalancedCompleteness

/-!
# The localised stellar model: the members of sequents

The rays of the members of a sequent in the localised stellar model ((V0) in #58, C3), and the links
of a member with a test of the sequent. The statements are for the interpretation of every apart
placement (`placed Θ`, `PlacedApart Θ`), so for every member of `⟦⊢ Γ⟧ᵒ`, at the root placement
(`rootPlacement_apart`): not only for the vehicles of linkings. They are the placement forms of what
`LocalisedStellar.TestNormalForms` proves of the members and tests of one formula, and of
`no_negativeRay_at_atom`. Like the rest of the model, this is an experimental alternative in the
blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction in the
main library.

**What it proves.** At a site `ℓ` of `Θ` the member sign is `placedSign Θ ℓ` (`+` at a leaf of `Xᵢ`,
`−` at a leaf of `Xᵢ^⊥`) and the test sign is its opposite. Let `Θ` be apart, `Φ` a member of
`placed Θ` and `T` a test of it (`placedTests Θ T`).
- *A member is a test side* (`placed_testSide`), for the test signs: at each site at most one ray of
  `Φ` has the member sign (`placed_memberSign_unique`), and it unifies with none of `Φ`'s own rays
  of the test sign there. This is `TestSide`'s exact strength. Rays of `Φ` of the test sign are
  neither excluded nor bounded in number by it, so it does not say that `Φ` has at most one ray at a
  site.
- *The signs at a site.* `Φ` has no negative ray at a leaf of a positive literal
  (`placed_no_negativeRay_at_atom`), so where the member sign is `+`
  (`placed_no_negativeRay_of_placedSign`); `T` has none where the member sign is `−`
  (`placedTests_no_negativeRay`). So a ray of `T` of the member sign and a ray of `Φ` of the test
  sign never meet at a site (`placed_no_wrongSign_pair`). Each may be there alone: a member may
  carry positive rays at a negative leaf, which no test sees (`negLeavesLinking_mem_sequent`, whose
  member carries `+u(X)` at the negative leaf `u`).
- *Forcing at a leaf* ((A4*) in #58's study, `placed_unifiable_of_literalAt`). Let `ℓ` be a leaf of
  a formula of `Θ` with the literal `L`, placed at `v`. The ray of `Φ` at `ℓ` of the member sign, if
  it has one, unifies with every plain payload that `L` admits for tests: every plain `w'` such that
  the one-ray star of the test sign with payload `w'` at `ℓ` is a test of `L` at `v`.
- *Right-sign pairs unify* ((A4), `placed_unifiable_rightSign_pair`): at a site, `T`'s ray of the
  test sign and `Φ`'s ray of the member sign.
- *The links of a member and a test* (`placed_test_links`, `placed_test_siteMatched`): every link of
  `Φ ⊎ T` joins `Φ`'s ray of the member sign and `T`'s ray of the test sign at one site, every such
  pair is a link, and `Φ ⊎ T` is site-matched for every `N` bounding the keys of the sites.

**The proof** (#58 issuecomment-7124715434, §5, and issuecomment-7124748856).
- *The test side.* The generic adapted test of the placement (`placedAdaptedTest`) is a test of it
  with a ray of variable payload, of the test sign, at every site. Two member-sign rays of `Φ` at
  one site, or one that unifies with an opposite-sign ray of `Φ` there, would give a ray two
  partners in its union with `Φ`, against the linear base that orthogonality asks of the union
  (`testSide_of_atMostOnePartner`).
- *The signs.* For the member, `no_wrongSign_ray` with the tests of
  `exists_payloadChange_placedTests`, as in `no_negativeRay_at_atom`, which uses that its member is
  a linking vehicle only for its test side. For the test, the sign normal form
  (`signNormalForm_and_dual`) of the formula that owns the site.
- *Forcing.* A test of `L` at `v` is a member of `L^⊥` there, so a witness of `C^⊥`'s interface
  carries its payload, renamed by some `f` (the joins at the `⊗`s of `C` rename the variables
  apart), and a payload change of a generic test of `C` has it at `ℓ`
  (`exists_payloadChange_tests_of_literalAt`). Beside the generic adapted tests of the other
  formulas, it is a payload change of a generic test of the placement
  (`exists_payloadChange_placedTests_of_tests`, from any one-off test of one of the formulas, with
  any payload; `exists_payloadChange_placedTests_of_literalAt`). Orthogonality to both gives the
  unification (`unifiable_of_payloadChange`), and `unifiable_of_rename` removes the renaming.
- *Right-sign pairs.* `T`'s ray at `ℓ` is a ray of a test `T₁` of the formula `(C, w)` of `Θ` that
  owns `ℓ` (`exists_tests_of_placedTests_rayRef`). At a leaf of `Xⱼ`, `T₁`'s payload `t` unifies
  with `j·Y` (`unifiable_of_literalAt`), so `[−ℓ(t)]` is a test of `Xⱼ`, and forcing at `t` gives
  `Unifiable t s`. At a leaf of `Xⱼ^⊥`, forcing at `j·Y` (`placed_unifiable_index_negAtom`) gives
  `Unifiable (j·Y) s`, so `[−ℓ(s)]` is a member of `Xⱼ^⊥`, and `unifiable_of_literalAt` gives
  `Unifiable s t`.
- *The links.* `designated_links` of `LocalisedStellar.StarPartitions`, for the two test sides `Φ`
  and `T`, whose wrong-sign rays never meet.

**The key bound.** As in `LocalisedStellar.StarPartitions`, the site-matched unions keep `ℓ.key < N`
explicit: `placed_test_siteMatched` asks `N` to bound the keys of the placement's sites
(`SitePartition.placed_keys_bounded` gives one for every placement).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: correct saturated classes of the library's ray-injective execution, through the
  forcing of `LocalisedStellar.TestNormalForms` and the bridge of `LocalisedStellar.Interface`.
- Item 2 [H4]: site rays and their links, through the frames of `LocalisedStellar.TestFrames`.
- Item 4 [H3, H4] and item 5 [H3]: the universe at the placement's sites, and orthogonality.
- Items 6–8 [H1, H2]: relative negation, the basis (its generators and its one-ray tests) and the
  interpretation of every formula, with its tests and its interfaces; relocation is not used.
- Item 9: the n-ary interpretation of placements, and their tests.
Items 3 and 10 (the selection and the vehicles) are not used here.

**Changes from the research proofs.** The statements are those of the probes, with these renamings:
`exists_payloadChange_placedTests_of_tests` (the probe's `exists_placedPayloadChange`),
`exists_payloadChange_placedTests_of_literalAt` (`exists_placedPayloadChange_of_literalAt`),
`placed_test_links` (`placed_links`) and `placed_test_siteMatched` (`placed_siteMatched`). In
proofs, `placed_test_links` is an instance of `designated_links`, whose argument the probe repeats.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. The facts are necessary conditions on members
and tests, not a characterisation. No hypothesis `Θ ≠ []` is needed: at the empty placement there is
no site, and the statements are vacuous. No most general unifiers (`hMGU`) are used.

**Not here.** The star partitions of members (`LocalisedStellar.SequentStarPartitions`); that
`Φ ⊎ T` is a tree, which for one formula is `member_test_tree` and for a placement
`placed_test_tree` (`LocalisedStellar.PlacementTrees`); and the sequent forms of the probes'
statements, which are those here at `rootPlacement Γ 0`. Statements of the research probes
`Probe/SequentTestSide.lean`, `Probe/SequentNoNegativeRay.lean`, `Probe/SequentLiteral.lean`,
`Probe/SequentRightSignPairs.lean` and `Probe/SequentLinks.lean` (branch
`research/c3-v0-formula-associativity`, unchanged), under the names here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## A member is a test side -/

section Side

/-- **A member of an apart placement is a test side**, at the placement's sites, for the test signs:
at each site at most one ray of the member sign, unifying with none of the member's own rays of the
opposite sign there. Rays of the test sign are neither excluded nor bounded in number. -/
theorem placed_testSide {Θ : Placement} (hΘ : PlacedApart Θ) {Φ : RawConstellation signature}
    (h : placed Θ Φ) : TestSide Φ (placedSites Θ) (fun ℓ => !placedSign Θ ℓ) := by
  obtain ⟨gG, -, -⟩ := placedAdaptedTest_sides (fun _ => false) Θ hΘ
  have hO := h.2 _ (placedAdaptedTest_mem_placedTests (fun _ => false) Θ)
  exact testSide_of_atMostOnePartner gG.vehicleSide
    (fun ℓ hℓ => by
      obtain ⟨k, p, v, hv⟩ := gG.cover ℓ hℓ
      exact ⟨k, p, _, hv, unifiable_var v⟩)
    h.1.2 hO.1.1.2.1

/-- **At most one ray of the member sign at each site**: two such rays of a member of an apart
placement at one site are one ray. -/
theorem placed_memberSign_unique {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ : RawConstellation signature} (h : placed Θ Φ) {ℓ : StableSite} {k p k' p' : Nat}
    {t t' : Term signature} (ht : Φ.rayRef k p = some (siteRay (placedSign Θ ℓ) ℓ t))
    (ht' : Φ.rayRef k' p' = some (siteRay (placedSign Θ ℓ) ℓ t')) : (k, p) = (k', p') :=
  (placed_testSide hΘ h).uniq (ℓ := ℓ) (by rw [Bool.not_not]; exact ht)
    (by rw [Bool.not_not]; exact ht')

end Side

/-! ## The signs at a site -/

section Signs

/-- **No negative ray at a positive leaf**: a member of an apart placement carries no negative ray
at a leaf `v` of a positive literal `Xᵢ` of one of its formulas `C` (so `v` is a leaf of `Xᵢ^⊥` in
`C^⊥`). The proof is that of `no_negativeRay_at_atom`, with `placed_testSide` for the test side of a
linking vehicle. -/
theorem placed_no_negativeRay_at_atom {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ : RawConstellation signature} (h : placed Θ Φ) {C : Formula} {w : SequentVertex}
    (hc : (C, w) ∈ Θ) {v : StableSite} {i : Nat} (hi : NegAtomAt C.dual w v i) {k p : Nat}
    {q : Term signature} (hq : Φ.rayRef k p = some (siteRay false v q)) : False := by
  have hv : formulaSites C w v := by
    rw [← formulaSites_dual]; exact formulaSites_of_negAtomAt hi
  have hσ : (!placedSign Θ v) = false := by
    rw [placedSign_eq_leafSign hΘ hc hv]
    exact eq_false_of_negAtomAt C.dual w (hasLeafSigns_dual C w) v i hi
  refine no_wrongSign_ray (S := placedSites Θ) (σ := fun ℓ => !placedSign Θ ℓ)
    (placed_testSide hΘ h)
    (ground_dot_indexTerm i (ground_indexTerm 0)) (ground_dot_indexTerm i (ground_indexTerm 1))
    (plainTerm_dot_indexTerm i (plainTerm_indexTerm 0))
    (plainTerm_dot_indexTerm i (plainTerm_indexTerm 1)) (dot_indexTerm_zero_ne_one i)
    (fun m hm => ?_) (show _ = some (siteRay ((fun ℓ => !placedSign Θ ℓ) v) v q) by
        show _ = some (siteRay (!placedSign Θ v) v q)
        rw [hσ]; exact hq)
  obtain ⟨c, gc, pc, rfl⟩ := exists_ground_eq_dot_indexTerm hm
  obtain ⟨G, W, k₀, p₀, mG, gG, mW, vW, oW, ext⟩ :=
    exists_payloadChange_placedTests Θ hΘ hc hi gc pc
  have hsign : (!(fun ℓ => !placedSign Θ ℓ) v) = true := by
    simp only [hσ, Bool.not_false]
  refine ⟨G, W, k₀, p₀, gG, h.2 _ mG, vW, oW, h.2 _ mW, fun q' pq' gq' hne' => ?_⟩
  rw [hsign]
  exact h.2 _ (ext q' pq' gq' hne')

/-- **A member carries no negative ray where the member sign is `+`**: the site is the leaf of a
positive literal. -/
theorem placed_no_negativeRay_of_placedSign {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ : RawConstellation signature} (h : placed Θ Φ) {ℓ : StableSite}
    (hσ : placedSign Θ ℓ = true) {k p : Nat} {q : Term signature}
    (hq : Φ.rayRef k p = some (siteRay false ℓ q)) : False := by
  obtain ⟨⟨C, w⟩, hc, hℓ⟩ := (h.1.2.rayRef_siteRay hq).2
  have hs := placedSign_eq_leafSign hΘ hc hℓ
  rw [hσ] at hs
  have hneg : isNegativeLeaf C w ℓ = false := by
    cases e : isNegativeLeaf C w ℓ
    · rfl
    · simp [leafSign, e] at hs
  have hd : isNegativeLeaf C.dual w ℓ = true := by
    rw [isNegativeLeaf_dual C w ℓ hℓ, hneg]; rfl
  obtain ⟨i, hi⟩ := exists_negAtomAt_of_isNegativeLeaf C.dual w ℓ hd
  exact placed_no_negativeRay_at_atom hΘ h hc hi hq

/-- **A test of an apart placement carries no negative ray where the member sign is `−`**: the sign
normal form (`signNormalForm_and_dual`) of the formula that owns the site. -/
theorem placedTests_no_negativeRay : ∀ (Θ : Placement), PlacedApart Θ →
    ∀ {T : RawConstellation signature}, placedTests Θ T → ∀ {ℓ : StableSite},
      placedSign Θ ℓ = false → ∀ {k p : Nat} {q : Term signature},
        T.rayRef k p = some (siteRay false ℓ q) → False
  | [], _, _, rfl, _, _, _, _, _, hq => by simp [rayRef_emptySide] at hq
  | (C, w) :: Θ, hΘ, _, ⟨T₁, T', hT₁, hT', rfl⟩, ℓ, hσ, k, p, q, hq => by
      rw [RawConstellation.rayRef_disjointUnion] at hq
      split at hq
      · have hℓ : formulaSites C w ℓ := (hT₁.1.2.rayRef_siteRay hq).2
        have hs := placedSign_eq_leafSign hΘ List.mem_cons_self hℓ
        rw [hσ] at hs
        have hneg : isNegativeLeaf C w ℓ = true := by
          cases e : isNegativeLeaf C w ℓ
          · simp [leafSign, e] at hs
          · rfl
        exact ((signNormalForm_and_dual C).1 w).2 ℓ hℓ hneg T₁ hT₁ _ _ _ hq
      · have hℓ : placedSites Θ ℓ := ((placedTests_located Θ hT').rayRef_siteRay hq).2
        rw [placedSign_cons_of_placedSites hΘ hℓ] at hσ
        exact placedTests_no_negativeRay Θ hΘ.tail hT' hσ hq

/-- **No wrong-sign pair at a site**: a ray of a test of the member sign and a ray of a member of
the test sign are never at one site. Either may be there alone. -/
theorem placed_no_wrongSign_pair {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ T : RawConstellation signature} (h : placed Θ Φ) (hT : placedTests Θ T) {ℓ : StableSite}
    {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (placedSign Θ ℓ) ℓ t))
    (hs : Φ.rayRef k' p' = some (siteRay (!placedSign Θ ℓ) ℓ s)) : False := by
  cases e : placedSign Θ ℓ
  · rw [e] at ht
    exact placedTests_no_negativeRay Θ hΘ hT e ht
  · rw [e] at hs
    exact placed_no_negativeRay_of_placedSign hΘ h e hs

end Signs

/-! ## One-off tests with a plain payload -/

section OneOff

/-- **The sign of the dual literal** is the opposite sign. -/
theorem literalSign_dual_of_literalAt {C : Formula} {w : SequentVertex} {ℓ : StableSite}
    {L : Formula} {v : SequentVertex} (hl : LiteralAt C w ℓ L v) :
    literalSign L.dual = !literalSign L := by
  rcases atom_or_negAtom_of_literalAt hl with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rfl

/-- **A one-off test of a formula with a plain payload.** At a leaf `ℓ` of `C` with the literal `L`
at `v`, every plain payload `w'` that `L` admits for tests (`[(!literalSign L) ℓ(w')]` is a test of
`L` at `v`) is carried, renamed by some `f`, by a payload change `W` of a generic test `G` of `C`,
both tests of `C`, with the test signs of `C`. -/
theorem exists_payloadChange_tests_of_literalAt (C : Formula) (w : SequentVertex)
    {ℓ : StableSite} {L : Formula} {v : SequentVertex} (hl : LiteralAt C w ℓ L v)
    {w' : Term signature} (pw : PlainTerm w') (mw : tests L v (oneRay (!literalSign L) ℓ w')) :
    ∃ (G W : RawConstellation signature) (k p : Nat) (f : Nat → Nat), tests C w G ∧
      GenericSide G (formulaSites C w) (fun ℓ => !leafSign C w ℓ) ∧ tests C w W ∧
      VehicleSide W (formulaSites C w) (fun ℓ => !leafSign C w ℓ) ∧
      PayloadChange W G (fun ℓ => !leafSign C w ℓ) k p ℓ (Term.rename f w') := by
  have hp := hasLeafSigns_dual C w
  have hl' := literalAt_dual hl
  have mw' : interp L.dual v (oneRay (literalSign L.dual) ℓ w') := by
    rw [interp_dual, literalSign_dual_of_literalAt hl]; exact mw
  obtain ⟨W₀, G, k, p, f, hw, hr⟩ := exists_formulaWitness_literalAt C.dual w hp hl' w' pw mw'
  have I := interface_interp_of_hasLeafSigns C.dual w hp
  rw [← eq_literalSign_of_literalAt hp hl'] at hr
  obtain ⟨W, mW, vW, oW⟩ := I.payloadChange hw hr
  obtain ⟨mG, gG⟩ := I.generic hw
  rw [interp_dual] at mG mW
  rw [formulaSites_dual] at gG vW
  exact ⟨G, W, k, p, f, mG, gG, mW, vW, oW⟩

/-- **A formula's one-off test, beside generic tests of the other formulas, is one of the
placement**: a generic test `G` of a formula `C` of `Θ` and a payload change `W` of it at a site `ℓ`
of `C`, with the test signs of `C`, give a generic test of `Θ` and a payload change of it at `ℓ`,
with the same payload, with the test signs of `Θ`. Any payload: the induction of
`exists_payloadChange_placedTests`, with the formula's one-off test as an input. -/
theorem exists_payloadChange_placedTests_of_tests : ∀ (Θ : Placement), PlacedApart Θ →
    ∀ {C : Formula} {w : SequentVertex}, (C, w) ∈ Θ → ∀ {G W : RawConstellation signature}
    {k p : Nat} {ℓ : StableSite} {m : Term signature}, formulaSites C w ℓ → tests C w G →
    GenericSide G (formulaSites C w) (fun ℓ => !leafSign C w ℓ) → tests C w W →
    VehicleSide W (formulaSites C w) (fun ℓ => !leafSign C w ℓ) →
    PayloadChange W G (fun ℓ => !leafSign C w ℓ) k p ℓ m →
    ∃ (G' W' : RawConstellation signature) (k' p' : Nat), placedTests Θ G' ∧
      GenericSide G' (placedSites Θ) (fun ℓ => !placedSign Θ ℓ) ∧ placedTests Θ W' ∧
      VehicleSide W' (placedSites Θ) (fun ℓ => !placedSign Θ ℓ) ∧
      PayloadChange W' G' (fun ℓ => !placedSign Θ ℓ) k' p' ℓ m
  | [], _, _, _, hc, _, _, _, _, _, _, _, _, _, _, _, _ => by cases hc
  | (C', w') :: Θ, h, C, w, hc, G, W, k, p, ℓ, m, hℓ, mG, gG, mW, vW, oW => by
      obtain ⟨g', -, -⟩ := placedAdaptedTest_sides (fun _ => false) Θ h.tail
      have apart : ∀ ℓ, formulaSites C' w' ℓ → placedSites Θ ℓ → False :=
        fun ℓ h₁ h₂ => formulaSites_apart_placed h.head ℓ h₁ h₂
      have s₁ : ∀ ℓ, formulaSites C' w' ℓ → (!leafSign C' w' ℓ) = !placedSign ((C', w') :: Θ) ℓ :=
        fun ℓ hℓ => by rw [placedSign_eq_leafSign h List.mem_cons_self hℓ]
      have s' : ∀ ℓ, placedSites Θ ℓ → (!placedSign Θ ℓ) = !placedSign ((C', w') :: Θ) ℓ :=
        fun ℓ hℓ => by rw [placedSign_cons_of_placedSites h hℓ]
      rcases List.mem_cons.mp hc with e | hc
      · cases e
        refine ⟨G.disjointUnion (placedAdaptedTest (fun _ => false) Θ),
          W.disjointUnion (placedAdaptedTest (fun _ => false) Θ), 2 * k, p,
          ⟨_, _, mG, placedAdaptedTest_mem_placedTests _ Θ, rfl⟩, ?_,
          ⟨_, _, mW, placedAdaptedTest_mem_placedTests _ Θ, rfl⟩, ?_, ?_⟩
        · rw [placedSites_cons]
          exact (gG.congr s₁).union (g'.congr s') apart
        · rw [placedSites_cons]
          exact (vW.congr s₁).union (g'.vehicleSide.congr s') apart
        · exact oW.union_left.congr (s₁ ℓ hℓ)
      · obtain ⟨G₁, W₁, k₁, p₁, mG₁, gG₁, mW₁, vW₁, oW₁⟩ :=
          exists_payloadChange_placedTests_of_tests Θ h.tail hc hℓ mG gG mW vW oW
        have hv : placedSites Θ ℓ := ⟨(C, w), hc, hℓ⟩
        have gC' : GenericSide (adaptedTest (fun _ => false) C' w') (formulaSites C' w')
            (fun ℓ => !leafSign C' w' ℓ) := by
          have := ((interface_interp_of_hasLeafSigns C'.dual w' (hasLeafSigns_dual C' w')).generic
            (formulaWitness_adaptedTest (fun _ => false) C' w')).2
          rwa [formulaSites_dual] at this
        refine ⟨(adaptedTest (fun _ => false) C' w').disjointUnion G₁,
          (adaptedTest (fun _ => false) C' w').disjointUnion W₁, 2 * k₁ + 1, p₁,
          ⟨_, _, adaptedTest_mem_tests _ C' w', mG₁, rfl⟩, ?_,
          ⟨_, _, adaptedTest_mem_tests _ C' w', mW₁, rfl⟩, ?_, ?_⟩
        · rw [placedSites_cons]
          exact (gC'.congr s₁).union (gG₁.congr s') apart
        · rw [placedSites_cons]
          exact (gC'.vehicleSide.congr s₁).union (vW₁.congr s') apart
        · exact oW₁.union_right.congr (s' ℓ hv)

/-- **One-off tests of a placement with a plain payload**: at a leaf `ℓ` of a formula `C` of `Θ`
with the literal `L` at `v`, every plain payload `w'` that `L` admits for tests is carried, renamed
by some `f`, by a payload change `W` of a generic test `G` of `Θ`, both tests of `Θ`. -/
theorem exists_payloadChange_placedTests_of_literalAt {Θ : Placement} (hΘ : PlacedApart Θ)
    {C : Formula} {w : SequentVertex} (hc : (C, w) ∈ Θ) {ℓ : StableSite} {L : Formula}
    {v : SequentVertex} (hl : LiteralAt C w ℓ L v) {w' : Term signature} (pw : PlainTerm w')
    (mw : tests L v (oneRay (!literalSign L) ℓ w')) :
    ∃ (G W : RawConstellation signature) (k p : Nat) (f : Nat → Nat), placedTests Θ G ∧
      GenericSide G (placedSites Θ) (fun ℓ => !placedSign Θ ℓ) ∧ placedTests Θ W ∧
      VehicleSide W (placedSites Θ) (fun ℓ => !placedSign Θ ℓ) ∧
      PayloadChange W G (fun ℓ => !placedSign Θ ℓ) k p ℓ (Term.rename f w') := by
  obtain ⟨G, W, k, p, f, mG, gG, mW, vW, oW⟩ :=
    exists_payloadChange_tests_of_literalAt C w hl pw mw
  obtain ⟨G', W', k', p', mG', gG', mW', vW', oW'⟩ :=
    exists_payloadChange_placedTests_of_tests Θ hΘ hc (formulaSites_of_literalAt hl) mG gG mW vW oW
  exact ⟨G', W', k', p', f, mG', gG', mW', vW', oW'⟩

end OneOff

/-! ## Forcing: the member-sign ray at a leaf unifies with every admitted test payload -/

section Forcing

/-- **Forcing at a leaf, for a member** ((A4*)). For a member `Φ` of `placed Θ`, `Θ` apart, and a
leaf `ℓ` of a formula `C` of `Θ` with the literal `L` at `v`, the ray of `Φ` at `ℓ` of the member
sign `placedSign Θ ℓ` unifies with every plain payload `w'` that `L` admits for tests. The placement
form of `unifiable_of_literalAt`, which is about a formula's tests, with the member in the place of
the test. -/
theorem placed_unifiable_of_literalAt {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ : RawConstellation signature} (h : placed Θ Φ) {C : Formula} {w : SequentVertex}
    (hc : (C, w) ∈ Θ) {ℓ : StableSite} {L : Formula} {v : SequentVertex}
    (hl : LiteralAt C w ℓ L v) {w' : Term signature} (pw : PlainTerm w')
    (mw : tests L v (oneRay (!literalSign L) ℓ w')) {k p : Nat} {s : Term signature}
    (hs : Φ.rayRef k p = some (siteRay (placedSign Θ ℓ) ℓ s)) : Unifiable w' s := by
  obtain ⟨G, W, k₀, p₀, f, mG, gG, mW, vW, oW⟩ :=
    exists_payloadChange_placedTests_of_literalAt hΘ hc hl pw mw
  have ht : Φ.rayRef k p = some (siteRay (!(fun ℓ => !placedSign Θ ℓ) ℓ) ℓ s) := by
    simp only [Bool.not_not]; exact hs
  exact unifiable_of_rename
    (unifiable_of_payloadChange gG (placed_testSide hΘ h) (h.2 _ mG) vW oW (h.2 _ mW) ht)

/-- **The site of a leaf is the address of its literal's vertex.** -/
theorem eq_address_of_literalAt : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite}
    {L : Formula} {v : SequentVertex}, LiteralAt C w ℓ L v → ℓ = .address v
  | .atom _, _, _, _, _, ⟨_, hv, hℓ⟩ => hv ▸ hℓ
  | .negAtom _, _, _, _, _, ⟨_, hv, hℓ⟩ => hv ▸ hℓ
  | .tensor _ _, _, _, _, _, h => h.elim eq_address_of_literalAt eq_address_of_literalAt
  | .par _ _, _, _, _, _, h => h.elim eq_address_of_literalAt eq_address_of_literalAt

/-- **Forcing at a leaf of `Xᵢ^⊥`, at the generator's payload**: the negative ray of a member there
unifies with `i·Y`, which `Xᵢ^⊥` admits for tests (the generator `[+ℓ(i·Y)]`). -/
theorem placed_unifiable_index_negAtom {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ : RawConstellation signature} (h : placed Θ Φ) {C : Formula} {w : SequentVertex}
    (hc : (C, w) ∈ Θ) {ℓ : StableSite} {i : Nat} {v : SequentVertex}
    (hl : LiteralAt C w ℓ (.negAtom i) v) {k p : Nat} {s : Term signature}
    (hs : Φ.rayRef k p = some (siteRay false ℓ s)) : Unifiable (dot (indexTerm i) X) s := by
  have hσ : placedSign Θ ℓ = literalSign (.negAtom i) :=
    placedSign_eq_literalSign hΘ ⟨_, hc, _, hl⟩
  refine placed_unifiable_of_literalAt hΘ h hc hl (plainTerm_indexX i) ?_ (by rw [hσ]; exact hs)
  rw [eq_address_of_literalAt hl,
    show tests (.negAtom i) v = interp (.atom i) v from tests_dual (.atom i) v]
  exact generators_mem _ (.inr rfl)

end Forcing

/-! ## Right-sign pairs unify -/

section RightSign

/-- **Every ray of a test of a placement is a ray of a test of one of its formulas**, with the same
position in its star. -/
theorem exists_tests_of_placedTests_rayRef : ∀ (Θ : Placement) {T : RawConstellation signature},
    placedTests Θ T → ∀ {k p : Nat} {x : Term signature}, T.rayRef k p = some x →
      ∃ (C : Formula) (w : SequentVertex) (T₁ : RawConstellation signature) (k₁ : Nat),
        (C, w) ∈ Θ ∧ tests C w T₁ ∧ T₁.rayRef k₁ p = some x
  | [], _, rfl, _, _, _, hx => by simp [rayRef_emptySide] at hx
  | (C, w) :: Θ, _, ⟨T₁, T', hT₁, hT', rfl⟩, k, p, x, hx => by
      rw [RawConstellation.rayRef_disjointUnion] at hx
      split at hx
      · exact ⟨C, w, T₁, k / 2, List.mem_cons_self, hT₁, hx⟩
      · obtain ⟨C', w', T₂, k₂, hc, hT₂, hx'⟩ := exists_tests_of_placedTests_rayRef Θ hT' hx
        exact ⟨C', w', T₂, k₂, List.mem_cons_of_mem _ hc, hT₂, hx'⟩

/-- **Right-sign pairs unify** ((A4)). For a member `Φ` of `placed Θ`, `Θ` apart, and a test `T` of
the placement, at a site `ℓ`, `T`'s ray of the test sign `!placedSign Θ ℓ` and `Φ`'s ray of the
member sign `placedSign Θ ℓ` unify. The placement form of `unifiable_rightSign_pair`. -/
theorem placed_unifiable_rightSign_pair {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ T : RawConstellation signature} (h : placed Θ Φ) (hT : placedTests Θ T)
    {ℓ : StableSite} {k p k' p' : Nat} {t s : Term signature}
    (ht : T.rayRef k p = some (siteRay (!placedSign Θ ℓ) ℓ t))
    (hs : Φ.rayRef k' p' = some (siteRay (placedSign Θ ℓ) ℓ s)) : Unifiable t s := by
  obtain ⟨C, w, T₁, k₁, hc, hT₁, ht₁⟩ := exists_tests_of_placedTests_rayRef Θ hT ht
  have hℓ : formulaSites C w ℓ := (hT₁.1.2.rayRef_siteRay ht₁).2
  obtain ⟨L, v, hl⟩ := exists_literalAt C w ℓ hℓ
  have hσL : placedSign Θ ℓ = literalSign L := placedSign_eq_literalSign hΘ ⟨_, hc, _, hl⟩
  have ht₁' : T₁.rayRef k₁ p = some (siteRay (!leafSign C w ℓ) ℓ t) := by
    rw [← placedSign_eq_leafSign hΘ hc hℓ]; exact ht₁
  have pt : PlainTerm t := (hT₁.1.2.rayRef_siteRay ht₁).1
  have ps : PlainTerm s := (h.1.2.rayRef_siteRay hs).1
  have hℓv := eq_address_of_literalAt hl
  rcases atom_or_negAtom_of_literalAt hl with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · -- a leaf of `Xⱼ`: the test's payload is a test payload of `Xⱼ`, then forcing for the member
    have hti : Unifiable (dot (indexTerm j) X) t :=
      unifiable_of_literalAt C w hT₁ hl (plainTerm_indexX j)
        (show basis j (.address v) (oneRay true ℓ (dot (indexTerm j) X)) by
          rw [hℓv]; exact generators_mem _ (.inr rfl)) ht₁'
    exact placed_unifiable_of_literalAt hΘ h hc hl pt
      (show tests (.atom j) v (oneRay false ℓ t) by rw [hℓv]; exact oneRay_test pt hti.symm) hs
  · -- a leaf of `Xⱼ^⊥`: forcing types the member's payload, then forcing for the test
    have hsi : Unifiable (dot (indexTerm j) X) s :=
      placed_unifiable_index_negAtom hΘ h hc hl (by rw [hσL] at hs; exact hs)
    exact (unifiable_of_literalAt C w hT₁ hl ps
      (show interp (.negAtom j) v (oneRay false ℓ s) by
        rw [hℓv]; exact oneRay_test ps hsi.symm) ht₁').symm

end RightSign

/-! ## The links of a member and a test -/

section Links

/-- **The links of a member and a test.** Every link of `Φ ⊎ T` joins `Φ`'s ray of the member sign
and `T`'s ray of the test sign at one site, `Φ`'s end at an even reference, `T`'s at an odd one
(`designated_links`). The placement form of `member_test_links`. -/
theorem placed_test_links {Θ : Placement} (hΘ : PlacedApart Θ) {Φ T : RawConstellation signature}
    (h : placed Θ Φ) (hT : placedTests Θ T) {a b : Nat × Nat}
    (hl : (Φ.disjointUnion T).LinkedRefs selectStable a b) :
    ∃ ℓ k p k' p' t t', Φ.rayRef k p = some (siteRay (placedSign Θ ℓ) ℓ t) ∧
      T.rayRef k' p' = some (siteRay (!placedSign Θ ℓ) ℓ t') ∧
        ((a = (2 * k, p) ∧ b = (2 * k' + 1, p')) ∨ (a = (2 * k' + 1, p') ∧ b = (2 * k, p))) := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  exact designated_links (placed_testSide hΘ h) (placedTests_facts Θ hΘ hN hT).1
    (fun ht hs => placed_no_wrongSign_pair hΘ h hT ht hs) hl

/-- **A member and a test make a site-matched union**: for every `N` bounding the keys of the
placement's sites, `Φ ⊎ T` is site-matched, for the member signs on `Φ` and the test signs on `T`.
Its pairs unify (`placed_unifiable_rightSign_pair`). The placement form of
`member_test_siteMatched`. -/
theorem placed_test_siteMatched {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ T : RawConstellation signature} (h : placed Θ Φ) (hT : placedTests Θ T) {N : Nat}
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) :
    SiteMatched Φ T (placedSign Θ) (fun ℓ => !placedSign Θ ℓ) N where
  uniqueA := ⟨fun h₁ h₂ => placed_memberSign_unique hΘ h h₁ h₂⟩
  uniqueB := ⟨(placedTests_facts Θ hΘ hN hT).1.uniq⟩
  links := fun hl => placed_test_links hΘ h hT hl
  dual := fun {_ _ _ _ _ _ _} hs ht =>
    dual_siteRay_not_right (h.1.2.rayRef_siteRay hs).1
      ((placedTests_located Θ hT).rayRef_siteRay ht).1
      (placed_unifiable_rightSign_pair hΘ h hT ht hs).symm
  keyA := fun ⟨_, _, h'⟩ => hN _ (h.1.2.rayRef_siteRay h').2
  keyB := fun ⟨_, _, h'⟩ => hN _ ((placedTests_located Θ hT).rayRef_siteRay h').2

end Links

end TranscendentalSyntax.MLL.LocalisedStellar
