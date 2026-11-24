import Experiments.LocalisedStellar.StarPartitions
import Experiments.LocalisedStellar.Representation
import TranscendentalSyntax.DerivationPartitions

/-!
# The localised stellar model: cut-free soundness

Soundness of the localised stellar model ((V0) in #58, C3) for cut-free MLL. Like the rest of the
model, this is an experimental alternative in the blueprint's sense (role X); (c) stays the
established reconstruction in the main library.

**What it proves.**
- Every MIX-free derivation's polarised vehicle is a member of `⟦⊢ Γ⟧ᵒ` at its root placement
  (`oneVehicle_mem_sequent`): it lies in `𝒰ᵒ` at the leaf sites of `⊢ Γ`, and it has exactly one
  correct saturated class with every test of `⊢ Γ`.
- For a linking `L` of a nonempty `⊢ Γ` that is `IsLinking`, `JoinsDual` and `CorrectMLL`, the
  canonical vehicle `vehicle Γ L` is a member (`vehicle_mem_sequent`), through the library's MLL
  sequentialisation (`exists_mixFree_derivation_of_correctMLL`).
- This is soundness for the model's restricted, localised reconstruction under H1–H4, not
  ES2022's Thm 6.7 or Thm 6.12 as printed.

**The proof**, for a test `T` of `⊢ Γ` and the vehicle `V` of a MIX-free derivation.
- *The frame.* `V ⊎ T` is a site-matched union (`SiteMatched`, `VehicleSide.siteMatched`): `V` is
  a vehicle side at the leaf sites of `⊢ Γ` with their leaf signs (`oneVehicle_vehicleSide`: each
  link joins a leaf of `Xᵢ` to a leaf of `Xᵢ^⊥`, and the linking's ends are distinct), `T` is a
  test side there (`placedTests_facts`, one formula at a time, the formulas' sites apart), and
  every vehicle payload is the variable `X` (`oneVehicle_payload_X`), which unifies with every
  payload.
- *The partition half.* The star partition of `V` is the axiom partition of the linking
  (`starPartition_oneVehicle`), and that of `T` a test partition of the placement
  (`placedTests_facts`: a partition in `W(Cᵢ)^⊥` for each formula, by
  `tests_starPartition_orth`). The main library's partition theorem for MIX-free derivations
  (`SitePartition.linking_tree`) makes them a tree, so `V ⊎ T` is acyclic and every star reaches
  every star (`SiteMatched.dependencyAcyclic`, `SiteMatched.linkReach`, every star holding a
  site: `oneVehicle_holdsSite`, `tests_holdsSite`).
- *The payload half.* With the positive rays as inputs (`PositiveRef`) and, as admissible values
  at a leaf of `Xᵢ` or `Xᵢ^⊥`, the ground plain `i·g` (`AdmissibleValue`): every link joins an
  input to an output (`positiveRef_iff_of_linkedRefs`) at one site
  (`admissibleValue_of_linkedRefs`); a wire passes on the value it receives (`wire_free`); and a
  test star is free at its inputs (`testStar_free`, from each formula's `tests_free_ground`
  through `placedTests_free`). So one substitution per star solves the links (the library's
  `RawConstellation.exists_linksSolvedBySubstitutions_of_oriented`), and the solved tree has
  exactly one correct saturated class (`singleClass_of_solvedTreeBySubstitutions`,
  `orthogonal_oneVehicle`).

**The key bound.** `placedTests_facts` keeps `ℓ.key < N` explicit, for an `N` bounding the keys of
the placement's sites: its test partition is one for the incidence constellations below `N`, which
lose links below the keys (`PartitionOrthogonalityExamples.double_tree_below_keys`, in
`Calibration`, which the model's modules do not import). `orthogonal_oneVehicle` takes `N` from
`SitePartition.placed_keys_bounded`, built on `SitePartition.keys_bounded`, so neither it nor
soundness has `N` in its statement.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: correct saturated classes of the library's ray-injective execution: one class from
  a tree solved by one substitution per star, the substitutions from an orientation of the links.
- Item 2 [H4]: site rays and their links (`dual_located`), through the frames of
  `LocalisedStellar.TestFrames`.
- Item 4 [H3, H4] and item 5 [H3]: the universe `𝒰ᵒ` at the sequent's sites, and orthogonality.
- Items 6–8 [H1, H2]: relative negation, the basis and the interpretation of every formula,
  through the tests of each formula and the interfaces of `LocalisedStellar.FormulaInterfaces`;
  relocation is not used.
- Item 9: the n-ary interpretation of sequents (`sequent`, `placedTests`).
- Item 10: the polarised vehicles of derivations (`Derivation.oneVehicle`) and the canonical
  vehicle of a linking (`vehicle`, through `oneVehicle_vehicle`).
Item 3 (the selection) is not used: the statements are for the site colours.

**Changes from the research proofs.** The statements are those of the probe, under new names, with
two changes of form.
- A ground term is the library's structural `Term.Ground`, not the probe's
  `Ground g := ∀ θ, Term.subst θ g = g` (as in `LocalisedStellar.TestFrames`). The two agree on
  every term of the model's signature (`ground_iff_forall_subst_eq`), so `AdmissibleValue`, and
  through it `admissibleValue_of_linkedRefs`, `wire_free` and `testStar_free`, and the two
  statements that mention ground terms themselves (`ground_dot_right`, `placedTests_free`) change
  form, not content.
- The proof-net corollary is stated for #367's canonical vehicle `vehicle Γ L`, where the probe
  writes its definition, `oneLinkingVehicle (orient Γ L)`: equal by definition.
The other changes are in proofs only:
- the probe's lemmas on the rays and stars of a union give way to the library's
  (`RawConstellation.rayRef_disjointUnion`, `RawConstellation.disjointUnion_even` and
  `disjointUnion_odd`, `ProofStructure.rayRef_even`, `rayRef_odd`), and its bound on the support
  of a union to `ProofStructure.supportBelow_disjointUnion`;
- the probe's union of two members of the universe at apart sites is #367's `Universe.union`, with
  its arguments in another order;
- one class on a solved tree comes from the library (`singleClass_of_solvedTreeBySubstitutions`,
  with `RawConstellation.SingleClass.finiteClasses`), not from the probe's `tree_singleClass`;
- the probe's oriented solving and its partition theorem for sequents are the main library's,
  under its names (`RawConstellation.exists_linksSolvedBySubstitutions_of_oriented`,
  `SitePartition.linking_tree`), and its invariance of membership under presentation is #367's
  `sequent_of_equiv`.

**Scope.** Cut-free, MIX-free MLL without units, soundness only, in the localised, restricted
reconstruction of `LocalisedStellar.Core`, under the hypotheses H1–H4 that its header states with
their support: counting classes, on the library's ray-injective execution, #292's linear base and
stable sites. Not ES2022 as printed (not its Thm 6.7, Thm 6.12, Def 6.13 or Thm 6.14), and no
equivalence with ES2022's semantics is claimed. Membership is not provability: `∅` is a member of
`⟦⊢ Xᵢ^⊥⟧ᵒ` (`LocalisedStellarExamples.empty_mem_sequent_negAtom`).

**Not here.** Identity, a corollary (`LocalisedStellar.Identity`); the probe's instances at two
derivations (`LocalisedStellar.SoundnessExamples`); cut, whose execution is the main library's
`PolarisedCutExecution` and whose semantic corollaries, by this module's theorem, are in
`LocalisedStellar.Cut` (`cut_mem_sequent`, `cut_mem_sequent_nets`); completeness for polarised
linkings, which with `vehicle_mem_sequent` makes membership an equivalence
(`LocalisedStellar.Completeness`); its balanced form, and its counterexample on unbalanced sequents
(`LocalisedStellar.BalancedCompleteness`). Statements of the research probe
`Probe/V0SequentSoundness.lean` (its sections B–F and `correctMLL_osequent`; branch
`research/c3-v0-completeness`, unchanged), under the names here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (TestFamily)

/-! ## The tests of a placement -/

section Tests

/-- **The star partition of `∅`** is the empty partition. -/
theorem starPartition_empty (s : StableSite → Bool) :
    starPartition (emptyConstellation signature) s = SitePartition.empty :=
  funext fun _ => funext fun _ => propext
    ⟨fun ⟨_, ⟨_, _, h⟩, _⟩ => by simp [rayRef_emptySide] at h, False.elim⟩

/-- **A test of a placement is located at its sites.** -/
theorem placedTests_located : ∀ (Θ : Placement) {T : RawConstellation signature},
    placedTests Θ T → Located (placedSites Θ) T
  | [], _, rfl => fun _ _ _ h => by simp [rayRef_emptySide] at h
  | (C, w) :: Θ, _, ⟨T₁, T', hT₁, hT', rfl⟩ => fun n p x hx => by
      rw [RawConstellation.rayRef_disjointUnion] at hx
      split at hx
      · exact (hT₁.1.2 _ _ _ hx).mono fun ℓ h => ⟨(C, w), List.mem_cons_self, h⟩
      · exact (placedTests_located Θ hT' _ _ _ hx).mono
          (placedSites_mono fun _ hc => List.mem_cons_of_mem _ hc)

/-- **The tests of a placement**: a test `T` of `⊢ Θ`, a pre-tensor of one test of each formula,
is a test side at the placement's sites with its leaf signs (`TestSide`, from each formula's by
`Interface.test_facts`, the formulas' sites apart); it is in `𝒰ᵒ`; the star partition of its
rays of the test sign is a test partition of the placement (`TestFamily`: each formula's in
`W(C)^⊥` by `tests_starPartition_orth`, with `starPartition_disjointUnion`), for every `N`
bounding the keys of the placement's sites (below them the incidence constellation loses links:
`PartitionOrthogonalityExamples.double_tree_below_keys`, in `Calibration`); and each of its stars
holds a ray of the test sign (`tests_holdsSite`). -/
theorem placedTests_facts {N : Nat} : ∀ (Θ : Placement) {T : RawConstellation signature},
    PlacedApart Θ → (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) → placedTests Θ T →
      TestSide T (placedSites Θ) (placedSign Θ) ∧ Universe (placedSites Θ) T ∧
        TestFamily N Θ (starPartition T fun ℓ => !placedSign Θ ℓ) ∧
        ∀ k, (T k).isSome → ∃ ℓ, HoldsSite T (fun ℓ => !placedSign Θ ℓ) k ℓ
  | [], _, _, _, rfl => by
      refine ⟨testSide_emptySide, empty_universe _, starPartition_empty _, fun k hk => ?_⟩
      simp [emptyConstellation] at hk
  | (C, w) :: Θ, _, h, hN, ⟨T₁, T', hT₁, hT', rfl⟩ => by
      obtain ⟨pT', uT', fT', sT'⟩ :=
        placedTests_facts Θ h.tail (fun ℓ hℓ => hN ℓ (placedSites_mono
          (fun _ hc => List.mem_cons_of_mem _ hc) ℓ hℓ)) hT'
      have hσ : HasLeafSigns (leafSign C w) C w := hasLeafSigns_of_agree _ C w fun _ _ => rfl
      have pT₁ : TestSide T₁ (formulaSites C w) (leafSign C w) :=
        ((interface_interp C w).test_facts hT₁).1
      have apart : ∀ ℓ, formulaSites C w ℓ → placedSites Θ ℓ → False :=
        fun ℓ h₁ h₂ => formulaSites_apart_placed h.head ℓ h₁ h₂
      have s₁ : ∀ ℓ, formulaSites C w ℓ → placedSign ((C, w) :: Θ) ℓ = leafSign C w ℓ :=
        fun _ hℓ => placedSign_eq_leafSign h List.mem_cons_self hℓ
      have s' : ∀ ℓ, placedSites Θ ℓ → placedSign ((C, w) :: Θ) ℓ = placedSign Θ ℓ :=
        fun _ hℓ => placedSign_cons_of_placedSites h hℓ
      have hNC : ∀ ℓ, formulaSites C w ℓ → ℓ.key < N :=
        fun ℓ hℓ => hN ℓ ⟨(C, w), List.mem_cons_self, hℓ⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact TestSide.union (pT₁.congr s₁) (pT'.congr s') apart
          fun ℓ hℓ => by rw [placedSites_cons]; exact hℓ
      · rw [placedSites_cons]
        exact Universe.union apart hT₁.1 uT'
      · rw [starPartition_disjointUnion,
          starPartition_congr pT₁.loc (s := fun ℓ => !placedSign ((C, w) :: Θ) ℓ)
            (s' := fun ℓ => !leafSign C w ℓ) (fun ℓ hℓ => congrArg (!·) (s₁ ℓ hℓ)),
          starPartition_congr pT'.loc (s := fun ℓ => !placedSign ((C, w) :: Θ) ℓ)
            (s' := fun ℓ => !placedSign Θ ℓ) (fun ℓ hℓ => congrArg (!·) (s' ℓ hℓ))]
        exact ⟨_, _, isPart_starPartition ⟨pT₁.uniq⟩, fun ℓ hℓ => pT₁.loc.mem_of_starPartition hℓ,
          tests_starPartition_orth hσ hNC hT₁, fT', rfl⟩
      · intro k hk
        by_cases e : k % 2 = 0
        · have hk₁ : (T₁ (k / 2)).isSome := by
            rw [show k = 2 * (k / 2) by omega, RawConstellation.disjointUnion_even] at hk
            exact hk
          obtain ⟨ℓ, p, t, ht⟩ := tests_holdsSite hσ hT₁ hk₁
          refine ⟨ℓ, p, t, ?_⟩
          rw [show k = 2 * (k / 2) by omega]
          apply ProofStructure.rayRef_even
          show _ = some (siteRay (!placedSign _ ℓ) ℓ t)
          rw [s₁ ℓ (pT₁.loc.rayRef_siteRay ht).2]
          exact ht
        · have hk' : (T' (k / 2)).isSome := by
            rw [show k = 2 * (k / 2) + 1 by omega, RawConstellation.disjointUnion_odd] at hk
            exact hk
          obtain ⟨ℓ, p, t, ht⟩ := sT' _ hk'
          refine ⟨ℓ, p, t, ?_⟩
          rw [show k = 2 * (k / 2) + 1 by omega]
          apply rayRef_odd
          show _ = some (siteRay (!placedSign _ ℓ) ℓ t)
          rw [s' ℓ (pT'.loc.rayRef_siteRay ht).2]
          exact ht

end Tests

/-! ## The polarised vehicle -/

section Vehicle

theorem rayRef_oneLinkingVehicle (L : List (SequentVertex × SequentVertex)) (k p : Nat) :
    (oneLinkingVehicle L).rayRef k p = (L[k]?).bind fun e =>
      if p = 0 then some (siteRay true (.address e.1) X)
      else if p = 1 then some (siteRay false (.address e.2) X) else none := by
  unfold RawConstellation.rayRef oneLinkingVehicle RawConstellation.ofList
  rw [List.getElem?_map]
  cases L[k]? with
  | none => rfl
  | some e =>
    simp only [Option.map_some, Option.bind_some, oneLinkStar, binaryStar]
    rcases Nat.lt_or_ge p 2 with hp | hp
    · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> rfl
    · simp [show ¬ p < 2 by omega, show p ≠ 0 by omega, show p ≠ 1 by omega]

/-- **The rays of the polarised vehicle**: at star `k`, `+s_u(X)` at `0` and `−s_v(X)` at `1`, for
the `k`-th link `(u, v)`. -/
theorem oneLinkingVehicle_rayRef {L : List (SequentVertex × SequentVertex)} {k p : Nat}
    {x : Term signature} (h : (oneLinkingVehicle L).rayRef k p = some x) :
    ∃ hk : k < L.length, (p = 0 ∧ x = siteRay true (.address L[k].1) X) ∨
      (p = 1 ∧ x = siteRay false (.address L[k].2) X) := by
  rw [rayRef_oneLinkingVehicle] at h
  rcases Nat.lt_or_ge k L.length with hk | hk
  · rw [List.getElem?_eq_getElem hk] at h
    simp only [Option.bind_some] at h
    refine ⟨hk, ?_⟩
    by_cases p0 : p = 0
    · simp only [p0, ↓reduceIte, Option.some.injEq] at h
      exact .inl ⟨p0, h.symm⟩
    · by_cases p1 : p = 1
      · simp only [p0, ↓reduceIte] at h
        simp only [p1, ↓reduceIte, Option.some.injEq] at h
        exact .inr ⟨p1, h.symm⟩
      · simp only [p0, p1, ↓reduceIte] at h; cases h
  · rw [List.getElem?_eq_none hk] at h; cases h

theorem rayRef_oneLinkingVehicle_zero (L : List (SequentVertex × SequentVertex)) {k : Nat}
    (hk : k < L.length) :
    (oneLinkingVehicle L).rayRef k 0 = some (siteRay true (.address L[k].1) X) := by
  rw [rayRef_oneLinkingVehicle, List.getElem?_eq_getElem hk]; rfl

theorem rayRef_oneLinkingVehicle_one (L : List (SequentVertex × SequentVertex)) {k : Nat}
    (hk : k < L.length) :
    (oneLinkingVehicle L).rayRef k 1 = some (siteRay false (.address L[k].2) X) := by
  rw [rayRef_oneLinkingVehicle, List.getElem?_eq_getElem hk]; rfl

variable {Γ : List Formula}

/-- **The vehicle is a vehicle side** at the leaf sites of `⊢ Γ`, with the leaf signs: each link
joins a positive leaf to a negative one (`Derivation.linking_literals`), and the linking's ends are
distinct (`Derivation.linking_ends_nodup`). -/
theorem oneVehicle_vehicleSide (d : Derivation Γ) :
    VehicleSide d.oneVehicle (placedSites (rootPlacement Γ 0))
      (placedSign (rootPlacement Γ 0)) := by
  have hΘ := rootPlacement_apart Γ 0
  have hnd := d.linking_ends_nodup
  refine ⟨fun {k p x} hx => ?_, fun {ℓ k p k' p' w w'} hx hx' => ?_⟩
  · obtain ⟨hk, H⟩ := oneLinkingVehicle_rayRef hx
    obtain ⟨i, h₁, h₂⟩ := d.linking_literals hk
    rcases H with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨_, X, placedSites_of_placedLiteral h₁, plainTerm_X,
        by rw [placedSign_eq_literalSign hΘ h₁]; rfl⟩
    · exact ⟨_, X, placedSites_of_placedLiteral h₂, plainTerm_X,
        by rw [placedSign_eq_literalSign hΘ h₂]; rfl⟩
  · obtain ⟨hk, H⟩ := oneLinkingVehicle_rayRef hx
    obtain ⟨hk', H'⟩ := oneLinkingVehicle_rayRef hx'
    have e₁ : (p = 0 ∧ ℓ = .address d.linking[k].1) ∨ (p = 1 ∧ ℓ = .address d.linking[k].2) :=
      H.imp (fun ⟨a, b⟩ => ⟨a, (siteRay_inj b).2.1⟩) (fun ⟨a, b⟩ => ⟨a, (siteRay_inj b).2.1⟩)
    have e₂ : (p' = 0 ∧ ℓ = .address d.linking[k'].1) ∨ (p' = 1 ∧ ℓ = .address d.linking[k'].2) :=
      H'.imp (fun ⟨a, b⟩ => ⟨a, (siteRay_inj b).2.1⟩) (fun ⟨a, b⟩ => ⟨a, (siteRay_inj b).2.1⟩)
    have key : ∀ {a a' : SequentVertex}, ℓ = .address a → ℓ = .address a' → a = a' :=
      fun h h' => StableSite.address.inj (h.symm.trans h')
    obtain rfl : k = k' := by
      rcases e₁ with ⟨-, h₁⟩ | ⟨-, h₁⟩ <;> rcases e₂ with ⟨-, h₂⟩ | ⟨-, h₂⟩
      · exact ProofLikeStructure.ends_unique _ hnd k k' hk hk' (.inl rfl) (.inl (key h₁ h₂))
      · exact ProofLikeStructure.ends_unique _ hnd k k' hk hk' (.inl rfl) (.inr (key h₁ h₂))
      · exact ProofLikeStructure.ends_unique _ hnd k k' hk hk' (.inr rfl) (.inl (key h₁ h₂))
      · exact ProofLikeStructure.ends_unique _ hnd k k' hk hk' (.inr rfl) (.inr (key h₁ h₂))
    have hne := ProofLikeStructure.ne_of_nodup_ends _ hnd (List.getElem_mem hk)
    rcases e₁ with ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩ <;> rcases e₂ with ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩
    · rfl
    · exact absurd (key h₁ h₂) hne
    · exact absurd (key h₂ h₁) hne
    · rfl

theorem oneVehicle_holdsSite_iff (d : Derivation Γ) {k : Nat} {ℓ : StableSite} :
    HoldsSite d.oneVehicle (placedSign (rootPlacement Γ 0)) k ℓ ↔
      ∃ hk : k < d.linking.length, ℓ = .address d.linking[k].1 ∨ ℓ = .address d.linking[k].2 := by
  have hΘ := rootPlacement_apart Γ 0
  constructor
  · rintro ⟨p, t, h⟩
    obtain ⟨hk, H⟩ := oneLinkingVehicle_rayRef h
    exact ⟨hk, H.imp (fun ⟨_, b⟩ => (siteRay_inj b).2.1) (fun ⟨_, b⟩ => (siteRay_inj b).2.1)⟩
  · rintro ⟨hk, rfl | rfl⟩
    · obtain ⟨i, h₁, -⟩ := d.linking_literals hk
      refine ⟨0, X, ?_⟩
      rw [placedSign_eq_literalSign hΘ h₁]
      exact rayRef_oneLinkingVehicle_zero _ hk
    · obtain ⟨i, -, h₂⟩ := d.linking_literals hk
      refine ⟨1, X, ?_⟩
      rw [placedSign_eq_literalSign hΘ h₂]
      exact rayRef_oneLinkingVehicle_one _ hk

/-- **The vehicle's star partition is the axiom partition** of the linking. -/
theorem starPartition_oneVehicle (d : Derivation Γ) :
    starPartition d.oneVehicle (placedSign (rootPlacement Γ 0)) =
      SitePartition.linkPart d.linking :=
  funext fun x => funext fun y => propext
    ⟨fun ⟨_, hx, hy⟩ => by
      obtain ⟨hk, hx⟩ := (oneVehicle_holdsSite_iff d).mp hx
      obtain ⟨hk', hy⟩ := (oneVehicle_holdsSite_iff d).mp hy
      exact ⟨_, List.getElem_mem hk, hx, hy⟩,
    fun ⟨e, he, hx, hy⟩ => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
      exact ⟨k, (oneVehicle_holdsSite_iff d).mpr ⟨hk, hx⟩,
        (oneVehicle_holdsSite_iff d).mpr ⟨hk, hy⟩⟩⟩

/-- **Every star of the vehicle holds a site.** -/
theorem oneVehicle_holdsSite (d : Derivation Γ) :
    ∀ k, (d.oneVehicle k).isSome →
      ∃ ℓ, HoldsSite d.oneVehicle (placedSign (rootPlacement Γ 0)) k ℓ :=
  fun k hk => ⟨_, (oneVehicle_holdsSite_iff d).mpr
    ⟨(oneLinkingVehicle_isSome_iff _ k).mp hk, .inl rfl⟩⟩

/-- **Every vehicle payload is the variable `X`.** -/
theorem oneVehicle_payload_X (d : Derivation Γ) {k p : Nat} {x : Term signature}
    (h : d.oneVehicle.rayRef k p = some x) : ∃ b ℓ, x = siteRay b ℓ X :=
  let ⟨_, H⟩ := oneLinkingVehicle_rayRef h
  H.elim (fun ⟨_, e⟩ => ⟨_, _, e⟩) (fun ⟨_, e⟩ => ⟨_, _, e⟩)

end Vehicle

/-! ## The site-matched frame, and the orientation -/

section Frame

variable {V T : RawConstellation signature} {S : StableSite → Prop} {σ : StableSite → Bool}

/-- **The vehicle and a test make a site-matched union** (`SiteMatched`), with the member signs
on `V` and the test signs on `T`: the links are the vehicle's ray and the test's opposite ray at
one site (`frameLink_of_linkedRefs`), dual because the vehicle's payloads are variables. -/
theorem VehicleSide.siteMatched {N : Nat} (hV : VehicleSide V S σ)
    (hX : ∀ {k p : Nat} {x : Term signature}, V.rayRef k p = some x → ∃ b ℓ, x = siteRay b ℓ X)
    (hT : TestSide T S σ) (hN : ∀ ℓ, S ℓ → ℓ.key < N) :
    SiteMatched V T σ (fun ℓ => !σ ℓ) N where
  uniqueA := ⟨hV.uniq⟩
  uniqueB := ⟨hT.uniq⟩
  links := fun h => by
    rcases frameLink_of_linkedRefs hV hT h with ⟨ℓ, k, p, k', p', w, t, h1, h2, -, rfl, rfl⟩ |
      ⟨ℓ, k, p, k', p', w, t, h1, h2, -, rfl, rfl⟩
    · exact ⟨ℓ, k, p, k', p', w, t, h1, h2, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨ℓ, k, p, k', p', w, t, h1, h2, .inr ⟨rfl, rfl⟩⟩
  dual := fun {ℓ _ _ _ _ w t} hv ht => by
    obtain ⟨b, ℓ', e⟩ := hX hv
    obtain ⟨-, -, rfl⟩ := siteRay_inj e
    exact frame_dual hV hT hv ht (unifiable_X t)
  keyA := fun ⟨_, _, h⟩ => hN _ (hV.rayRef_siteRay h).2.1
  keyB := fun ⟨_, _, h⟩ => hN _ (hT.loc.rayRef_siteRay h).2

/-- **A linked ray of the test has the test sign.** -/
theorem testSign_of_hasPartner (hV : VehicleSide V S σ) (hT : TestSide T S σ) {j q : Nat}
    {x : Term signature} (hx : T.rayRef j q = some x)
    (hp : (frame V T).HasPartner selectStable (2 * j + 1, q)) :
    ∃ ℓ t, x = siteRay (!σ ℓ) ℓ t := by
  obtain ⟨b, hb⟩ := hp
  rcases frameLink_of_linkedRefs hV hT hb with ⟨ℓ, k, p, k', p', w, t, h1, h2, -, e1, -⟩ |
    ⟨ℓ, k, p, k', p', w, t, h1, h2, -, -, e2⟩
  · simp only [Prod.mk.injEq] at e1
    omega
  · simp only [Prod.mk.injEq] at e2
    obtain ⟨e, rfl⟩ := e2
    obtain rfl : j = k' := by omega
    rw [hx] at h2
    exact ⟨ℓ, t, Option.some.inj h2⟩

/-- **The inputs**: the positive rays. -/
def PositiveRef (Φ : RawConstellation signature) (a : Nat × Nat) : Prop :=
  ∃ ℓ t, Φ.rayRef a.1 a.2 = some (siteRay true ℓ t)

/-- **The admissible values at a reference** of a placement `Θ`: for a ray at a leaf of `Xᵢ` or
`Xᵢ^⊥`, its underlying term with a ground plain payload `i·g`. -/
def AdmissibleValue (Θ : Placement) (Φ : RawConstellation signature) (a : Nat × Nat)
    (u : Term signature) : Prop :=
  ∃ b ℓ t i g, Φ.rayRef a.1 a.2 = some (siteRay b ℓ t) ∧ PlacedAtom Θ ℓ i ∧ Term.Ground g ∧
    PlainTerm g ∧ u = .app (.plain ℓ.colour) (fun _ => dot (indexTerm i) g)

/-- **Every link joins an input to an output**: dual located rays have opposite signs. -/
theorem positiveRef_iff_of_linkedRefs {Φ : RawConstellation signature} (hl : Located S Φ)
    {a b : Nat × Nat} (h : Φ.LinkedRefs selectStable a b) :
    PositiveRef Φ a ↔ ¬ PositiveRef Φ b := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  obtain ⟨c, ℓ, t, s, -, -, -, -, rfl, rfl, -⟩ := dual_located (hl _ _ _ hx) (hl _ _ _ hy) hd
  constructor
  · rintro ⟨ℓ₁, t₁, h₁⟩ ⟨ℓ₂, t₂, h₂⟩
    have e₁ := (siteRay_inj (Option.some.inj (hx.symm.trans h₁))).1
    have e₂ := (siteRay_inj (Option.some.inj (hy.symm.trans h₂))).1
    rw [e₁] at e₂
    exact absurd e₂ (by decide)
  · intro h
    cases c
    · exact absurd ⟨ℓ, s, hy⟩ h
    · exact ⟨ℓ, t, hx⟩

/-- **An admissible value at one end of a link is admissible at the other**: the two rays are at
one site. -/
theorem admissibleValue_of_linkedRefs {Θ : Placement} {Φ : RawConstellation signature}
    (hl : Located S Φ) {a b : Nat × Nat} (h : Φ.LinkedRefs selectStable a b) {u : Term signature}
    (hu : AdmissibleValue Θ Φ a u) : AdmissibleValue Θ Φ b u := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  obtain ⟨c, ℓ, t, s, -, -, -, -, rfl, rfl, -⟩ := dual_located (hl _ _ _ hx) (hl _ _ _ hy) hd
  obtain ⟨b', ℓ', t', i, g, h', hi, hg, hgp, rfl⟩ := hu
  obtain ⟨-, rfl, -⟩ := siteRay_inj (Option.some.inj (hx.symm.trans h'))
  exact ⟨_, _, _, i, g, hy, hi, hg, hgp, rfl⟩

end Frame

/-! ## Freedom: the payload half -/

section Freedom

theorem ground_dot_right {a r : Term signature} (h : Term.Ground (dot a r)) : Term.Ground r :=
  (ground_iff_forall_subst_eq r).mpr fun θ =>
    (dot_inj ((subst_dot θ a r).symm.trans (subst_eq_self_of_ground h θ))).2

theorem plainTerm_dot_right {a r : Term signature} (h : PlainTerm (dot a r)) : PlainTerm r := by
  unfold dot at h
  cases h with
  | app _ _ hargs => simpa using hargs ⟨1, by decide⟩

/-- **A test of a placement is free at its negative leaves**: for every ground plain `g`, one
substitution per star sends each of its rays of the test sign at a leaf `ℓ` to `PayloadValue g ℓ L`
for the leaf's literal `L`: `i·g ℓ` at a leaf of `Xᵢ^⊥`, a ground plain `i·r` at a leaf of `Xᵢ`.
Each formula's test by `tests_free_ground`, the stars of the pre-tensor indexed apart. -/
theorem placedTests_free {g : StableSite → Term signature} (hg : ∀ ℓ, Term.Ground (g ℓ))
    (hgp : ∀ ℓ, PlainTerm (g ℓ)) :
    ∀ (Θ : Placement) {T : RawConstellation signature}, PlacedApart Θ → placedTests Θ T →
      ∃ κ : Nat → Nat → Term signature, ∀ {k p : Nat} {ℓ : StableSite} {t : Term signature},
        T.rayRef k p = some (siteRay (!placedSign Θ ℓ) ℓ t) →
          ∃ L, PlacedLiteral Θ ℓ L ∧ PayloadValue g ℓ L (Term.subst (κ k) t) ∧
            Term.Ground (Term.subst (κ k) t) ∧ PlainTerm (Term.subst (κ k) t)
  | [], _, _, rfl => ⟨fun _ => Term.var, fun h => by simp [rayRef_emptySide] at h⟩
  | (C, w) :: Θ, _, h, ⟨T₁, T', hT₁, hT', rfl⟩ => by
      obtain ⟨κ₁, hκ₁⟩ := tests_free_ground C w hT₁ hg hgp
      obtain ⟨κ', hκ'⟩ := placedTests_free hg hgp Θ h.tail hT'
      have pT₁ : TestSide T₁ (formulaSites C w) (leafSign C w) :=
        ((interface_interp C w).test_facts hT₁).1
      have lT' := placedTests_located Θ hT'
      refine ⟨fun n => if n % 2 = 0 then κ₁ (n / 2) else κ' (n / 2), fun {k p ℓ t} ht => ?_⟩
      rw [RawConstellation.rayRef_disjointUnion] at ht
      split at ht
      · rename_i e
        have hℓ := (pT₁.loc.rayRef_siteRay ht).2
        rw [placedSign_eq_leafSign h List.mem_cons_self hℓ] at ht
        obtain ⟨L, v, hl, hr⟩ := hκ₁ ht
        simp only [e, ↓reduceIte]
        exact ⟨L, ⟨(C, w), List.mem_cons_self, v, hl⟩, hr⟩
      · rename_i e
        have hℓ := (lT'.rayRef_siteRay ht).2
        rw [placedSign_cons_of_placedSites h hℓ] at ht
        obtain ⟨L, hl, hr⟩ := hκ' ht
        simp only [e, ↓reduceIte]
        exact ⟨L, hl.mono (fun _ hc => List.mem_cons_of_mem _ hc), hr⟩

variable {Γ : List Formula}

/-- **A wire is free at its input**: `[+u(X), −v(X)]`, for a link `(u, v)` from a leaf of `Xᵢ` to
one of `Xᵢ^⊥`, passes the value `i·g` it receives at `u` to `v`, and with no partner at `u` it
gives `i·r` at `v`. -/
theorem wire_free (d : Derivation Γ) {T : RawConstellation signature} {j : Nat}
    (hj : j < d.linking.length) (f : Nat → Term signature)
    (hf : ∀ q, PositiveRef (frame d.oneVehicle T) (2 * j, q) →
      (frame d.oneVehicle T).HasPartner selectStable (2 * j, q) →
        AdmissibleValue (rootPlacement Γ 0) (frame d.oneVehicle T) (2 * j, q) (f q)) :
    ∃ θ, (frame d.oneVehicle T).SolvesStar selectStable (PositiveRef (frame d.oneVehicle T))
      (AdmissibleValue (rootPlacement Γ 0) (frame d.oneVehicle T)) (2 * j) f θ := by
  have hΘ := rootPlacement_apart Γ 0
  obtain ⟨i₀, h₁, h₂⟩ := d.linking_literals hj
  have r0 : (frame d.oneVehicle T).rayRef (2 * j) 0 =
      some (siteRay true (.address d.linking[j].1) X) :=
    ProofStructure.rayRef_even (rayRef_oneLinkingVehicle_zero _ hj)
  have r1 : (frame d.oneVehicle T).rayRef (2 * j) 1 =
      some (siteRay false (.address d.linking[j].2) X) :=
    ProofStructure.rayRef_even (rayRef_oneLinkingVehicle_one _ hj)
  have rr : ∀ {q : Nat} {x : Term signature}, (frame d.oneVehicle T).rayRef (2 * j) q = some x →
      (q = 0 ∧ x = siteRay true (.address d.linking[j].1) X) ∨
        (q = 1 ∧ x = siteRay false (.address d.linking[j].2) X) := fun {q x} h => by
    rw [RawConstellation.rayRef_disjointUnion] at h
    simp only [show 2 * j % 2 = 0 by omega, show 2 * j / 2 = j by omega, ↓reduceIte] at h
    exact (oneLinkingVehicle_rayRef h).2
  -- the value the wire passes
  obtain ⟨g, hg, hgp, hfg⟩ : ∃ g : Term signature, Term.Ground g ∧ PlainTerm g ∧
      ((frame d.oneVehicle T).HasPartner selectStable (2 * j, 0) →
        f 0 = .app (.plain (StableSite.address d.linking[j].1).colour)
          (fun _ => dot (indexTerm i₀) g)) := by
    by_cases hp : (frame d.oneVehicle T).HasPartner selectStable (2 * j, 0)
    · obtain ⟨b, ℓ, t, i, g, h, hi, hg, hgp, e⟩ := hf 0 ⟨_, _, r0⟩ hp
      obtain ⟨-, rfl, -⟩ := siteRay_inj (Option.some.inj (r0.symm.trans h))
      obtain rfl : i = i₀ := placedAtom_unique hΘ hi (.inl h₁)
      exact ⟨g, hg, hgp, fun _ => e⟩
    · exact ⟨indexTerm 0, ground_indexTerm 0, plainTerm_indexTerm 0, fun h => (hp h).elim⟩
  refine ⟨fun _ => dot (indexTerm i₀) g, fun q x hx hq hp => ?_, fun p x hx hq _ => ?_⟩
  · rcases rr hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [subst_underlying_siteRay _ _ _ plainTerm_X, hfg hp]
      rfl
    · obtain ⟨ℓ, t, h⟩ := hq
      exact absurd (siteRay_inj (Option.some.inj (r1.symm.trans h))).1 (by decide)
  · rcases rr hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd ⟨_, _, r0⟩ hq
    · exact ⟨false, _, X, i₀, g, r1, .inr h₂, hg, hgp, by
        rw [subst_underlying_siteRay _ _ _ plainTerm_X]; rfl⟩

/-- **A test star is free at its inputs**: whatever admissible values `i·g` its positive rays
receive, one substitution matches them and gives a ground plain `i·r` at its linked negative
rays (`placedTests_free` at a ground assignment extending the values received; the received
values at one site agree, by the test side's one ray per site and sign). -/
theorem testStar_free {Θ : Placement} (hΘ : PlacedApart Θ) {V T : RawConstellation signature}
    (hV : VehicleSide V (placedSites Θ) (placedSign Θ)) (hT : placedTests Θ T)
    (pT : TestSide T (placedSites Θ) (placedSign Θ)) (j : Nat) (f : Nat → Term signature)
    (hf : ∀ q, PositiveRef (frame V T) (2 * j + 1, q) →
      (frame V T).HasPartner selectStable (2 * j + 1, q) →
        AdmissibleValue Θ (frame V T) (2 * j + 1, q) (f q)) :
    ∃ θ, (frame V T).SolvesStar selectStable (PositiveRef (frame V T))
      (AdmissibleValue Θ (frame V T)) (2 * j + 1) f θ := by
  classical
  have refT : ∀ {q : Nat} {x : Term signature}, (frame V T).rayRef (2 * j + 1) q = some x →
      T.rayRef j q = some x := fun {q x} h => by
    rw [RawConstellation.rayRef_disjointUnion] at h
    simpa only [show (2 * j + 1) % 2 ≠ 0 by omega, show (2 * j + 1) / 2 = j by omega,
      ↓reduceIte] using h
  -- the prescribed ground payload at each site, from the values the star receives
  let Pre : StableSite → Term signature → Prop := fun ℓ g' => Term.Ground g' ∧ PlainTerm g' ∧
    ∃ q t i, T.rayRef j q = some (siteRay true ℓ t) ∧
      (frame V T).HasPartner selectStable (2 * j + 1, q) ∧ PlacedAtom Θ ℓ i ∧
        f q = .app (.plain ℓ.colour) (fun _ => dot (indexTerm i) g')
  let g : StableSite → Term signature := fun ℓ =>
    if h : ∃ g', Pre ℓ g' then h.choose else indexTerm 0
  have hgs : ∀ ℓ (h : ∃ g', Pre ℓ g'), Pre ℓ (g ℓ) := fun ℓ h => by
    show Pre ℓ (if h : ∃ g', Pre ℓ g' then h.choose else indexTerm 0)
    rw [dite_eq_left h]
    exact h.choose_spec
  have hg : ∀ ℓ, Term.Ground (g ℓ) := fun ℓ => by
    by_cases h : ∃ g', Pre ℓ g'
    · exact (hgs ℓ h).1
    · show Term.Ground (if h : ∃ g', Pre ℓ g' then h.choose else indexTerm 0)
      rw [dite_eq_right h]
      exact ground_indexTerm 0
  have hgp : ∀ ℓ, PlainTerm (g ℓ) := fun ℓ => by
    by_cases h : ∃ g', Pre ℓ g'
    · exact (hgs ℓ h).2.1
    · show PlainTerm (if h : ∃ g', Pre ℓ g' then h.choose else indexTerm 0)
      rw [dite_eq_right h]
      exact plainTerm_indexTerm 0
  obtain ⟨κ, hκ⟩ := placedTests_free hg hgp Θ hΘ hT
  refine ⟨κ j, fun q x hx hq hp => ?_, fun p x hx hq hp => ?_⟩
  · have hxT : T.rayRef j q = some x := refT hx
    obtain ⟨ℓ, t, hq'⟩ := hq
    obtain rfl : x = siteRay true ℓ t := Option.some.inj (hx.symm.trans hq')
    obtain ⟨ℓ', t', e'⟩ := testSign_of_hasPartner hV pT hxT hp
    obtain ⟨hsign, rfl, rfl⟩ := siteRay_inj e'
    have hxT' : T.rayRef j q = some (siteRay (!placedSign Θ ℓ) ℓ t) := by
      rw [← hsign]; exact hxT
    have pt : PlainTerm t := (pT.loc.rayRef_siteRay hxT).1
    obtain ⟨L, hL, hr, -, -⟩ := hκ hxT'
    have hs : literalSign L = false := by
      rw [← placedSign_eq_literalSign hΘ hL]
      cases e : placedSign Θ ℓ
      · rfl
      · rw [e] at hsign; cases hsign
    obtain ⟨iL, rfl⟩ := negAtom_of_literalSign_eq_false (atom_or_negAtom_of_placedLiteral hL) hs
    -- the value received at `ℓ` is the prescribed one
    obtain ⟨b, ℓ₂, t₂, i, g', h', hi, hg', hgp', hfq⟩ := hf q ⟨ℓ, t, hq'⟩ hp
    obtain ⟨-, rfl, -⟩ := siteRay_inj (Option.some.inj (hq'.symm.trans h'))
    obtain ⟨-, -, q'', t'', i'', h'', -, hi'', hf''⟩ :=
      hgs ℓ ⟨g', hg', hgp', q, t, i, hxT, hp, hi, hfq⟩
    have e := pT.uniq hxT'
      (show T.rayRef j q'' = some (siteRay (!placedSign Θ ℓ) ℓ t'') by rw [← hsign]; exact h'')
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    obtain rfl : i'' = iL := placedAtom_unique hΘ hi'' (.inr hL)
    show Term.subst (κ j) (Term.underlying (siteRay true ℓ t)) = f q
    rw [subst_underlying_siteRay _ _ _ pt, hf'']
    exact congrArg _ (funext fun _ => hr)
  · have hxT : T.rayRef j p = some x := refT hx
    obtain ⟨ℓ, t, rfl⟩ := testSign_of_hasPartner hV pT hxT hp
    have pt : PlainTerm t := (pT.loc.rayRef_siteRay hxT).1
    have hsign : placedSign Θ ℓ = true := by
      cases e : placedSign Θ ℓ
      · rw [e] at hx; exact absurd ⟨ℓ, t, hx⟩ hq
      · rfl
    obtain ⟨L, hL, hr, hgr, hpr⟩ := hκ hxT
    have hs : literalSign L = true := by rw [← placedSign_eq_literalSign hΘ hL, hsign]
    obtain ⟨iL, rfl⟩ := atom_of_literalSign_eq_true (atom_or_negAtom_of_placedLiteral hL) hs
    obtain ⟨r, hr⟩ := hr
    rw [hr] at hgr hpr
    exact ⟨_, ℓ, t, iL, r, hx, .inl hL, ground_dot_right hgr, plainTerm_dot_right hpr, by
      rw [subst_underlying_siteRay _ _ _ pt, hr]⟩

end Freedom

/-! ## The class count, and soundness -/

section Soundness

variable {Γ : List Formula}

/-- **Each test of `⊢ Γ` with the vehicle of a MIX-free derivation has exactly one class**, in
`𝒰ᵒ`. `V ⊎ T` is site-matched (`VehicleSide.siteMatched`, `placedTests_facts`), with `N` from
`SitePartition.placed_keys_bounded`; its partitions, the axiom partition and a test partition of
the root placement, form a tree (`SitePartition.linking_tree`), so it is acyclic and connected
(`SiteMatched.dependencyAcyclic`, `SiteMatched.linkReach`); the stars are free with the positive
rays as inputs (`wire_free`, `testStar_free`), so one substitution per star solves its links
(`RawConstellation.exists_linksSolvedBySubstitutions_of_oriented`); and
`singleClass_of_solvedTreeBySubstitutions` counts one class. -/
theorem orthogonal_oneVehicle (d : Derivation Γ) (hm : d.MixFree) {T : RawConstellation signature}
    (hT : placedTests (rootPlacement Γ 0) T) :
    Orthogonal (placedSites (rootPlacement Γ 0)) d.oneVehicle T := by
  have hΘ := rootPlacement_apart Γ 0
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded (rootPlacement Γ 0)
  have hV := oneVehicle_vehicleSide d
  obtain ⟨pT, uT, fT, sT⟩ := placedTests_facts (rootPlacement Γ 0) hΘ hN hT
  have H := hV.siteMatched (oneVehicle_payload_X d) pT hN
  have ht := SitePartition.linking_tree d hm hN fT
  rw [← starPartition_oneVehicle d] at ht
  have hac := H.dependencyAcyclic ht.forest
  have hreach := H.linkReach ht.connected (oneVehicle_holdsSite d) sT
  have hone : (frame d.oneVehicle T).AtMostOnePartner selectStable := frame_atMostOnePartner hV pT
  have hl : Located (placedSites (rootPlacement Γ 0)) (frame d.oneVehicle T) := frame_located hV pT
  obtain ⟨NT, hNT⟩ := uT.1.1
  have hsupp := ProofStructure.supportBelow_disjointUnion
    (oneLinkingVehicle_supportBelow d.linking) hNT
  have hfree : ∀ k, ((frame d.oneVehicle T) k).isSome → ∀ f : Nat → Term signature,
      (∀ q, PositiveRef (frame d.oneVehicle T) (k, q) →
        (frame d.oneVehicle T).HasPartner selectStable (k, q) →
          AdmissibleValue (rootPlacement Γ 0) (frame d.oneVehicle T) (k, q) (f q)) →
      ∃ θ, (frame d.oneVehicle T).SolvesStar selectStable (PositiveRef (frame d.oneVehicle T))
        (AdmissibleValue (rootPlacement Γ 0) (frame d.oneVehicle T)) k f θ := by
    intro k hk f hf
    by_cases e : k % 2 = 0
    · have hk' : (d.oneVehicle (k / 2)).isSome := by
        rw [show k = 2 * (k / 2) by omega] at hk
        simpa only [RawConstellation.disjointUnion_even] using hk
      rw [show k = 2 * (k / 2) by omega] at hf ⊢
      exact wire_free d ((oneLinkingVehicle_isSome_iff _ _).mp hk') f hf
    · rw [show k = 2 * (k / 2) + 1 by omega] at hf ⊢
      exact testStar_free hΘ hV hT pT (k / 2) f hf
  obtain ⟨κ, hκ⟩ := RawConstellation.exists_linksSolvedBySubstitutions_of_oriented hsupp hone hac
    (PositiveRef (frame d.oneVehicle T))
    (AdmissibleValue (rootPlacement Γ 0) (frame d.oneVehicle T))
    (fun _ _ h => positiveRef_iff_of_linkedRefs hl h)
    (fun _ _ h _ _ hu => admissibleValue_of_linkedRefs hl h hu) hfree
  obtain ⟨o, ho⟩ := d.exists_oneVehicle_isSome
  have ho' : ((frame d.oneVehicle T) (2 * o)).isSome := by
    simpa only [RawConstellation.disjointUnion_even] using ho
  have hsc := singleClass_of_solvedTreeBySubstitutions hsupp hone hac ⟨⟨_, ho'⟩⟩ hreach hκ
  exact ⟨⟨⟨⟨_, hsupp⟩, hone, hsc.finiteClasses⟩, hl⟩, hsc⟩

/-- **Cut-free soundness of MIX-free derivations.** For every MIX-free cut-free derivation `d` of
`⊢ Γ`, its polarised vehicle (one wire `[+s_u(X), −s_v(X)]` per axiom link) is a member of
`⟦⊢ Γ⟧ᵒ` at its root placement: it lies in `𝒰ᵒ` at the leaf sites, and it has exactly one correct
saturated class with every test of `⊢ Γ`. -/
theorem oneVehicle_mem_sequent (d : Derivation Γ) (hm : d.MixFree) : sequent Γ d.oneVehicle :=
  ⟨(oneVehicle_vehicleSide d).universe (oneLinkingVehicle_supportBelow d.linking),
    fun _ hT => (orthogonal_oneVehicle d hm hT).symm⟩

end Soundness

/-! ## Proof nets -/

section ProofNets

/-- **Proof nets.** For a nonempty `⊢ Γ` and a linking `L` of its leaves joining dual atoms whose
structure is `CorrectMLL`, the canonical vehicle `vehicle Γ L`, the polarised vehicle of `L`
oriented atom first, is a member of `⟦⊢ Γ⟧ᵒ`: the library's MLL sequentialisation gives a MIX-free
derivation with that linking up to orientation and order
(`exists_mixFree_derivation_of_correctMLL`), whose vehicle presents it (`oneVehicle_vehicle`). -/
theorem vehicle_mem_sequent {Γ : List Formula} {L : Links} (hne : Γ ≠ []) (hL : IsLinking Γ L)
    (hd : ProofLikeStructure.JoinsDual Γ L) (hc : (structureOf Γ L).CorrectMLL = true) :
    sequent Γ (vehicle Γ L) := by
  obtain ⟨d, hm, hdL⟩ := exists_mixFree_derivation_of_correctMLL hne hL hd hc
  obtain ⟨e⟩ := oneVehicle_vehicle d hdL
  exact sequent_of_equiv (oneVehicle_mem_sequent d hm) e

end ProofNets

end TranscendentalSyntax.MLL.LocalisedStellar
