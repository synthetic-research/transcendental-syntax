import TranscendentalSyntax.LocatedSwitchingConnectivity
import TranscendentalSyntax.SwitchingTestBridge
import TranscendentalSyntax.NamedSwitchingGraphs

/-!
# A located strict interpretation for MLL: one class against every located switching test

Item (c) of #58's C3 MLL-observation study: a located analogue, with no basis and counting classes,
of ES2022 Def 6.13's strict interpretation `⟪⊢ Γ⟫¹_Ω = Tests(⊢ Γ)^{⊥¹}`. It is not Def 6.13 as
printed, which takes `⊥^1` (or `⊥^R`) among all constellations, and it is not Thm 6.14, which
asks for a proof-like vehicle of a provable sequent and concludes with a proof-net. This module is a
reconstruction (#58's evidence label 6), on the library's ray-injective execution, which ES2022
Def 2.16 does not ask for, at the stable sites (`stableLocations`, `selectStable`), with #307's
located switching tests at #319's leaf sites.

**The definition** (`StrictOne Γ V`): `V` lies in `𝒰_L` (#292's linear universe at the leaf sites
`L` of `Γ`), and for every located switching `ϕ` the union `V ⊎ Test(⊢ Γ)^ϕ` has exactly one
correct saturated class (`RawConstellation.SingleClass`, ES2022 Def 5.1's `⊥^1` counting classes).
It is a set of constellations, defined directly: as #334 shows, `PreBehaviour.IsPole` cannot name
an exactly-one pole, and the carrier universe `𝒰_L` is kept apart from the observation of success.
No connective law, unit or orthogonal closure is claimed for it.

**The theorem** (`ProofStructure.correctMLL_iff_strictOne`). For a well-formed, well-typed,
cut-free structure `p` with conclusions `Γ` and stable vehicle `V`: `p.CorrectMLL` (every
switching graph a tree, with a live position) exactly when `StrictOne Γ V`. Per switching
(`ProofStructure.switchingTest_singleClass_iff`): one class exactly when the structure has a live
position and the switching graph of `p.switchingOf ϕ` is a forest and connected. The proof:
- one class gives no cycle (`AtMostOnePartner.dependencyAcyclic_of_singleClass`), and no cycle
  is no cycle in the switching graph (#332's `switchingTest_acyclic_iff_not_hasCycle`);
- with no cycle, classes are components (`AtMostOnePartner.singleClass_iff`, lemma (ii) of the
  study, `LocatedSwitchingConnectivity`);
- the union is connected exactly when the switching graph is (lemma (i),
  `switchingTest_linkConnected_iff`, through #314's contraction);
- the union has a star exactly when the structure has a live position.

**For #315's linkings and #329's derivations.** `correctMLL_iff_strictOne_of_linking`: for a
linking `L` of the leaves of `Γ` and any presentation `Φ` of its vehicle, `structureOf Γ L` is
`CorrectMLL` exactly when `StrictOne Γ Φ`. With #329 and #331, `StrictOne` is MIX-free
derivability of the linking, up to orientation and order, for a nonempty `Γ`
(`strictOne_iff_mixFree_derivable`, `ProofStructure.strictOne_iff_mixFree_derivable`), and the
vehicle of every MIX-free derivation is in it (`Derivation.strictOne_of_mixFree`).

**What is not claimed.**
- `⟦⊢ Γ⟧` stays an MLL+MIX semantics: its universe is its pole and is closed under unions with no
  link across (#334), and `mixAxioms`' vehicle lies in it while not in `StrictOne`
  (`LocatedStrictMLLExamples`). No `⟦⊢ Γ⟧` is rebuilt with a one-class observation.
- Not ES2022 Def 6.13 or Thm 6.14 as printed: no basis, no `⊥^R`, no proof-likeness or
  provability hypothesis, and the tests are the located switching tests only. Not soundness or
  completeness for MLL in the sources' sense.
- No typing. `StrictOne` sees only the skeleton (`strictOne_skeleton`): it ignores which atom
  a leaf carries and its polarity, so membership does not certify that a linking is typed by `Γ`.
  The theorems above get typing from the structure's `WellTyped` or from `JoinsDual Γ L`.
- Counting classes only. On sets of entries the located tests have no roots: every closed tree
  component has the entry `[]`, so two components would give one entry.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

/-- **The located strict interpretation for MLL**, counting classes, with no basis: `V` lies in
`𝒰_L` at the leaf sites of `Γ`, and `V ⊎ Test(⊢ Γ)^ϕ` has exactly one correct saturated class for
every located switching `ϕ`. A located analogue of ES2022 Def 6.13's `⟪⊢ Γ⟫¹ = Tests(⊢ Γ)^{⊥¹}`,
not Def 6.13 as printed (which uses `⊥^1` or `⊥^R` among all constellations), and defined as a
set, not through `PreBehaviour.IsPole`. -/
def StrictOne (Γ : List Formula) (V : RawConstellation signature) : Prop :=
  stableLocations.LinearAt selectStable (leafSites Γ) V ∧
    ∀ ϕ : Switching, (V.disjointUnion (switchingTest Γ ϕ)).SingleClass selectStable

/-- **`StrictOne` does not see the presentation of the vehicle.** -/
theorem StrictOne.of_presentationEquiv {Γ : List Formula} {V V' : RawConstellation signature}
    (e : V.PresentationEquiv V') (h : StrictOne Γ V) : StrictOne Γ V' :=
  ⟨⟨((baseUniverse_linearConstellations selectStable).congr e).mp h.1.1,
      Locations.LocatedAt.of_presentationEquiv e h.1.2⟩,
    fun ϕ => (h.2 ϕ).of_presentationEquiv
      (e.disjointUnion (RawConstellation.PresentationEquiv.refl _))⟩

/-- **`StrictOne` sees only the skeleton of the sequent**: its sites and tests are those of the
skeleton (#319's `leafSites_eq_of_skeleton`, #314's `switchingTest_skeleton`). -/
theorem strictOne_skeleton {Γ Δ : List Formula} (h : Γ.map Formula.skeleton = Δ.map Formula.skeleton)
    (V : RawConstellation signature) : StrictOne Γ V ↔ StrictOne Δ V := by
  unfold StrictOne
  rw [leafSites_eq_of_skeleton h]
  exact and_congr_right fun _ => forall_congr' fun ϕ => by rw [switchingTest_skeleton ϕ h]

namespace ProofStructure

variable {n : Nat} {p : ProofStructure n}

section Eligible

variable (hwf : p.WellFormed = true) (hcut : p.cuts = []) {label : Fin n → Formula}
  (hty : p.WellTyped label = true) {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)
  {V : RawConstellation signature} (hV : p.stableVehicle? = some V)

include hwf hcut hty hΓ hV in
/-- **A leaf of `⊢ Γ` for every star of `V ⊎ Test(⊢ Γ)^ϕ`**: each star's first ray is `+s_x(X)` or
`−s_x(X)` at a leaf `x`. -/
theorem exists_leaf_of_switchingTest_star (ϕ : Switching) {k : Nat}
    (hk : ((V.disjointUnion (switchingTest Γ ϕ)) k).isSome) : ∃ x, IsLeaf Γ x := by
  by_cases he : k % 2 = 0
  · have hk' : (V (k / 2)).isSome := by simpa [RawConstellation.disjointUnion, he] using hk
    obtain ⟨v, hv⟩ := stableVehicle_rayZero hV _ hk'
    obtain ⟨ℓ, ⟨x, hx, rfl⟩, -⟩ := stableVehicle_oneSign hwf hcut hty hΓ hV _ _ _ hv
    exact ⟨x, hx⟩
  · have hk' : ((switchingTest Γ ϕ) (k / 2)).isSome := by
      simpa [RawConstellation.disjointUnion, he] using hk
    obtain ⟨u, hu⟩ := switchingTest_rayZero Γ ϕ _ hk'
    obtain ⟨x, hx, -⟩ := switchingTest_ref ϕ hu
    exact ⟨x, hx⟩

include hwf hcut hty hΓ hV in
/-- **`V ⊎ Test(⊢ Γ)^ϕ` has a star exactly when the structure has a live position**: a live
position has a leaf above it, whose ray is in the test; a star has a leaf, named by a live
position. -/
theorem nonempty_switchingTest_iff (ϕ : Switching) :
    Nonempty (V.disjointUnion (switchingTest Γ ϕ)).Occurrence ↔ p.live ≠ [] := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨x, C, hx, -⟩ := exists_leaf_of_switchingTest_star hwf hcut hty hΓ hV ϕ hk
    obtain ⟨v, hv, -⟩ := exists_name?_of_isVertex hwf hty hΓ hx
    exact List.ne_nil_of_mem hv
  · intro hne
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨x, hx, -⟩ := exists_leaf_below ϕ _ (nameOf_isVertex hwf hcut hty hΓ hw)
    have h := switchingTest_rayRef ϕ hx
    obtain ⟨r, -, -⟩ := RawConstellation.exists_ray_of_rayRef (rayRef_odd (Φ := V) h)
    exact ⟨⟨_, r.isSome⟩⟩

include hwf hcut hty hΓ hV in
/-- **One class against a located switching test, per switching**: for a well-formed, well-typed,
cut-free structure with conclusions `Γ` and stable vehicle `V`, `V ⊎ Test(⊢ Γ)^ϕ` has exactly one
correct saturated class exactly when the structure has a live position and the switching graph of
`p.switchingOf ϕ` is a forest and connected. Counting classes, on the ray-injective execution. -/
theorem switchingTest_singleClass_iff (ϕ : Switching) :
    (V.disjointUnion (switchingTest Γ ϕ)).SingleClass selectStable ↔
      p.live ≠ [] ∧ (p.switching (p.switchingOf ϕ)).forest = true ∧
        (p.switching (p.switchingOf ϕ)).connected = true := by
  obtain ⟨_, hNV⟩ := stableVehicle_supportBelow hV
  obtain ⟨_, hNT⟩ := conclusionsTest_supportBelow ϕ (LocatedBasis.indexed Γ 0)
  have hN : (V.disjointUnion (switchingTest Γ ϕ)).SupportBelow _ := hNV.disjointUnion hNT
  have hone : (V.disjointUnion (switchingTest Γ ϕ)).AtMostOnePartner selectStable :=
    union_atMostOnePartner hwf hcut hty hΓ hV ϕ
  have hlink : (V.disjointUnion (switchingTest Γ ϕ)).RenamingLinked selectStable :=
    Locations.LocatedAt.renamingLinked (Locations.LocatedAt.disjointUnion
      (stableVehicle_linearAt hwf hcut hty hΓ hV).2 (switchingTest_linearAt Γ ϕ).2)
  have hconn := switchingTest_linkConnected_iff hwf hcut hty hΓ hV ϕ
  have hacyc := switchingTest_acyclic_iff_not_hasCycle hwf hcut hty hΓ hV ϕ
  rw [SwitchingGraph.forest_eq_true_iff]
  constructor
  · intro h
    have hac := hone.dependencyAcyclic_of_singleClass hN hlink h
    obtain ⟨hne, hreach⟩ := (hone.singleClass_iff hN hlink hac).mp h
    exact ⟨(nonempty_switchingTest_iff hwf hcut hty hΓ hV ϕ).mp hne,
      ⟨switching_edgesScoped hwf _, hacyc.mp hac⟩,
      hconn.mp fun i j hi hj => hreach ⟨i, hi⟩ ⟨j, hj⟩⟩
  · rintro ⟨hne, ⟨-, hno⟩, hc⟩
    exact (hone.singleClass_iff hN hlink (hacyc.mpr hno)).mpr
      ⟨(nonempty_switchingTest_iff hwf hcut hty hΓ hV ϕ).mpr hne,
        fun o o' => hconn.mpr hc o.val o'.val o.property o'.property⟩

include hwf hcut hty hΓ hV in
/-- **`CorrectMLL` exactly when the stable vehicle is in the located strict interpretation**: for a
well-formed, well-typed, cut-free structure with conclusions `Γ` and stable vehicle `V`, every
switching graph is a tree (with a live position) exactly when `V ∈ 𝒰_L` and `V ⊎ Test(⊢ Γ)^ϕ`
has exactly one correct saturated class for every located switching `ϕ`. A located analogue of
ES2022 Def 6.13's `⟪⊢ Γ⟫¹`, counting classes and with no basis; not Thm 6.14. -/
theorem correctMLL_iff_strictOne : p.CorrectMLL = true ↔ StrictOne Γ V := by
  rw [correctMLL_iff]
  constructor
  · rintro ⟨-, hne, h⟩
    exact ⟨stableVehicle_linearAt hwf hcut hty hΓ hV, fun ϕ =>
      (switchingTest_singleClass_iff hwf hcut hty hΓ hV ϕ).mpr
        ⟨hne, h _ (switchingOf_length ϕ)⟩⟩
  · rintro ⟨-, h⟩
    refine ⟨hwf, ((switchingTest_singleClass_iff hwf hcut hty hΓ hV fun _ => false).mp
      (h _)).1, fun c hc => ?_⟩
    obtain ⟨ϕ, rfl⟩ := exists_switchingOf hwf hcut hty hc
    exact ((switchingTest_singleClass_iff hwf hcut hty hΓ hV ϕ).mp (h ϕ)).2

include hwf hcut hty hΓ hV in
/-- **The located strict interpretation is MIX-free derivability**, for an eligible structure with
nonempty conclusions `Γ`: `StrictOne Γ V` exactly when the structure's linking is that of a
MIX-free cut-free derivation of `⊢ Γ`, up to orientation and order (#331's
`correctMLL_iff_mixFree_derivable`). -/
theorem strictOne_iff_mixFree_derivable (hne : Γ ≠ []) :
    StrictOne Γ V ↔ ∃ d : Derivation Γ, d.MixFree ∧ LinkEquiv d.linking (p.linkingOf label) :=
  (correctMLL_iff_strictOne hwf hcut hty hΓ hV).symm.trans
    (correctMLL_iff_mixFree_derivable hwf hty hcut hΓ hne)

end Eligible

end ProofStructure

/-! ## #315's linkings and #329's derivations -/

/-- **For #315's linkings**: for a linking `L` of the leaves of `Γ` and any presentation `Φ` of its
vehicle, `structureOf Γ L` is `CorrectMLL` exactly when `Φ` is in the located strict
interpretation of `⊢ Γ`. The structure is typed by #315's `typedSequent Γ L`, which has `Γ`'s
skeleton. -/
theorem correctMLL_iff_strictOne_of_linking {Γ : List Formula}
    {L : List (SequentVertex × SequentVertex)} (hL : IsLinking Γ L)
    {Φ : RawConstellation signature} (hΦ : Φ.PresentationEquivalent (linkingVehicle L)) :
    (structureOf Γ L).CorrectMLL = true ↔ StrictOne Γ Φ := by
  obtain ⟨hty, hlab⟩ := wellTyped_typedSequent hL
  obtain ⟨e⟩ := hΦ
  rw [ProofStructure.correctMLL_iff_strictOne (wellFormed hL) cuts_eq hty hlab
    (stableVehicle_structureOf hL), strictOne_skeleton skeleton_typedSequent]
  exact ⟨StrictOne.of_presentationEquiv e.symm, StrictOne.of_presentationEquiv e⟩

/-- **The located strict interpretation is MIX-free derivability, for linkings**: for a linking
`L` of the leaves of a nonempty `Γ` joining dual atoms, and any presentation `Φ` of its vehicle,
`StrictOne Γ Φ` exactly when `L` is a MIX-free cut-free derivation's linking, up to orientation and
order (#329's `correctMLL_iff_mixFree_derivable`). -/
theorem strictOne_iff_mixFree_derivable {Γ : List Formula} {L : Links} (hne : Γ ≠ [])
    (hL : IsLinking Γ L) (hd : JoinsDual Γ L) {Φ : RawConstellation signature}
    (hΦ : Φ.PresentationEquivalent (linkingVehicle L)) :
    StrictOne Γ Φ ↔ ∃ d : Derivation Γ, d.MixFree ∧ LinkEquiv d.linking L :=
  (correctMLL_iff_strictOne_of_linking hL hΦ).symm.trans
    (correctMLL_iff_mixFree_derivable hne hL hd)

/-- **A derivation's structure is `CorrectMLL` exactly when its vehicle is in the located strict
interpretation.** -/
theorem Derivation.correctMLL_iff_strictOne {Γ : List Formula} (d : Derivation Γ) :
    (structureOf Γ d.linking).CorrectMLL = true ↔ StrictOne Γ d.vehicle :=
  correctMLL_iff_strictOne_of_linking d.isLinking ⟨.refl _⟩

/-- **The vehicle of a MIX-free derivation is in the located strict interpretation** (#329's
`Derivation.correctMLL`). -/
theorem Derivation.strictOne_of_mixFree {Γ : List Formula} (d : Derivation Γ) (hm : d.MixFree) :
    StrictOne Γ d.vehicle :=
  d.correctMLL_iff_strictOne.mp (d.correctMLL hm)

end TranscendentalSyntax.MLL
