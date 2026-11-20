import Calibration.AxiomRealisationExamples
import TranscendentalSyntax.LocatedSwitchingTests

/-!
# Located switching tests over three bases: the atomic test condition decides

A calibration of `LocatedSwitchingTests` (#58, C3): which located bases have the atomic test
condition, so that the located analogue of ES2022 Lemma 6.8 holds over them. In #292's linear
base at the stable sites (counting classes), on the library's ray-injective execution, which
ES2022 Def 2.16 does not ask for. A reconstruction (#58's evidence label 6), with the readings of
`LocatedSwitchingTests`, `LocatedBasis` and `AxiomRealisation`.

- **#303's `posBasis` fails, at both polarities** (`posBasis_not_atom`, `posBasis_not_negAtom`,
  `posBasis_not_switchingTest`). `P_w` holds `[+s_w(X)] + [+s_w(X)]`, against which the test's
  `−s_w(X)` has two partners, and `[−s_w(X)]` is not in `P_w`, having a negative ray. So for every
  switching the test of `⊢ Xᵢ` is not in `⟦⊢ Xᵢ⟧^⊥`, nor that of `⊢ Xᵢ^⊥` in `⟦⊢ Xᵢ^⊥⟧^⊥`: the
  located Lemma 6.8 fails for a connector-adequate basis.
- **#302's `top` fails at a positive leaf** (`top_not_atom`, `top_not_switchingTest`), for the same
  reason.
- **A basis with the condition** (`negative`, `negative_iff`, `negBasis`, `negBasis_condition`,
  `negBasis_switchingTest`): `N_w = {[−s(X)] + [−s(X)]}^⊥`, the mirror of `P_w`, is the members of
  `𝒰_s` with no positive ray. `[−s_w(X)]` is in `N_w` and a test of it, so the located Lemma 6.8
  holds over `N` for every sequent and every switching.
- **It is not connector-adequate** (`negBasis_not_axiom`): `N_{s₁}` holds `[−s₁(X)] + [−s₁(X)]`,
  so the axiom vehicle `ξ` is not in `⟦⊢ Xᵢ, Xᵢ^⊥⟧` over `N`. With `posBasis`, this makes the
  atomic test condition and connector adequacy independent.
- **The tests do not see atom labels** (`switchingTest_blind`, `switchingTest_example`): the tests
  of `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥` and of the mismatched `⊢ X₀ ⊗ X₁, X₁^⊥ ⅋ X₀^⊥` are equal, and the
  first, switched left, is computed.

By hand, not in Lean: a basis with both the condition and adequacy, such as the self-dual one-ray
behaviour `{∅, [+s(X)], [−s(X)]}^⊥⊥` at each site (#303's counting-pairs analysis); and that an
incorrect linking's vehicle fails some switching test. Not treated: Thm 6.7, Thm 6.11, cut, the
normalising bases.
-/

namespace TranscendentalSyntax.MLL.LocatedSwitchingTestsExamples

open SourceStellar ContextualFresheningExamples RelocationNaturalityExamples
  AxiomRealisationExamples

/-- **The atomic test is the one-ray star `[−s_w(X)]`.** -/
theorem atomTest_eq (w : SequentVertex) : atomTest w = single false (.address w) := rfl

/-! ## A negative ray against two positive ones -/

/-- **`[−s(X)]` does not have only positive rays.** -/
theorem not_signed_single (ℓ : StableSite) : ¬ Signed true (single false ℓ) := fun h => by
  obtain ⟨f, hf, y, e⟩ := h 0 ⟨1, (starAt false ℓ).2, rfl, 0⟩ (.inl ⟨ℓ, rfl⟩)
  injection e with e₁
  injection e₁ with e₂
  cases e₂

/-- **`[−s_w(X)]` is not a test of a behaviour at `s_w` holding `[+s_w(X)] + [+s_w(X)]`**: its ray
would have two partners (`signed_of_double`). -/
theorem atomTest_not_neg {w : SequentVertex} {A : PreBehaviour signature}
    (hA : A (double true (.address w))) : ¬ negAt linearBase (addressSite w) A (atomTest w) :=
  fun h => not_signed_single _
    (signed_of_double (single_locatedAt (L' := addressSite w) rfl) (h.2 _ hA).1.2.1)

/-! ## `posBasis` fails the condition, at both polarities -/

/-- **`posBasis` fails the atomic test condition at a positive leaf**: `P_w` holds
`[+s_w(X)] + [+s_w(X)]` (#303's `positive_double`). -/
theorem posBasis_not_atom (i : Nat) (w : SequentVertex) : ¬ posBasis.AtomicTests (.atom i) w := by
  rw [LocatedBasis.atomicTests_atom_iff]
  exact atomTest_not_neg (positive_double w)

/-- **And at a negative leaf**: `[−s_w(X)]` has a negative ray, so it is not in `P_w`. -/
theorem posBasis_not_negAtom (i : Nat) (w : SequentVertex) :
    ¬ posBasis.AtomicTests (.negAtom i) w := by
  rw [LocatedBasis.atomicTests_negAtom_iff]
  exact fun h => not_signed_single _ (positive_iff.mp h).2

/-- **A counterexample to the located Lemma 6.8 for `posBasis`**: for every switching, the test of
`⊢ Xᵢ` is not in `⟦⊢ Xᵢ⟧^⊥`, nor that of `⊢ Xᵢ^⊥` in `⟦⊢ Xᵢ^⊥⟧^⊥`. -/
theorem posBasis_not_switchingTest (ϕ : Switching) (i : Nat) :
    ¬ (posBasis.sequent [.atom i]).neg.carrier (switchingTest [.atom i] ϕ) ∧
      ¬ (posBasis.sequent [.negAtom i]).neg.carrier (switchingTest [.negAtom i] ϕ) :=
  ⟨fun h => posBasis_not_atom i _ ((posBasis.switchingTest_atom_iff ϕ i).mp h),
    fun h => posBasis_not_negAtom i _ ((posBasis.switchingTest_negAtom_iff ϕ i).mp h)⟩

/-! ## `top` fails it at a positive leaf -/

/-- **#302's `top` basis (`𝒰` at every address) fails the condition at a positive leaf.** -/
theorem top_not_atom (i : Nat) (w : SequentVertex) :
    ¬ LocatedBasisExamples.Ω.AtomicTests (.atom i) w := by
  rw [LocatedBasis.atomicTests_atom_iff]
  refine atomTest_not_neg ?_
  rw [LocatedBasisExamples.behaviour_carrier]
  exact ⟨double_mem rfl, fun _ h => h.elim⟩

/-- **So the located Lemma 6.8 fails for `top` at `⊢ Xᵢ`.** -/
theorem top_not_switchingTest (ϕ : Switching) (i : Nat) :
    ¬ (LocatedBasisExamples.Ω.sequent [.atom i]).neg.carrier (switchingTest [.atom i] ϕ) :=
  fun h => top_not_atom i _ ((LocatedBasisExamples.Ω.switchingTest_atom_iff ϕ i).mp h)

/-! ## A basis with the condition: no positive ray -/

/-- **A constellation at `s` that `[−s(X)] + [−s(X)]` sees with at most one partner has no
positive ray there**: the mirror of #303's `signed_of_double`. -/
theorem signed_of_double_false {w : SequentVertex} {Φ : RawConstellation signature}
    (hl : stableLocations.LocatedAt (addressSite w) selectStable Φ)
    (h : ((double false (.address w)).disjointUnion Φ).AtMostOnePartner selectStable) :
    Signed false Φ := by
  intro i r hsel
  obtain ⟨ℓ, hℓ, hat⟩ := hl r hsel
  obtain ⟨c, hf, y, e⟩ := eq_colouredBy_of_at hat hsel
  cases c with
  | false => exact ⟨_, hf, y, e⟩
  | true =>
    exfalso
    have hℓ' : ℓ = .address w := hℓ
    subst hℓ'
    have hd : Dual selectStable r.value (stableRay false (.address w)) := by
      rw [e]
      exact (dual_colouredBy_iff (.var y) plainTerm_X).mpr
        ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl, fun _ => X, rfl⟩
    have e₀ : ((double false (.address w)).disjointUnion Φ) (2 * i + 1) = Φ i :=
      RawConstellation.disjointUnion_odd _ _ i
    have := (h (r.relabel e₀)
      (⟨1, (starAt false (.address w)).2, rfl, 0⟩ :
        IndexedRay ((double false (.address w)).disjointUnion Φ) 0)
      (⟨1, (starAt false (.address w)).2, rfl, 0⟩ :
        IndexedRay ((double false (.address w)).disjointUnion Φ) 2) hd hd).1
    omega

/-- **`N_w = {[−s(X)] + [−s(X)]}^⊥`** at the address site `s` of `w`: the mirror of #303's `P_w`. -/
def negative (w : SequentVertex) : IndexedBehaviour linearBase :=
  ⟨addressSite w, negAt linearBase (addressSite w) (fun Φ => Φ = double false (.address w)),
    isBehaviourAt_negAt fun _ e => e ▸ double_mem rfl⟩

/-- **Its members are those of `𝒰_s` with no positive ray.** -/
theorem negative_iff {w : SequentVertex} {Φ : RawConstellation signature} :
    (negative w).carrier Φ ↔
      stableLocations.UniverseAt selectStable linearBase (addressSite w) Φ ∧ Signed false Φ := by
  constructor
  · intro h
    exact ⟨h.1, signed_of_double_false h.1.2 (h.2 _ rfl).1.2.1⟩
  · rintro ⟨hU, hs⟩
    obtain ⟨N, hN⟩ := hU.1.1
    refine ⟨hU, fun _ e => e ▸ ?_⟩
    have hl : stableLocations.LocatedAt (addressSite w) selectStable
        ((double false (.address w)).disjointUnion Φ) :=
      Locations.LocatedAt.disjointUnion (double_locatedAt (L := addressSite w) rfl) hU.2
    exact ⟨linear_of_signed hl (ProofStructure.supportBelow_disjointUnion double_support hN)
      (Signed.disjointUnion (Signed.disjointUnion (signed_single _) (signed_single _)) hs), hl⟩

theorem single_mem_negative (w : SequentVertex) :
    stableLocations.UniverseAt selectStable linearBase (addressSite w)
      (single false (.address w)) :=
  ⟨linear_of_signed (single_locatedAt (L' := addressSite w) rfl) single_support
    (signed_single _), single_locatedAt (L' := addressSite w) rfl⟩

/-- **The atomic test is a member of `N_w`.** -/
theorem atomTest_negative (w : SequentVertex) : (negative w).carrier (atomTest w) :=
  negative_iff.mpr ⟨single_mem_negative w, signed_single _⟩

/-- **And a test of it**: a member of `N_w` and `[−s_w(X)]` have no positive ray, so no link. -/
theorem atomTest_neg_negative (w : SequentVertex) :
    negAt linearBase (addressSite w) (negative w).carrier (atomTest w) := by
  refine ⟨single_mem_negative w, fun n hn => ?_⟩
  obtain ⟨hU, hs⟩ := negative_iff.mp hn
  obtain ⟨N, hN⟩ := hU.1.1
  have hl : stableLocations.LocatedAt (addressSite w) selectStable
      (n.disjointUnion (single false (.address w))) :=
    Locations.LocatedAt.disjointUnion hU.2 (single_locatedAt (L' := addressSite w) rfl)
  exact ⟨linear_of_signed hl (ProofStructure.supportBelow_disjointUnion hN single_support)
    (Signed.disjointUnion hs (signed_single _)), hl⟩

/-- **Relocation sends `N` at `w` to `N` at `w'`**, as for #303's `P`. -/
theorem image_negative (ρ : SiteRelocation) {w w' : SequentVertex}
    (h : ρ.map (.address w) = .address w') :
    PreBehaviour.image ρ.relocate (negative w).carrier = (negative w').carrier := by
  show PreBehaviour.image ρ.relocate (negAt linearBase (addressSite w) _) =
    negAt linearBase (addressSite w') _
  rw [SiteRelocation.image_negAt ρ (fun _ hZ => SiteRelocation.linearConstellations_relocate_iff hZ)
      (fun Φ (e : Φ = double false (.address w)) =>
        e ▸ SitePrefixed.of_locatedAt (double_locatedAt (L := addressSite w) rfl)),
    imageSites_addressSite h]
  have hd : ρ.relocate (double false (.address w)) = double false (.address w') := by
    unfold double
    rw [SiteRelocation.relocate_disjointUnion, relocate_single', h]
  congr 1
  funext Φ
  exact propext ⟨fun ⟨_, e, e'⟩ => by rw [← e', e, hd], fun e => ⟨_, rfl, by rw [e, hd]⟩⟩

/-- **The basis `N` at every address**, with #302's adapter by transpositions. -/
def negBasis : LocatedBasis linearBase where
  behaviour _ w := negative w
  sites_eq _ _ := rfl
  adapter _ w w' := ⟨SiteRelocation.swap (.address w) (.address w'),
    SiteRelocation.swap_map_left _ _,
    (image_negative _ (SiteRelocation.swap_map_left _ _)).symm⟩

/-- **`N` has the atomic test condition.** -/
theorem negBasis_condition : negBasis.AtomicTestCondition :=
  fun _ w => ⟨atomTest_neg_negative w, atomTest_negative w⟩

/-- **So the located Lemma 6.8 holds over `N`**, for every sequent and every switching. -/
theorem negBasis_switchingTest (Γ : List Formula) (ϕ : Switching) :
    (negBasis.sequent Γ).neg.carrier (switchingTest Γ ϕ) :=
  negBasis.switchingTest_mem_of_condition negBasis_condition Γ ϕ

/-- **But `N` is not connector-adequate**: `N_{s₁}` holds `[−s₁(X)] + [−s₁(X)]`, against which the
vehicle's `+s₁(X)` has two partners; so `ξ ∉ ⟦⊢ Xᵢ, Xᵢ^⊥⟧` over `N`
(#303's `LocatedBasis.not_axiomVehicle_mem_of_right`). -/
theorem negBasis_not_axiom (i : Nat) :
    ¬ (negBasis.sequent [.atom i, .negAtom i]).carrier axiomVehicle :=
  negBasis.not_axiomVehicle_mem_of_right i
    (negative_iff.mpr ⟨double_mem rfl, Signed.disjointUnion (signed_single _) (signed_single _)⟩)
    (double_twoPartners (b := true) _)

/-! ## The tests do not see atom labels -/

/-- **`⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥` and the mismatched `⊢ X₀ ⊗ X₁, X₁^⊥ ⅋ X₀^⊥` have the same
located switching tests**, for every switching: the tests see the shape only. -/
theorem switchingTest_blind (ϕ : Switching) :
    switchingTest [.tensor (.atom 0) (.atom 1), .par (.negAtom 0) (.negAtom 1)] ϕ =
      switchingTest [.tensor (.atom 0) (.atom 1), .par (.negAtom 1) (.negAtom 0)] ϕ := rfl

/-- **The test of `⊢ X₀ ⊗ X₁, X₀^⊥ ⅋ X₁^⊥` with the par switched left**: the tensor's star
`[−s_{0l}(X), −s_{0r}(X)]`, then the par's root star `[−s_{1l}(X)]` and its cut-off premise's
`[−s_{1r}(X)]`. -/
theorem switchingTest_example :
    switchingTest [.tensor (.atom 0) (.atom 1), .par (.negAtom 0) (.negAtom 1)] (fun _ => false) =
      ((RawConstellation.ofList
          [listStar [leafRay (0, [.left]), leafRay (0, [.right])]]).disjointUnion
        ((emptyConstellation signature).disjointUnion (emptyConstellation signature))).disjointUnion
      (((RawConstellation.ofList [listStar [leafRay (1, [.left])]]).disjointUnion
        ((emptyConstellation signature).disjointUnion
          ((RawConstellation.ofList [listStar [leafRay (1, [.right])]]).disjointUnion
            (emptyConstellation signature)))).disjointUnion (emptyConstellation signature)) :=
  rfl

end TranscendentalSyntax.MLL.LocatedSwitchingTestsExamples
