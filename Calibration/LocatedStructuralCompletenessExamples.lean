import Calibration.LocatedSwitchingTestsExamples
import TranscendentalSyntax.LocatedStructuralCompleteness

/-!
# A basis with both conditions, and a wrong linking rejected by a switching test

A calibration of `LocatedStructuralCompleteness` (#58, C3), in #292's linear base at the stable
sites (counting classes), on the library's ray-injective execution, which ES2022 Def 2.16 does
not ask for. A reconstruction (#58's evidence label 6), with the readings of
`LocatedStructuralCompleteness`, `LocatedSwitchingTests`, `LocatedBasis` and `AxiomRealisation`.

- **A located basis with both conditions** (`oneRayTests`, `oneRay`, `oneRayBasis`,
  `oneRayBasis_both`). `R_w = {∅, [+s(X)], [−s(X)]}^⊥⊥` at the address site `s` of each `w`, with
  #302's adapter by transpositions (`image_oneRay`). Both one-ray stars are members and tests
  (`single_oneRay`, `single_neg_oneRay`): `[−s(X)] ⊎ [+s(X)]` is linear at every site
  (`pair_linear`, #297's linked pair relocated), and two copies of one star have no link. So:
  - **connector-adequate** (`oneRayBasis_adequate`, from `[+s₀(X)] ∈ R₀` and `[+s₁(X)] ∈ R₁^⊥`
    by `connectorAdequate_of_siteStars`), so the axiom vehicle is in every `⟦⊢ Xᵢ, Xᵢ^⊥⟧`
    (`oneRayBasis_axiom`) and #306's η-expansion holds for every formula (`oneRayBasis_eta`);
  - **the atomic test condition** (`oneRayBasis_condition`, `[−s(X)] ∈ R ∩ R^⊥`), so #307's
    located Lemma 6.8 holds for every sequent and switching (`oneRayBasis_switchingTest`).
  This answers #307's open question: identity and the switching tests hold together over one
  located basis, so no incompatibility of the two conditions in this setting. #307's by-hand
  claim is now in Lean.
- **Real selected interaction** (`oneRay_interaction`): `[+s(X)] ∈ R_w` and `[−s(X)] ∈ R_w^⊥`
  are orthogonal through a selected link, `+s(X)` against `−s(X)`. #303's `posBasis` has none:
  a member of `P_w` and a test of it have no link at all (`posBasis_no_link`), which is why it is
  adequate and fails the condition. `R` is atom-insensitive by construction. That is a
  property of this basis, not a consequence of #304: #304 shows that even atom-dependent bases
  cannot use membership of the fixed connector `ξ` to reject cross-indexed axioms while accepting
  both matched ones, and proves no equality `Ω i w = Ω j w`.
- **ES2022 Example 6.10** (`Γ₆`, read in a render of page 56: `⊢ X₁^⊥ ⅋ X₂^⊥, X₁ ⊗ X₂`). Two
  axiom-only structures on its syntax trees (`wrong₆`, `right₆`, `wrong₆_right₆`, by `decide`):
  the wrong linking, the par's two leaves linked and the tensor's two leaves linked, is not well
  typed and not `CorrectMIX`; the correct one is both. Their stable vehicles (#294) are computed
  (`wrong₆_stableVehicle`, `right₆_stableVehicle`).
  - **The wrong vehicle fails every switching test** (`wrong_cyclic`): the tensor's test star
    `[−s_{1l}(X), −s_{1r}(X)]` and the axiom star `[+s_{1l}(X), +s_{1r}(X)]` are linked twice,
    a cycle. So it lies in no `⟦⊢ Γ₆⟧` over a basis with the atomic test condition
    (`wrong_not_mem`), neither `oneRayBasis` nor `negBasis` (`wrong_not_mem_oneRayBasis`,
    `wrong_not_mem_negBasis`). The cycle is the structure's switching cycle through the tensor;
    the rejection is structural: the tests do not see that the axioms join `X₁^⊥` to `X₂^⊥`.
  - **The correct η-expanded raw vehicle is accepted by `R`** (`right_mem_oneRayBasis`,
    `right_acyclic`): the η-expanded vehicle of `X₁^⊥ ⅋ X₂^⊥`, the union of its two link stars,
    lies in `⟦⊢ Γ₆⟧` over `R` and is acyclic with every switching test. That it is
    presentation-equivalent to `right₆`'s computed stable vehicle is by hand, so membership of the
    structure's actual vehicle is not Lean-proved here.

**By hand, not in Lean.** That `right₆`'s stable vehicle, one constellation of two stars, and
`etaVehicle`'s union of two one-star constellations are equivalent presentations, so that the
structure's own vehicle is in `⟦⊢ Γ₆⟧`; and that the located test's cycle is the switching
cycle of `wrong₆` (both are computed, the correspondence is not proved in general: see
`LocatedStructuralCompleteness` for where the bridge stops). Not treated: Thm 6.11 as printed,
typed completeness, soundness for axiom-only structures beyond η-expansion, cut, the normalising
bases.
-/

namespace TranscendentalSyntax.MLL.LocatedStructuralCompletenessExamples

open SourceStellar ProofStructure RelocationNaturalityExamples AxiomRealisationExamples
  LocatedSwitchingTestsExamples

/-! ## The linked pair at every address site -/

/-- **`[−s(X)] ⊎ [+s(X)]` is linear at every site**: #297's linked pair at `(0, ε)`
(`ContextualFresheningExamples.P_linear`), relocated. -/
theorem pair_linear (ℓ : StableSite) :
    linearBase ((single false ℓ).disjointUnion (single true ℓ)) := by
  have h := (SiteRelocation.linearConstellations_relocate_iff
    (ρ := SiteRelocation.swap RelocationNaturalityExamples.a ℓ)
    (SitePrefixed.of_locatedAt ContextualFresheningExamples.P_located)).mpr
    ContextualFresheningExamples.P_linear
  rwa [SiteRelocation.relocate_disjointUnion, relocate_single', relocate_single',
    SiteRelocation.swap_map_left] at h

theorem single_mem (b : Bool) (w : SequentVertex) :
    stableLocations.UniverseAt selectStable linearBase (addressSite w) (single b (.address w)) :=
  ⟨ContextualFresheningExamples.single_linear, single_locatedAt (L' := addressSite w) rfl⟩

theorem pair_mem (b : Bool) (w : SequentVertex) :
    stableLocations.UniverseAt selectStable linearBase (addressSite w)
      ((single b (.address w)).disjointUnion (single (!b) (.address w))) := by
  have hl : ∀ c c' : Bool, stableLocations.LocatedAt (addressSite w) selectStable
      ((single c (.address w)).disjointUnion (single c' (.address w))) := fun _ _ =>
    Locations.LocatedAt.disjointUnion (single_locatedAt (L' := addressSite w) rfl)
      (single_locatedAt (L' := addressSite w) rfl)
  cases b with
  | false => exact ⟨pair_linear _, hl _ _⟩
  | true =>
      exact ((Locations.isPole_universeAt baseUniverse_linearBase _).congr
        (RawConstellation.disjointUnion_comm _ _)).mp ⟨pair_linear _, hl _ _⟩

/-! ## The one-ray behaviour `{∅, [+s(X)], [−s(X)]}^⊥⊥` -/

/-- **`{∅, [+s(X)], [−s(X)]}`** at the address site of `w`. -/
def oneRayTests (w : SequentVertex) : PreBehaviour signature :=
  fun Φ => Φ = emptyConstellation signature ∨ Φ = single true (.address w) ∨
    Φ = single false (.address w)

theorem oneRayTests_mem {w : SequentVertex} :
    ∀ Φ, oneRayTests w Φ → stableLocations.UniverseAt selectStable linearBase (addressSite w) Φ
  | _, .inl rfl => (Locations.isPole_universeAt baseUniverse_linearBase _).hasEmptyTest.1
  | _, .inr (.inl rfl) => single_mem true w
  | _, .inr (.inr rfl) => single_mem false w

/-- **Each one-ray star is a test of the three**: with `∅` it is itself, with its copy it has no
link, and with the opposite star it is the linked pair. -/
theorem single_negTests (b : Bool) (w : SequentVertex) :
    negAt linearBase (addressSite w) (oneRayTests w) (single b (.address w)) := by
  have hP := Locations.isPole_universeAt (Λ := stableLocations) baseUniverse_linearBase
    (addressSite w)
  refine ⟨single_mem b w, ?_⟩
  rintro _ (rfl | rfl | rfl)
  · exact (hP.congr (RawConstellation.disjointUnion_empty_left _).symm).mp (single_mem b w)
  · cases b
    · exact pair_mem true w
    · exact double_mem rfl
  · cases b
    · exact double_mem rfl
    · exact pair_mem false w

/-- **The one-ray behaviour** `R_w = {∅, [+s(X)], [−s(X)]}^⊥⊥` at the address site of `w`. -/
def oneRay (w : SequentVertex) : IndexedBehaviour linearBase :=
  ⟨addressSite w, negAt linearBase (addressSite w) (negAt linearBase (addressSite w)
    (oneRayTests w)), isBehaviourAt_negAt fun _ h => h.1⟩

/-- **Its negation is `{∅, [+s(X)], [−s(X)]}^⊥`.** -/
theorem oneRay_neg (w : SequentVertex) :
    negAt linearBase (addressSite w) (oneRay w).carrier =
      negAt linearBase (addressSite w) (oneRayTests w) :=
  negAt_negAt baseUniverse_linearBase (isBehaviourAt_negAt oneRayTests_mem)

/-- **Both one-ray stars are members**: `[±s(X)] ∈ R_w`. -/
theorem single_oneRay (b : Bool) (w : SequentVertex) :
    (oneRay w).carrier (single b (.address w)) := by
  have hP := Locations.isPole_universeAt (Λ := stableLocations) baseUniverse_linearBase
    (addressSite w)
  refine ⟨single_mem b w, fun t ht => (hP.congr (RawConstellation.disjointUnion_comm _ _)).mp
    (ht.2 _ ?_)⟩
  cases b
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)

/-- **And both are tests**: `[±s(X)] ∈ R_w^⊥`. So `[+s(X)]` and `[−s(X)]` are each in
`R_w ∩ R_w^⊥`. -/
theorem single_neg_oneRay (b : Bool) (w : SequentVertex) :
    (oneRay w).neg.carrier (single b (.address w)) := by
  show negAt linearBase (addressSite w) (oneRay w).carrier _
  rw [oneRay_neg]
  exact single_negTests b w

/-- **The relocation of the empty constellation is empty.** -/
theorem relocate_empty (ρ : SiteRelocation) :
    ρ.relocate (emptyConstellation signature) = emptyConstellation signature := rfl

/-- **Relocation sends `R` at `w` to `R` at `w'`**, as for #303's `P`. -/
theorem image_oneRay (ρ : SiteRelocation) {w w' : SequentVertex}
    (h : ρ.map (.address w) = .address w') :
    PreBehaviour.image ρ.relocate (oneRay w).carrier = (oneRay w').carrier := by
  show PreBehaviour.image ρ.relocate (negAt linearBase (addressSite w)
      (negAt linearBase (addressSite w) (oneRayTests w))) = negAt linearBase (addressSite w')
      (negAt linearBase (addressSite w') (oneRayTests w'))
  rw [SiteRelocation.image_negAt ρ (fun _ hZ => SiteRelocation.linearConstellations_relocate_iff hZ)
      (fun Φ hΦ => SitePrefixed.of_locatedAt hΦ.1.2),
    SiteRelocation.image_negAt ρ (fun _ hZ => SiteRelocation.linearConstellations_relocate_iff hZ)
      (fun Φ hΦ => SitePrefixed.of_locatedAt (oneRayTests_mem Φ hΦ).2),
    imageSites_addressSite h]
  have hT : PreBehaviour.image ρ.relocate (oneRayTests w) = oneRayTests w' := by
    funext Φ
    apply propext
    constructor
    · rintro ⟨_, (rfl | rfl | rfl), rfl⟩
      · exact .inl (relocate_empty ρ)
      · exact .inr (.inl (by rw [relocate_single', h]))
      · exact .inr (.inr (by rw [relocate_single', h]))
    · rintro (rfl | rfl | rfl)
      · exact ⟨_, .inl rfl, relocate_empty ρ⟩
      · exact ⟨_, .inr (.inl rfl), by rw [relocate_single', h]⟩
      · exact ⟨_, .inr (.inr rfl), by rw [relocate_single', h]⟩
  rw [hT]

/-- **The basis `R` at every address**, with #302's adapter by transpositions. -/
def oneRayBasis : LocatedBasis linearBase where
  behaviour _ w := oneRay w
  sites_eq _ _ := rfl
  adapter _ w w' := ⟨SiteRelocation.swap (.address w) (.address w'),
    SiteRelocation.swap_map_left _ _,
    (image_oneRay _ (SiteRelocation.swap_map_left _ _)).symm⟩

/-! ## Both conditions -/

/-- **`R` has the atomic test condition**: `[−s_w(X)] ∈ R_w ∩ R_w^⊥`. -/
theorem oneRayBasis_condition : oneRayBasis.AtomicTestCondition :=
  fun _ w => ⟨single_neg_oneRay false w, single_oneRay false w⟩

/-- **So the located Lemma 6.8 holds over `R`**, for every sequent and every switching. -/
theorem oneRayBasis_switchingTest (Γ : List Formula) (ϕ : Switching) :
    (oneRayBasis.sequent Γ).neg.carrier (switchingTest Γ ϕ) :=
  oneRayBasis.switchingTest_mem_of_condition oneRayBasis_condition Γ ϕ

/-- **`R` is connector-adequate**: `[+s₀(X)] ∈ R₀` and `[+s₁(X)] ∈ R₁^⊥`
(`connectorAdequate_of_siteStars`). -/
theorem oneRayBasis_adequate (i : Nat) :
    ConnectorAdequate (oneRayBasis.behaviour i (0, [])).carrier
      (oneRayBasis.behaviour i (1, [])).carrier :=
  connectorAdequate_of_siteStars (single_oneRay true (0, [])) (single_neg_oneRay true (1, []))

/-- **The axiom vehicle lies in `R`'s axiom**, for every atom. -/
theorem oneRayBasis_axiom (i : Nat) :
    (oneRayBasis.sequent [.atom i, .negAtom i]).carrier axiomVehicle :=
  (oneRayBasis.axiomVehicle_mem_iff i).mpr (oneRayBasis_adequate i)

/-- **So η-expansion holds over `R` for every formula** (#306's `etaVehicle_mem_of_root`). -/
theorem oneRayBasis_eta (A : Formula) :
    (oneRayBasis.sequent [A, A.dual]).carrier (etaVehicle A (0, []) (1, [])) :=
  oneRayBasis.etaVehicle_mem_of_root oneRayBasis_axiom A

/-- **One basis with both conditions**: connector adequacy at every atom and the atomic test
condition. -/
theorem oneRayBasis_both :
    (∀ i, ConnectorAdequate (oneRayBasis.behaviour i (0, [])).carrier
      (oneRayBasis.behaviour i (1, [])).carrier) ∧ oneRayBasis.AtomicTestCondition :=
  ⟨oneRayBasis_adequate, oneRayBasis_condition⟩

/-! ## Selected interaction -/

/-- **`R` accepts a union with a link**: `[+s(X)] ∈ R_w`, `[−s(X)] ∈ R_w^⊥`, their union lies in
`𝒰` at `s` (so they are orthogonal), and it has a selected link, `+s(X)` against `−s(X)`. -/
theorem oneRay_interaction (w : SequentVertex) :
    (oneRay w).carrier (single true (.address w)) ∧
      (oneRay w).neg.carrier (single false (.address w)) ∧
      stableLocations.UniverseAt selectStable linearBase (addressSite w)
        ((single true (.address w)).disjointUnion (single false (.address w))) ∧
      Nonempty (DependencyEdge ((single true (.address w)).disjointUnion
        (single false (.address w))) selectStable) := by
  refine ⟨single_oneRay true w, single_neg_oneRay false w, pair_mem true w, ?_⟩
  obtain ⟨d, -, -⟩ := DependencyDart.exists_of_linked
    (R := (single true (.address w)).disjointUnion (single false (.address w)))
    (a := (0, 0)) (b := (1, 0)) (v := stableRay true (.address w))
    (w := stableRay false (.address w)) rfl rfl
    ((dual_stableRay_iff (A := selectStable)).mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl⟩)
  exact ⟨d.link⟩

/-- **`posBasis` has none**: a member of `P_w` and a test of it have no link at all, both having
positive selected rays only. -/
theorem posBasis_no_link (w : SequentVertex) {a t : RawConstellation signature}
    (ha : (positive w).carrier a) (ht : (positive w).neg.carrier t) :
    DependencyEdge (a.disjointUnion t) selectStable → False := by
  have hsa := (positive_iff.mp ha).2
  have hst : Signed true t := signed_of_double ht.1.2 (ht.2 _ (positive_double w)).1.2.1
  exact fun d => (Signed.disjointUnion hsa hst).not_dual (Signed.disjointUnion hsa hst)
    d.left d.right d.dual

/-! ## ES2022 Example 6.10: a wrong linking and a correct one -/

/-- **The sequent `⊢ X₁^⊥ ⅋ X₂^⊥, X₁ ⊗ X₂`** of ES2022 Example 6.10 (polarities read in a render
of page 56). -/
def Γ₆ : List Formula := [.par (.negAtom 1) (.negAtom 2), .tensor (.atom 1) (.atom 2)]

/-- It is `⊢ A, A^⊥` for `A = X₁^⊥ ⅋ X₂^⊥`. -/
theorem Γ₆_eq :
    Γ₆ = [.par (.negAtom 1) (.negAtom 2), (Formula.par (.negAtom 1) (.negAtom 2)).dual] :=
  rfl

/-- The labels: `0 : X₁^⊥`, `1 : X₂^⊥`, `2 : X₁`, `3 : X₂`, the par `4` and the tensor `5`. -/
def label₆ (v : Fin 6) : Formula :=
  if v.val = 0 then .negAtom 1 else if v.val = 1 then .negAtom 2 else if v.val = 2 then .atom 1
  else if v.val = 3 then .atom 2 else if v.val = 4 then .par (.negAtom 1) (.negAtom 2)
  else .tensor (.atom 1) (.atom 2)

/-- **The wrong linking** of Example 6.10: the par's two leaves linked together, and the
tensor's. -/
def wrong₆ : ProofStructure 6 where
  live := [0, 1, 2, 3, 4, 5]
  axioms := [(0, 1), (2, 3)]
  tensors := [⟨5, 2, 3⟩]
  pars := [⟨4, 0, 1⟩]
  cuts := []

/-- **The correct linking**: `X₁` with `X₁^⊥`, `X₂` with `X₂^⊥`, the positive atom first. -/
def right₆ : ProofStructure 6 where
  live := [0, 1, 2, 3, 4, 5]
  axioms := [(2, 0), (3, 1)]
  tensors := [⟨5, 2, 3⟩]
  pars := [⟨4, 0, 1⟩]
  cuts := []

/-- **Both are well formed and cut-free, with the conclusions `Γ₆`.** The wrong one is not well
typed (its axioms join `X₁^⊥` to `X₂^⊥` and `X₁` to `X₂`), and not MLL+MIX-correct: the tensor and
its two linked leaves make a cycle in every switching graph. The right one is well typed and
MLL+MIX-correct. -/
theorem wrong₆_right₆ :
    wrong₆.WellFormed = true ∧ wrong₆.conclusions.map label₆ = Γ₆ ∧
      wrong₆.WellTyped label₆ = false ∧ wrong₆.CorrectMIX = false ∧
    right₆.WellFormed = true ∧ right₆.conclusions.map label₆ = Γ₆ ∧
      right₆.WellTyped label₆ = true ∧ right₆.CorrectMIX = true := by
  decide

/-- **The wrong linking's vehicle**, at the stable sites: `[+s_{0l}(X), +s_{0r}(X)]` and
`[+s_{1l}(X), +s_{1r}(X)]`. -/
def wrongVehicle : RawConstellation signature :=
  RawConstellation.ofList [linkStar (0, [.left]) (0, [.right]), linkStar (1, [.left]) (1, [.right])]

theorem wrong₆_addresses :
    wrong₆.address? 0 = some (4, [.left]) ∧ wrong₆.address? 1 = some (4, [.right]) ∧
      wrong₆.address? 2 = some (5, [.left]) ∧ wrong₆.address? 3 = some (5, [.right]) ∧
      wrong₆.conclusions = [4, 5] := by
  decide

/-- **It is #294's stable vehicle of the wrong linking.** -/
theorem wrong₆_stableVehicle : wrong₆.stableVehicle? = some wrongVehicle := by
  obtain ⟨h0, h1, h2, h3, hc⟩ := wrong₆_addresses
  simp only [stableVehicle?, stableAxiomStar?, show wrong₆.axioms = [(0, 1), (2, 3)] from rfl,
    List.mapM_cons, List.mapM_nil, h0, h1, h2, h3]
  simp only [addressSiteOf, hc]
  rfl

/-- **The correct linking's stable vehicle**: `[+s_{1l}(X), +s_{0l}(X)]` and
`[+s_{1r}(X), +s_{0r}(X)]`, the stars of `right_mem_oneRayBasis`'s η-expanded vehicle in one
list. -/
theorem right₆_stableVehicle :
    right₆.stableVehicle? = some (RawConstellation.ofList
      [linkStar (1, [.left]) (0, [.left]), linkStar (1, [.right]) (0, [.right])]) := by
  have h : right₆.address? 0 = some (4, [.left]) ∧ right₆.address? 1 = some (4, [.right]) ∧
      right₆.address? 2 = some (5, [.left]) ∧ right₆.address? 3 = some (5, [.right]) ∧
      right₆.conclusions = [4, 5] := by
    decide
  obtain ⟨h0, h1, h2, h3, hc⟩ := h
  simp only [stableVehicle?, stableAxiomStar?, show right₆.axioms = [(2, 0), (3, 1)] from rfl,
    List.mapM_cons, List.mapM_nil, h0, h1, h2, h3]
  simp only [addressSiteOf, hc]
  rfl

/-- **Every switching test of `Γ₆` meets the wrong vehicle in a cycle**: the tensor's test star
`[−s_{1l}(X), −s_{1r}(X)]` and the axiom star `[+s_{1l}(X), +s_{1r}(X)]` are linked twice. -/
theorem wrong_cyclic (ϕ : Switching) :
    ¬ DependencyAcyclic (wrongVehicle.disjointUnion (switchingTest Γ₆ ϕ)) selectStable :=
  not_dependencyAcyclic_of_parallel (i := 2) (j := 3) (p := 0) (p' := 1) (q := 0) (q' := 1)
    (v := stableRay true (.address (1, [.left]))) (w := stableRay false (.address (1, [.left])))
    (w' := stableRay false (.address (1, [.right])))
    (v' := stableRay true (.address (1, [.right]))) (by decide) rfl rfl
    ((dual_stableRay_iff (A := selectStable)).mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl⟩) rfl rfl
    ((dual_stableRay_iff (A := selectStable)).mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl⟩)

/-- **So the wrong vehicle is in no interpretation of `Γ₆` over a basis with the atomic test
condition** (`LocatedBasis.not_mem_of_cyclic`). -/
theorem wrong_not_mem (Ω : LocatedBasis linearBase) (hΩ : Ω.AtomicTestCondition) :
    ¬ (Ω.sequent Γ₆).carrier wrongVehicle :=
  Ω.not_mem_of_cyclic Γ₆ (fun c _ => Ω.atomicTests_of_condition hΩ c.1 _)
    (wrong_cyclic fun _ => false)

theorem wrong_not_mem_oneRayBasis : ¬ (oneRayBasis.sequent Γ₆).carrier wrongVehicle :=
  wrong_not_mem oneRayBasis oneRayBasis_condition

theorem wrong_not_mem_negBasis : ¬ (negBasis.sequent Γ₆).carrier wrongVehicle :=
  wrong_not_mem negBasis negBasis_condition

/-- **The correct linking's vehicle is in `R`'s interpretation**: it is the η-expanded vehicle of
`A = X₁^⊥ ⅋ X₂^⊥` (`oneRayBasis_eta`), `[+s_{1l}(X), +s_{0l}(X)] ⊎ [+s_{1r}(X), +s_{0r}(X)]`. -/
theorem right_mem_oneRayBasis :
    (oneRayBasis.sequent Γ₆).carrier
      ((linkVehicle (1, [.left]) (0, [.left])).disjointUnion
        (linkVehicle (1, [.right]) (0, [.right]))) :=
  oneRayBasis_eta (.par (.negAtom 1) (.negAtom 2))

/-- **And it passes every switching test**, over `R`. -/
theorem right_acyclic (ϕ : Switching) :
    DependencyAcyclic (((linkVehicle (1, [.left]) (0, [.left])).disjointUnion
        (linkVehicle (1, [.right]) (0, [.right]))).disjointUnion (switchingTest Γ₆ ϕ))
      selectStable :=
  oneRayBasis.vehicle_switchingTest_acyclic_of_condition oneRayBasis_condition Γ₆
    right_mem_oneRayBasis ϕ

end TranscendentalSyntax.MLL.LocatedStructuralCompletenessExamples
