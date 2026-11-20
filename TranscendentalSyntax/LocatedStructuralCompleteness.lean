import TranscendentalSyntax.LocatedSwitchingTests

/-!
# A vehicle in a located interpretation passes every switching test

The step of #58's C3 programme after #307: a necessary condition toward the structural half of
ES2022 Thm 6.11 (completeness for MLL+MIX, rendered page 56), read over #302's located bases. What
is proved is one-way: membership implies acyclicity with every located switching test
(test-soundness), with one explicit wrong-link rejection in the calibration. Thm 6.11 concludes,
from any proof-like member of a specified sequent, that a corresponding proof-net exists; that is
not proved here. This module is a reconstruction
(#58's evidence label 6), on the library's ray-injective execution, which ES2022 Def 2.16 does not
ask for, at the stable sites (`stableLocations`, `selectStable`), in #292's linear base
(`linearBase`: finite support, at most one partner for each ray, finitely many correct saturated
classes; the counting-classes reading), with #307's located switching tests (`switchingTest`) and
its atomic test condition. It is not the sources' semantics, and not an instance of a printed
result.

**The source.** Thm 6.11's proof takes a proof-like `Φ ∈ ⟦⊢ Γ⟧_Ω` (Def 6.9: binary stars linking
the atoms of `Γ`), uses Lemma 6.8 to get `Test(⊢ Γ)^ϕ ⊥ Φ` for every switching `ϕ`, "excluding
wrong linking", and concludes by Cor 4.32 that the structure is acyclic.

**What is proved in Lean.**
- **Every switching test** (`LocatedBasis.vehicle_switchingTest_universeAt`,
  `LocatedBasis.vehicle_switchingTest_acyclic`,
  `LocatedBasis.vehicle_switchingTest_acyclic_of_condition`):
  under the atomic test condition at the leaves of `Γ`, for any constellation `V` in
  `⟦⊢ Γ⟧_Ω` and any switching `ϕ`, `V ⊎ Test(⊢ Γ)^ϕ` lies in `𝒰` at the sequent's sites, so its
  dependency graph is acyclic. This is the located Lemma 6.8 (#307's `switchingTest_mem`) read by
  symmetry: `V ⊥ Test^ϕ` for every `ϕ`. No hypothesis on `V`: proof-likeness is not used.
- **The contrapositive** (`LocatedBasis.not_mem_of_cyclic`): a cycle of `V ⊎ Test(⊢ Γ)^ϕ` for one
  `ϕ` excludes `V` from `⟦⊢ Γ⟧_Ω`; with `not_dependencyAcyclic_of_parallel` (two stars linked
  twice make a closed walk of length two), this rejects concrete wrong linkings
  (`LocatedStructuralCompletenessExamples`, `Calibration`).
- **Connector adequacy from two one-ray stars** (`connectorAdequate_of_siteStars`): if
  `[+s₀(X)] ∈ A` and `[+s₁(X)] ∈ B^⊥`, then `A` and `B` are connector-adequate (#303), by #307's
  `universeAt_joined`. This is the sufficiency half of #303's by-hand criterion, now a theorem;
  the calibration uses it for a basis with both conditions.

**Structural, blind to labels.** The tests see the shape of `Γ` only (`switchingTest_sameShape`,
for `SequentSameShape`): a vehicle in `⟦⊢ Γ⟧_Ω` is acyclic with the tests of every `⊢ Δ` of the
same connectives and leaf polarities, whatever its atoms
(`LocatedBasis.vehicle_switchingTest_acyclic_sameShape`). So what this gives is MLL+MIX
correctness of the linking (acyclicity under switchings, not connectedness), not typed
completeness: whether the axioms match atoms is the syntax's (#304, #306).

**Where the bridge to the library's criterion stops.** The library's correctness bridge is about
a proof-structure's own test: `ProofStructure.correctMIX_iff_orthogonalFinClasses` (#240, Cor
4.32's first point over all switchings, counting classes, for well-formed, well-typed, cut-free
structures) and #294's `ProofStructure.finiteClasses_stable_iff` carry finitely many classes of
`test? ϕ ⊎ testVehicle?` to the stable test and vehicle `stableTest? ϕ ⊎ stableVehicle?`. Its
stars have position-site rays, one for each link of the switched syntax forest, and roots. #307's
located test is a different, reconstructed test: one star for each component of the switched
syntax forest, with address-site rays only and no roots. It is related to the library's
`sequentTest` by execution with adapters, not up to presentation, and nothing here proves that
`V ⊎ Test(⊢ Γ)^ϕ` is acyclic exactly when `stableTest? ϕ ⊎ stableVehicle?` is: that is the
contraction of each switched component, a tree, to one star, together with the match of the
structure's par list with a switching on addresses and of its conclusions with `Γ`. This module proves
acyclicity against every located test only. The bridge is #314's `LocatedSwitchingBridge`: by
the contraction lemma (`DependencyContraction`), acyclicity with every located test gives
`CorrectMIX` for a well-formed, cut-free, well-typed structure whose stable vehicle is `V`
(`LocatedBasis.correctMIX_of_mem`). Building such a structure from an arbitrary proof-like `V`
(Def 6.9), and the converse direction, are not proved there. ES2022's Thm 4.31 is not formalised as printed
either (the blueprint's §4.3 entry).

**What is not claimed.** Thm 6.11 as printed (it asks for an MLL+MIX proof-net of vehicle `Φ`),
typed completeness, the normalising bases, `⊥^1` or `⊥^R`, sets of entries, and soundness for
axiom-only structures beyond #306's η-expansion. Nothing here is an instance of ES2022 Lemma 6.8,
Thm 6.11 or another printed result.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-- **Two parallel links make a cycle**: if the stars `i` and `j` are linked twice, from two
distinct positions of `i`, the dependency graph has a closed walk of length two, along the first
link and back along the second. -/
theorem not_dependencyAcyclic_of_parallel {R : RawConstellation σ} {S : Bool → Nat → Prop}
    {i j p q p' q' : Nat} {v w v' w' : Term σ} (hp : p ≠ p')
    (h₁ : R.rayRef i p = some v) (h₂ : R.rayRef j q = some w) (hd : Dual S v w)
    (h₃ : R.rayRef j q' = some w') (h₄ : R.rayRef i p' = some v') (hd' : Dual S w' v') :
    ¬ DependencyAcyclic R S := fun h => by
  obtain ⟨d, e₁, e₂⟩ := DependencyDart.exists_of_linked (a := (i, p)) (b := (j, q)) h₁ h₂ hd
  obtain ⟨d', e₃, e₄⟩ := DependencyDart.exists_of_linked (a := (j, q')) (b := (i, p')) h₃ h₄ hd'
  have t₁ : d.tail = i := congrArg Prod.fst e₁
  have t₂ : d.head = j := congrArg Prod.fst e₂
  have t₃ : d'.tail = j := congrArg Prod.fst e₃
  have t₄ : d'.head = i := congrArg Prod.fst e₄
  refine h d d' (.cons (by rw [t₃, t₂]) (fun hr => hp ?_) (.single d')) (by rw [t₄, t₁])
  have := (DependencyDart.reverses_iff.mp hr).2
  rw [e₄, e₁] at this
  exact (congrArg Prod.snd this).symm

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## Connector adequacy from two one-ray stars -/

/-- **The one-ray star `[±ℓ(X)]`**, as a constellation. -/
def siteStar (b : Bool) (ℓ : StableSite) : RawConstellation signature :=
  RawConstellation.ofList [unaryStar (stableRay b ℓ)]

theorem atomTest_eq_siteStar (w : SequentVertex) : atomTest w = siteStar false (.address w) := rfl

theorem listStar_pair (r s : Term signature) : listStar [r, s] = binaryStar r s := by
  unfold listStar binaryStar
  congr
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- **Connector adequacy from two one-ray stars**: if `[+s₀(X)] ∈ A` and `[+s₁(X)] ∈ B^⊥` (taken
at `s₁`), then `A` and `B` are connector-adequate. A test `a` of `A` is linear with `[+s₀(X)]`,
a member `b` of `B` with `[+s₁(X)]`, and joining them through one star keeps them linear
(`universeAt_joined`). The sufficiency half of #303's by-hand criterion. -/
theorem connectorAdequate_of_siteStars {A B : PreBehaviour signature}
    (hA : A (siteStar true (axiomSite 0)))
    (hB : negAt linearBase (addressSite (1, [])) B (siteStar true (axiomSite 1))) :
    ConnectorAdequate A B := by
  intro a ha b hb
  have hP₀ := Locations.isPole_universeAt (Λ := stableLocations) baseUniverse_linearBase
    (addressSite (0, []))
  have hP₁ := Locations.isPole_universeAt (Λ := stableLocations) baseUniverse_linearBase
    (addressSite (1, []))
  have h₁ : stableLocations.UniverseAt selectStable linearBase (addressSite (0, []))
      (joined a (emptyConstellation signature) [stableRay true (axiomSite 0)]) := by
    refine (hP₀.congr ?_).mp (ha.2 _ hA)
    unfold joined
    rw [listStar_singleton]
    exact (RawConstellation.disjointUnion_comm _ a).trans
      ((RawConstellation.disjointUnion_empty_right a).symm.disjointUnion
        (RawConstellation.PresentationEquiv.refl _))
  have h₂ : stableLocations.UniverseAt selectStable linearBase (addressSite (1, []))
      (joined (emptyConstellation signature) b [stableRay true (axiomSite 1)]) := by
    refine (hP₁.congr ?_).mp (hB.2 b hb)
    unfold joined
    rw [listStar_singleton]
    exact (RawConstellation.disjointUnion_empty_left b).symm.disjointUnion
      (RawConstellation.PresentationEquiv.refl _)
  have hj := universeAt_joined axiomSites_apart h₁ h₂
  unfold joined at hj
  rw [show [stableRay true (axiomSite 0)] ++ [stableRay true (axiomSite 1)] =
    [stableRay true (axiomSite 0), stableRay true (axiomSite 1)] from rfl, listStar_pair] at hj
  exact hj.1

/-! ## A vehicle in the interpretation passes every switching test -/

/-- **Two sequents of the same shape**: conclusion by conclusion, the same connectives and leaf
polarities (#306's `SameShape`), whatever the atoms. -/
def SequentSameShape : List Formula → List Formula → Prop
  | [], [] => True
  | C :: Γ, D :: Δ => LocatedBasis.SameShape C D ∧ SequentSameShape Γ Δ
  | _, _ => False

theorem conclusionsTest_sameShape (ϕ : Switching) :
    ∀ (Γ Δ : List Formula) (k : Nat), SequentSameShape Γ Δ →
      conclusionsTest ϕ (LocatedBasis.indexed Γ k) = conclusionsTest ϕ (LocatedBasis.indexed Δ k)
  | [], [], _, _ => rfl
  | C :: Γ, D :: Δ, k, ⟨hC, h⟩ => by
      simp only [LocatedBasis.indexed, conclusionsTest]
      rw [locatedTest_sameShape ϕ _ hC, conclusionsTest_sameShape ϕ Γ Δ (k + 1) h]

/-- **The located tests of two sequents of the same shape are equal.** -/
theorem switchingTest_sameShape (ϕ : Switching) {Γ Δ : List Formula} (h : SequentSameShape Γ Δ) :
    switchingTest Γ ϕ = switchingTest Δ ϕ :=
  conclusionsTest_sameShape ϕ Γ Δ 0 h

namespace LocatedBasis

variable (Ω : LocatedBasis linearBase)

/-- **A vehicle in the interpretation passes every switching test** (the step of ES2022 Thm 6.11's
proof that uses Lemma 6.8, located): under the atomic test condition at the leaves of `Γ`, if `V`
lies in `⟦⊢ Γ⟧`, then for every switching `ϕ` the union `V ⊎ Test(⊢ Γ)^ϕ` lies in `𝒰` at the
sequent's sites: it is linear, so its dependency graph is acyclic. By the located Lemma 6.8
(`switchingTest_mem`) and the definition of the negation. -/
theorem vehicle_switchingTest_universeAt (Γ : List Formula)
    (h : ∀ c ∈ indexed Γ 0, Ω.AtomicTests c.1 (c.2, [])) {V : RawConstellation signature}
    (hV : (Ω.sequent Γ).carrier V) (ϕ : Switching) :
    stableLocations.UniverseAt selectStable linearBase (Ω.sequent Γ).sites
      (V.disjointUnion (switchingTest Γ ϕ)) :=
  (Ω.switchingTest_mem Γ ϕ h).2 V hV

/-- **So its dependency graph with every switching test is acyclic.** -/
theorem vehicle_switchingTest_acyclic (Γ : List Formula)
    (h : ∀ c ∈ indexed Γ 0, Ω.AtomicTests c.1 (c.2, [])) {V : RawConstellation signature}
    (hV : (Ω.sequent Γ).carrier V) (ϕ : Switching) :
    DependencyAcyclic (V.disjointUnion (switchingTest Γ ϕ)) selectStable :=
  Locations.LinearAt.dependencyAcyclic (Ω.vehicle_switchingTest_universeAt Γ h hV ϕ)

/-- **The contrapositive: a cycle with one switching test excludes the vehicle.** Under the atomic
test condition at the leaves of `Γ`, if `V ⊎ Test(⊢ Γ)^ϕ` has a cycle for some `ϕ`, then `V` is
not in `⟦⊢ Γ⟧`. -/
theorem not_mem_of_cyclic (Γ : List Formula)
    (h : ∀ c ∈ indexed Γ 0, Ω.AtomicTests c.1 (c.2, [])) {V : RawConstellation signature}
    {ϕ : Switching} (hc : ¬ DependencyAcyclic (V.disjointUnion (switchingTest Γ ϕ)) selectStable) :
    ¬ (Ω.sequent Γ).carrier V :=
  fun hV => hc (Ω.vehicle_switchingTest_acyclic Γ h hV ϕ)

/-- **For a basis with the atomic test condition**, every vehicle of every sequent's
interpretation is acyclic with every switching test. -/
theorem vehicle_switchingTest_acyclic_of_condition (hΩ : Ω.AtomicTestCondition)
    (Γ : List Formula) {V : RawConstellation signature} (hV : (Ω.sequent Γ).carrier V)
    (ϕ : Switching) : DependencyAcyclic (V.disjointUnion (switchingTest Γ ϕ)) selectStable :=
  Ω.vehicle_switchingTest_acyclic Γ (fun c _ => Ω.atomicTests_of_condition hΩ c.1 _) hV ϕ

/-- **Blind to labels**: for a basis with the condition, a vehicle in the interpretation of `⊢ Γ`
is acyclic with the switching tests of every `⊢ Δ` of the same shape, whatever its atoms. -/
theorem vehicle_switchingTest_acyclic_sameShape (hΩ : Ω.AtomicTestCondition)
    {Γ Δ : List Formula} (hΓ : SequentSameShape Γ Δ) {V : RawConstellation signature}
    (hV : (Ω.sequent Γ).carrier V) (ϕ : Switching) :
    DependencyAcyclic (V.disjointUnion (switchingTest Δ ϕ)) selectStable :=
  switchingTest_sameShape ϕ hΓ ▸ Ω.vehicle_switchingTest_acyclic_of_condition hΩ Γ hV ϕ

end LocatedBasis

end TranscendentalSyntax.MLL
