import TranscendentalSyntax.IndexedBehaviours

/-!
# Associativity of the indexed connectives from eliminable foreign sites

The gate that #299's review (section 2) set for #58's C3 programme: derive `IndexedBehaviours`'
hypotheses `hAB` and `hBC` of `tensorAt_assoc` from an admissibility condition, or refute them.
This module is a reconstruction (#58's evidence label 6), on the library's ray-injective execution,
which ES2022 Def 2.16 does not ask for; it is not the sources' semantics.

**The condition** (`SitesEliminable U M L`, for `M ⊆ L`): every member `τ` of `𝒰_L` has a member
`σ` of `𝒰_M` that every member `Φ` of `𝒰_M` meets as it meets `τ`, `U (Φ ⊎ τ) ↔ U (Φ ⊎ σ)`. It is
a property of the base `U` and of the two sets of sites alone, not of behaviours: the rays of a
test at sites outside `M` can be compiled away against what lives at `M`. `ForeignSitesEliminable`
asks it for every pair `M ⊆ L`. It holds for `L = M` (`sitesEliminable_refl`). It is a sufficient
condition, stronger than associativity needs (which is `hAB` and `hBC` for the specific pre-tensors),
with no instance proved for the bases the library uses; it is not proposed as an invariant of the
actual semantics.

**Results, for any base** (`PreBehaviour.BaseUniverse`):
- **Closures extend** (`biorthogonalIn_extend`): under `SitesEliminable U M L`, the closure of any
  pre-behaviour of `𝒰_M` taken at `M` lies in its closure taken at `L`. With
  `biorthogonalIn_restrict` (#299), the closure at `M` is then exactly the part at `M` of the
  closure at `L`. So `tensorAt_subset_closure` gives `hAB` and `hBC`.
- **Associativity** (`tensorAt_assoc'`, `parAt_assoc'`, ES2022 Prop 5.17(2) and Remark 5.19 in this
  reconstruction): for behaviours at `L₁`, `L₂`, `L₃` with `L₁, L₂` and `L₂, L₃` apart, when the
  base eliminates `L₃` from tests at `L₁ ∪ L₂ ∪ L₃` against `L₁ ∪ L₂`, and `L₁` against
  `L₂ ∪ L₃`. The bundled forms (`IndexedBehaviour.tensor_assoc`, `IndexedBehaviour.par_assoc`)
  take the three sets pairwise apart, as Prop 5.17's "pairwise disjoint" asks, which forming both
  outer bundled tensors needs, and `ForeignSitesEliminable`.
- **A closure in all sites, restricted** (`globalTensorAt`, `globalTensorAt_assoc`): the closure of
  `A ⊙ B` in `𝒰_⊤`, the members of the base located at any site, cut down to the constellations
  located at `L₁ ∪ L₂`. It is associative for behaviours at `L₁`, `L₂`, `L₃` with `L₁, L₂` and
  `L₂, L₃` apart, with no further hypothesis, by #288's steps in the one pole `𝒰_⊤`. It lies in
  `tensorAt` (`globalTensorAt_subset_tensorAt`), and equals it when `L₁ ∪ L₂` is eliminable from
  `⊤` (`tensorAt_eq_globalTensorAt`). It is a candidate construction, not adopted: it need not be a
  behaviour relative to `𝒰_{L₁ ∪ L₂}`, and a negation that keeps it closed would be taken in `𝒰_⊤`,
  which plausibly brings back #298's crossed tests, against which the global par fails MIX
  (`ParDisjointnessExamples.mix_fails_classes`). That is a motivated obstruction, not a theorem
  ruling out every fixed-pole, context-indexed interpretation: it is kept as a comparison, not a
  replacement architecture or a no-go result. Both constructions agree where foreign sites are
  eliminable.
- **A unit-correspondence gap** (`oneAt_none`, `bottomAt_none`). ES2022 Def 5.25 defines
  `1 := {∅}`, the singleton (Prop 5.24 says it is a behaviour), and Def 5.28 defines `⊥ := 1^⊥`.
  If one tries to reconstruct the singleton unit by its biorthogonal closure in the new empty-site
  universe `𝒰_∅`, the result is `unitAt U = 𝒰_∅` (`negAt_none`), and its local negation is `𝒰_∅`
  too. `𝒰_∅` can have nonempty members (`IndexedAssociativityExamples.unitAt_ne_one`, counting
  classes), so it is not `{∅}` in general, and both local units collapse. This shows a gap in source
  correspondence, not a source identity: these are not Defs 5.25 and 5.28 as printed, nor ES2022's
  separate claim about the units in the `⊥^R` setting.

**Status of the condition.** It is not a consequence of the axioms of a base:
`IndexedAssociativityExamples` (`Calibration`) gives a base, for the stable sites, in which `hAB`
fails for indexed behaviours at three pairwise apart single sites, associativity fails, and so
`SitesEliminable` fails. That base is not one the library uses. For the normalising constellations,
counting classes and on sets of entries under `hMGU`, whether `SitesEliminable`, or `hAB` itself,
holds is **not decided** here; no counterexample is known. By hand, not in Lean: a test may carry a
star at foreign sites that never closes into a saturated diagram (for example `[−ℓ(X), +k(X)]`
beside `[−k(X), +k(X), +k(X)]`, at a foreign `k`: every diagram through them has more `+k` than
`−k` rays) yet makes `ℓ` two-sided, so that diagrams with a free `+ℓ` ray stop being saturated.
Such a star is invisible to every member of `𝒰_M`, while a star at `M` that does the same can be
completed by some member of `𝒰_M`. So the iff form of the condition may fail for the normalising
base even if `hAB` holds; deciding either needs saturation without unique partners, which the
library's dependency-graph criterion (`RawConstellation.finiteClasses_iff_dependencyAcyclic`) does
not cover.

**What is not claimed.** No unconditional associativity for the library's bases; no monoidal or
`*`-autonomous structure; no instance of a printed result. ES2022's proof of Prop 5.17(2), "in the
same fashion", from the associativity of `⊎`, does not consider where the inner closure is taken,
and its premises (Def 5.14's disjointness through Def 3.15, not formalised) are not the apart sites
used here, so the theorems above are not instances of it. The generic results hold for any base;
the readings the library instantiates are counting classes and sets of entries under `hMGU`.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## Eliminable foreign sites -/

section Elimination

variable {U : PreBehaviour signature} {M L L₁ L₂ L₃ : StableSite → Prop}
  {A B C : PreBehaviour signature}

/-- **Foreign sites are eliminable from tests**, from `L` down to `M`: every member `τ` of `𝒰_L`
has a member `σ` of `𝒰_M` that every member of `𝒰_M` meets as it meets `τ`. -/
def SitesEliminable (U : PreBehaviour signature) (M L : StableSite → Prop) : Prop :=
  ∀ τ, stableLocations.UniverseAt selectStable U L τ →
    ∃ σ, stableLocations.UniverseAt selectStable U M σ ∧
      ∀ Φ, stableLocations.UniverseAt selectStable U M Φ →
        (U (Φ.disjointUnion τ) ↔ U (Φ.disjointUnion σ))

/-- **Foreign sites are eliminable for every pair `M ⊆ L`.** -/
def ForeignSitesEliminable (U : PreBehaviour signature) : Prop :=
  ∀ M L : StableSite → Prop, (∀ ℓ, M ℓ → L ℓ) → SitesEliminable U M L

/-- **No foreign site, nothing to eliminate.** -/
theorem sitesEliminable_refl (M : StableSite → Prop) : SitesEliminable U M M :=
  fun τ h => ⟨τ, h, fun _ _ => Iff.rfl⟩

variable (hU : PreBehaviour.BaseUniverse selectStable U)
include hU

/-- **Closures extend**: when foreign sites are eliminable from `L` to `M ⊆ L`, the closure at `M`
of a pre-behaviour of `𝒰_M` lies in its closure at `L`. A test `τ` at `L` gives a test `σ` at `M`
that meets each member of `𝒰_M` as `τ` does. -/
theorem biorthogonalIn_extend (hE : SitesEliminable U M L) (hML : ∀ ℓ, M ℓ → L ℓ)
    {X : PreBehaviour signature} (hX : ∀ Φ, X Φ → stableLocations.UniverseAt selectStable U M Φ)
    {Φ : RawConstellation signature} (h : negAt U M (negAt U M X) Φ) :
    negAt U L (negAt U L X) Φ := by
  refine ⟨Locations.UniverseAt.mono hML h.1, fun τ hτ => ?_⟩
  obtain ⟨σ, hσ, hiff⟩ := hE τ hτ.1
  have hσX : negAt U M X σ := ⟨hσ, fun x hx =>
    ⟨(hiff x (hX x hx)).mp (hτ.2 x hx).1, Locations.LocatedAt.disjointUnion (hX x hx).2 hσ.2⟩⟩
  have h₁ : U (Φ.disjointUnion σ) :=
    (hU.congr (RawConstellation.disjointUnion_comm σ Φ)).mp (h.2 σ hσX).1
  exact ⟨(hU.congr (RawConstellation.disjointUnion_comm Φ τ)).mp ((hiff Φ h.1).mpr h₁),
    Locations.LocatedAt.disjointUnion hτ.1.2 (Locations.LocatedAt.mono hML h.1.2)⟩

/-- **So the tensor at `L₁ ∪ L₂` lies in the closure at `L`**, the hypothesis `hAB` of
`tensorAt_assoc`, when `L₁ ∪ L₂` is eliminable from `L`. -/
theorem tensorAt_subset_closure (hE : SitesEliminable U (sitesUnion L₁ L₂) L)
    (h₁ : ∀ ℓ, L₁ ℓ → L ℓ) (h₂ : ∀ ℓ, L₂ ℓ → L ℓ) (hL : Apart L₁ L₂)
    (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable U L₁ Φ)
    (hB : ∀ Φ, B Φ → stableLocations.UniverseAt selectStable U L₂ Φ) :
    ∀ Φ, tensorAt U L₁ L₂ A B Φ → negAt U L (negAt U L (A.pretensor B)) Φ :=
  fun _ h => biorthogonalIn_extend hU hE (fun ℓ h => h.elim (h₁ ℓ) (h₂ ℓ))
    (Locations.pretensor_universeAt hU hL (fun _ => Or.inl) (fun _ => Or.inr) hA hB) h

/-- **Associativity of the indexed tensor** (ES2022 Prop 5.17(2), in this reconstruction), for
behaviours at `L₁`, `L₂`, `L₃` with `L₁, L₂` and `L₂, L₃` apart, when `L₁ ∪ L₂` and `L₂ ∪ L₃` are
eliminable from `L₁ ∪ L₂ ∪ L₃`: `tensorAt_assoc` with `hAB` and `hBC` from
`tensorAt_subset_closure`. -/
theorem tensorAt_assoc' (h₁₂ : Apart L₁ L₂) (h₂₃ : Apart L₂ L₃)
    (hA : IsBehaviourAt U L₁ A) (hB : IsBehaviourAt U L₂ B) (hC : IsBehaviourAt U L₃ C)
    (hE₁₂ : SitesEliminable U (sitesUnion L₁ L₂) (sitesUnion L₁ (sitesUnion L₂ L₃)))
    (hE₂₃ : SitesEliminable U (sitesUnion L₂ L₃) (sitesUnion L₁ (sitesUnion L₂ L₃))) :
    tensorAt U L₁ (sitesUnion L₂ L₃) A (tensorAt U L₂ L₃ B C) =
      tensorAt U (sitesUnion L₁ L₂) L₃ (tensorAt U L₁ L₂ A B) C :=
  tensorAt_assoc hU h₁₂ h₂₃ hA hB hC
    (tensorAt_subset_closure hU hE₁₂ (fun _ => Or.inl) (fun _ h => Or.inr (Or.inl h)) h₁₂
      hA.subset hB.subset)
    (tensorAt_subset_closure hU hE₂₃ (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h))
      h₂₃ hB.subset hC.subset)

/-- **Associativity of the indexed par**, under the same elimination, for any pre-behaviours of
`𝒰_{L₁}`, `𝒰_{L₂}`, `𝒰_{L₃}`: `parAt_assoc` with its hypotheses on the negations from
`tensorAt_subset_closure`. -/
theorem parAt_assoc' (h₁₂ : Apart L₁ L₂) (h₂₃ : Apart L₂ L₃)
    (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable U L₁ Φ)
    (hB : ∀ Φ, B Φ → stableLocations.UniverseAt selectStable U L₂ Φ)
    (hC : ∀ Φ, C Φ → stableLocations.UniverseAt selectStable U L₃ Φ)
    (hE₁₂ : SitesEliminable U (sitesUnion L₁ L₂) (sitesUnion L₁ (sitesUnion L₂ L₃)))
    (hE₂₃ : SitesEliminable U (sitesUnion L₂ L₃) (sitesUnion L₁ (sitesUnion L₂ L₃))) :
    parAt U L₁ (sitesUnion L₂ L₃) A (parAt U L₂ L₃ B C) =
      parAt U (sitesUnion L₁ L₂) L₃ (parAt U L₁ L₂ A B) C :=
  parAt_assoc hU h₁₂ h₂₃ hA hB hC
    (tensorAt_subset_closure hU hE₁₂ (fun _ => Or.inl) (fun _ h => Or.inr (Or.inl h)) h₁₂
      (isBehaviourAt_negAt hA).subset (isBehaviourAt_negAt hB).subset)
    (tensorAt_subset_closure hU hE₂₃ (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h))
      h₂₃ (isBehaviourAt_negAt hB).subset (isBehaviourAt_negAt hC).subset)

/-! ### The units at no site -/

/-- **The biorthogonal closure of `{∅}` in the empty-site universe is `𝒰_∅`**: at no site every
orthogonal is `𝒰_∅` (`negAt_none`). ES2022 Def 5.25 defines `1 := {∅}` itself, so this is an
attempted reconstruction of the source unit, and shows a gap, not a source identity. -/
theorem oneAt_none :
    negAt U (fun _ => False) (negAt U (fun _ => False) fun Ψ => Ψ = emptyConstellation signature) =
      unitAt U := by
  have h0 : unitAt U (emptyConstellation signature) :=
    (Locations.isPole_universeAt hU (fun _ => False)).hasEmptyTest.1
  rw [negAt_none hU (X := fun Ψ => Ψ = emptyConstellation signature) fun _ e => e ▸ h0]
  exact negAt_none hU fun _ h => h

/-- **And its local negation is `𝒰_∅` too**, so the reconstructed counterparts of Def 5.25's `1`
and Def 5.28's `⊥ = 1^⊥` collapse. -/
theorem bottomAt_none :
    negAt U (fun _ => False)
        (negAt U (fun _ => False) (negAt U (fun _ => False)
          fun Ψ => Ψ = emptyConstellation signature)) =
      unitAt U := by
  rw [oneAt_none hU]
  exact negAt_none hU fun _ h => h

end Elimination

/-! ## A closure in all sites, restricted -/

section Global

variable {U : PreBehaviour signature} {L₁ L₂ L₃ : StableSite → Prop}
  {A B C : PreBehaviour signature}

/-- **The tensor closed in all sites**: the closure of `A ⊙ B` in `𝒰_⊤`, cut down to the
constellations located at `L₁ ∪ L₂`. -/
def globalTensorAt (U : PreBehaviour signature) (L₁ L₂ : StableSite → Prop)
    (A B : PreBehaviour signature) : PreBehaviour signature :=
  fun Φ => PreBehaviour.tensorIn (stableLocations.UniverseAt selectStable U fun _ => True)
      (stableLocations.OrthogonalAt selectStable U fun _ => True) A B Φ ∧
    stableLocations.LocatedAt (sitesUnion L₁ L₂) selectStable Φ

variable (hU : PreBehaviour.BaseUniverse selectStable U)
include hU

/-- **An inner `globalTensorAt` can be replaced by its pre-tensor**, inside a closure in `𝒰_⊤`:
it lies between the pre-tensor and the pre-tensor's closure there. -/
theorem orthogonalIn_pretensor_globalTensorAt (h₂₃ : Apart L₂ L₃)
    (hB : IsBehaviourAt U L₂ B) (hC : IsBehaviourAt U L₃ C) :
    PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U fun _ => True)
        (stableLocations.OrthogonalAt selectStable U fun _ => True)
        (A.pretensor (globalTensorAt U L₂ L₃ B C)) =
      PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U fun _ => True)
        (stableLocations.OrthogonalAt selectStable U fun _ => True) (A.pretensor (B.pretensor C)) :=
  (Locations.isPole_universeAt hU fun _ => True).orthogonalIn_pretensor_between
    (Locations.pretensor_universeAt hU h₂₃ (fun _ _ => trivial) (fun _ _ => trivial) hB.subset
      hC.subset)
    ⟨_, ⟨_, _, PreBehaviour.empty_mem_of_isBehaviourIn
        (Locations.isPole_universeAt hU L₂).hasEmptyTest hB,
      PreBehaviour.empty_mem_of_isBehaviourIn (Locations.isPole_universeAt hU L₃).hasEmptyTest hC,
      rfl⟩, ⟨RawConstellation.disjointUnion_empty_right _⟩⟩
    (fun Φ h => ⟨Locations.pretensor_subset_tensorIn_universeAt hU h₂₃ (fun _ _ => trivial)
      (fun _ _ => trivial) hB.subset hC.subset Φ h,
      (Locations.pretensor_universeAt hU h₂₃ (fun _ => Or.inl) (fun _ => Or.inr) hB.subset
        hC.subset Φ h).2⟩)
    fun _ h => h.1

/-- **The mirrored form.** -/
theorem orthogonalIn_globalTensorAt_pretensor (h₁₂ : Apart L₁ L₂)
    (hA : IsBehaviourAt U L₁ A) (hB : IsBehaviourAt U L₂ B) :
    PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U fun _ => True)
        (stableLocations.OrthogonalAt selectStable U fun _ => True)
        ((globalTensorAt U L₁ L₂ A B).pretensor C) =
      PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U fun _ => True)
        (stableLocations.OrthogonalAt selectStable U fun _ => True) ((A.pretensor B).pretensor C) :=
  (Locations.isPole_universeAt hU fun _ => True).orthogonalIn_between_pretensor
    (Locations.pretensor_universeAt hU h₁₂ (fun _ _ => trivial) (fun _ _ => trivial) hA.subset
      hB.subset)
    ⟨_, ⟨_, _, PreBehaviour.empty_mem_of_isBehaviourIn
        (Locations.isPole_universeAt hU L₁).hasEmptyTest hA,
      PreBehaviour.empty_mem_of_isBehaviourIn (Locations.isPole_universeAt hU L₂).hasEmptyTest hB,
      rfl⟩, ⟨RawConstellation.disjointUnion_empty_right _⟩⟩
    (fun Φ h => ⟨Locations.pretensor_subset_tensorIn_universeAt hU h₁₂ (fun _ _ => trivial)
      (fun _ _ => trivial) hA.subset hB.subset Φ h,
      (Locations.pretensor_universeAt hU h₁₂ (fun _ => Or.inl) (fun _ => Or.inr) hA.subset
        hB.subset Φ h).2⟩)
    fun _ h => h.1

/-- **The tensor closed in all sites is associative**, for behaviours at `L₁`, `L₂`, `L₃` with
`L₁, L₂` and `L₂, L₃` apart, with no further hypothesis: in the one pole `𝒰_⊤` each inner tensor
lies between its pre-tensor and that pre-tensor's closure (#288's steps). -/
theorem globalTensorAt_assoc (h₁₂ : Apart L₁ L₂) (h₂₃ : Apart L₂ L₃)
    (hA : IsBehaviourAt U L₁ A) (hB : IsBehaviourAt U L₂ B) (hC : IsBehaviourAt U L₃ C) :
    globalTensorAt U L₁ (sitesUnion L₂ L₃) A (globalTensorAt U L₂ L₃ B C) =
      globalTensorAt U (sitesUnion L₁ L₂) L₃ (globalTensorAt U L₁ L₂ A B) C := by
  have hl := orthogonalIn_pretensor_globalTensorAt hU (A := A) h₂₃ hB hC
  have hr := orthogonalIn_globalTensorAt_pretensor hU (C := C) h₁₂ hA hB
  funext Φ
  show (PreBehaviour.orthogonalIn _ _ (PreBehaviour.orthogonalIn _ _
      (A.pretensor (globalTensorAt U L₂ L₃ B C))) Φ ∧ _) =
    (PreBehaviour.orthogonalIn _ _ (PreBehaviour.orthogonalIn _ _
      ((globalTensorAt U L₁ L₂ A B).pretensor C)) Φ ∧ _)
  rw [hl, hr, PreBehaviour.orthogonalIn_pretensor_assoc
    (Locations.isPole_universeAt hU _).presentationInvariant, sitesUnion_assoc]

omit hU in
/-- **It lies in the indexed tensor**: a member of `𝒰_{L₁ ∪ L₂}` in the closure in `𝒰_⊤` is in the
closure in `𝒰_{L₁ ∪ L₂}` (`biorthogonalIn_restrict`). -/
theorem globalTensorAt_subset_tensorAt :
    ∀ Φ, globalTensorAt U L₁ L₂ A B Φ → tensorAt U L₁ L₂ A B Φ :=
  fun _ h => biorthogonalIn_restrict (fun _ _ => trivial) ⟨h.1.1.1, h.2⟩ h.1

/-- **And equals it when `L₁ ∪ L₂` is eliminable from all sites**, for pre-behaviours of `𝒰_{L₁}`
and `𝒰_{L₂}` at apart sites. -/
theorem tensorAt_eq_globalTensorAt (hE : SitesEliminable U (sitesUnion L₁ L₂) fun _ => True)
    (hL : Apart L₁ L₂) (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable U L₁ Φ)
    (hB : ∀ Φ, B Φ → stableLocations.UniverseAt selectStable U L₂ Φ) :
    tensorAt U L₁ L₂ A B = globalTensorAt U L₁ L₂ A B :=
  funext fun Φ => propext ⟨fun h => ⟨tensorAt_subset_closure hU hE (fun _ _ => trivial)
      (fun _ _ => trivial) hL hA hB Φ h, h.1.2⟩, globalTensorAt_subset_tensorAt Φ⟩

end Global

/-! ## The bundled forms -/

namespace IndexedBehaviour

variable {U : PreBehaviour signature} (hU : PreBehaviour.BaseUniverse selectStable U)
  (hE : ForeignSitesEliminable U) (A B C : IndexedBehaviour U)
  (h₁₂ : Apart A.sites B.sites) (h₂₃ : Apart B.sites C.sites) (h₁₃ : Apart A.sites C.sites)
include hU hE

/-- **The tensor is associative** on indexed behaviours at pairwise apart sites, when foreign
sites are eliminable over the base. -/
theorem tensor_assoc :
    A.tensor (B.tensor C h₂₃) (fun ℓ h₁ h => h.elim (h₁₂ ℓ h₁) (h₁₃ ℓ h₁)) =
      (A.tensor B h₁₂).tensor C (fun ℓ h h₃ => h.elim (fun h₁ => h₁₃ ℓ h₁ h₃)
        fun h₂ => h₂₃ ℓ h₂ h₃) :=
  ext' (sitesUnion_assoc _ _ _)
    (tensorAt_assoc' hU h₁₂ h₂₃ A.isBehaviour B.isBehaviour C.isBehaviour
      (hE _ _ fun _ h => h.elim Or.inl fun h => Or.inr (Or.inl h))
      (hE _ _ fun _ => Or.inr))

/-- **So is the par.** -/
theorem par_assoc :
    A.par (B.par C h₂₃) (fun ℓ h₁ h => h.elim (h₁₂ ℓ h₁) (h₁₃ ℓ h₁)) =
      (A.par B h₁₂).par C (fun ℓ h h₃ => h.elim (fun h₁ => h₁₃ ℓ h₁ h₃)
        fun h₂ => h₂₃ ℓ h₂ h₃) :=
  ext' (sitesUnion_assoc _ _ _)
    (parAt_assoc' hU h₁₂ h₂₃ A.isBehaviour.subset B.isBehaviour.subset C.isBehaviour.subset
      (hE _ _ fun _ h => h.elim Or.inl fun h => Or.inr (Or.inl h))
      (hE _ _ fun _ => Or.inr))

end IndexedBehaviour

end TranscendentalSyntax.MLL
