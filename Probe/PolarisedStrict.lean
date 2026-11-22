import TranscendentalSyntax.LocatedOneClassOrientation
import TranscendentalSyntax.LocatedPolarityFlip
import TranscendentalSyntax.LocatedStrictMLL

/-!
Probe (study only, not a library module): polarised switching tests and a polarised `StrictOne`,
transferred from #337 through #312's polarity flip at the negative leaves.
-/

namespace TranscendentalSyntax.MLL.ProbePolarised

open SourceStellar ProofLikeStructure

/-! ## Class counting is blind to a flip at chosen sites -/

variable {M L : StableSite → Prop}

theorem singleClass_flipAt_iff {Φ : RawConstellation signature} :
    (flipAt M Φ).SingleClass selectStable ↔ Φ.SingleClass selectStable :=
  ⟨fun h => by
    have h' := (linkCorrespondence_flipAt (M := M) (flipAt M Φ)).singleClass h
    rwa [flipAt_flipAt] at h',
   fun h => (linkCorrespondence_flipAt Φ).singleClass h⟩

theorem linearAt_flipAt_iff {Φ : RawConstellation signature} :
    stableLocations.LinearAt selectStable L (flipAt M Φ) ↔
      stableLocations.LinearAt selectStable L Φ :=
  universeAt_flipAt_iff

/-- **`O¹_L` is invariant under the flip at any `M`, applied to both sides.** -/
theorem oneAt_flipAt_iff {X Y : RawConstellation signature} :
    OneAt L (flipAt M X) (flipAt M Y) ↔ OneAt L X Y := by
  unfold OneAt
  rw [← flipAt_disjointUnion, linearAt_flipAt_iff, singleClass_flipAt_iff]

/-! ## Polarised switching tests -/

/-- The sites of the negative atom leaves of `⊢ Γ`. -/
def negLeafSites (Γ : List Formula) : StableSite → Prop :=
  fun ℓ => ∃ x i, IsVertex Γ x (.negAtom i) ∧ ℓ = .address x

/-- **The polarised switching test**: #337's test with the sign flipped at the negative leaves,
so `−s_x(X)` at a leaf of `Xᵢ` and `+s_x(X)` at a leaf of `Xᵢ^⊥`. -/
noncomputable def polarisedTest (Γ : List Formula) (ϕ : Switching) : RawConstellation signature :=
  flipAt (negLeafSites Γ) (switchingTest Γ ϕ)

/-- **The polarised strict interpretation.** -/
def StrictOneP (Γ : List Formula) (V : RawConstellation signature) : Prop :=
  stableLocations.LinearAt selectStable (leafSites Γ) V ∧
    ∀ ϕ : Switching, (V.disjointUnion (polarisedTest Γ ϕ)).SingleClass selectStable

/-- **The transfer**: `V` is in the polarised strict interpretation exactly when its flip at the
negative leaves is in #337's. -/
theorem strictOneP_iff (Γ : List Formula) (V : RawConstellation signature) :
    StrictOneP Γ V ↔ StrictOne Γ (flipAt (negLeafSites Γ) V) := by
  unfold StrictOneP StrictOne
  refine and_congr linearAt_flipAt_iff.symm (forall_congr' fun ϕ => ?_)
  rw [← singleClass_flipAt_iff (M := negLeafSites Γ), flipAt_disjointUnion, polarisedTest,
    flipAt_flipAt]

/-! ## The polarised vehicle is the flip of #315's -/

theorem flipAt_linkStar {N : StableSite → Prop} {u v : SequentVertex} (hu : ¬ N (.address u))
    (hv : N (.address v)) : RawStar.mapRays (flipRay N) (linkStar u v) = oneLinkStar u v := by
  unfold linkStar oneLinkStar binaryStar RawStar.mapRays
  congr 1
  funext k
  dsimp only
  split
  · exact flipRay_stableRay_of_not_mem hu true
  · exact flipRay_stableRay_of_mem hv true

theorem flipAt_linkingVehicle {N : StableSite → Prop} :
    ∀ {L : Links}, (∀ e ∈ L, ¬ N (.address e.1) ∧ N (.address e.2)) →
      flipAt N (linkingVehicle L) = oneLinkingVehicle L := by
  intro L h
  unfold linkingVehicle oneLinkingVehicle
  show RawConstellation.mapRays _ _ = _
  rw [RawConstellation.mapRays_ofList, List.map_map]
  congr 1
  refine List.map_congr_left fun e he => ?_
  exact flipAt_linkStar (h e he).1 (h e he).2

/-- **For a typed linking, the flip at the negative leaves turns #315's vehicle of the oriented
linking into the polarised one.** -/
theorem flipAt_orient {Γ : List Formula} {L : Links} (hd : JoinsDual Γ L) :
    flipAt (negLeafSites Γ) (linkingVehicle (orient Γ L)) = oneLinkingVehicle (orient Γ L) :=
  flipAt_linkingVehicle fun e he => by
    obtain ⟨i, h₁, h₂⟩ := orient_typed hd e he
    refine ⟨fun ⟨x, j, hx, hxe⟩ => ?_, ⟨e.2, i, h₂, rfl⟩⟩
    cases StableSite.address.inj hxe
    cases isVertex_functional h₁ hx

/-! ## The polarised strict interpretation characterises `CorrectMLL` -/

/-- **`CorrectMLL` exactly when the polarised vehicle of the oriented linking passes every
polarised switching test**, for a linking of the leaves of `⊢ Γ` joining dual atoms. -/
theorem correctMLL_iff_strictOneP_of_linking {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (hd : JoinsDual Γ L) :
    (structureOf Γ L).CorrectMLL = true ↔ StrictOneP Γ (oneLinkingVehicle (orient Γ L)) := by
  rw [strictOneP_iff, ← flipAt_orient hd, flipAt_flipAt]
  exact correctMLL_iff_strictOne_of_linking hL
    (linkingVehicle_presentationEquivalent (linkEquiv_orient Γ L).symm)

/-- **For derivations**: the structure is `CorrectMLL` exactly when the polarised vehicle passes
every polarised switching test. -/
theorem Derivation.correctMLL_iff_strictOneP {Γ : List Formula} (d : Derivation Γ) :
    (structureOf Γ d.linking).CorrectMLL = true ↔ StrictOneP Γ d.oneVehicle := by
  have h := correctMLL_iff_strictOneP_of_linking d.isLinking d.joinsDual
  rwa [Derivation.orient_linking] at h

/-- **The polarised vehicle of a MIX-free derivation passes every polarised switching test.** -/
theorem Derivation.strictOneP_of_mixFree {Γ : List Formula} (d : Derivation Γ) (hm : d.MixFree) :
    StrictOneP Γ d.oneVehicle :=
  (Derivation.correctMLL_iff_strictOneP d).mp (d.correctMLL hm)

/-- **Completeness, conditional on the Lemma 6.8 analogue**: over any one-class basis whose
interpretation of `⊢ Γ` meets every polarised switching test, membership of the polarised vehicle
of the oriented linking gives `CorrectMLL`. The hypothesis `h68` is what the next PR would prove
(by hand in the study, from star fusion). -/
theorem correctMLL_of_mem (Ω : OneClassBasis) {Γ : List Formula} {L : Links}
    (hL : IsLinking Γ L) (hd : JoinsDual Γ L)
    (h68 : ∀ V, Ω.sequent Γ V → StrictOneP Γ V)
    (hV : Ω.sequent Γ (oneLinkingVehicle (orient Γ L))) :
    (structureOf Γ L).CorrectMLL = true :=
  (correctMLL_iff_strictOneP_of_linking hL hd).mpr (h68 _ hV)

end TranscendentalSyntax.MLL.ProbePolarised

open TranscendentalSyntax.MLL.ProbePolarised in
#print axioms correctMLL_iff_strictOneP_of_linking
open TranscendentalSyntax.MLL.ProbePolarised in
#print axioms correctMLL_of_mem
open TranscendentalSyntax.MLL.ProbePolarised in
#print axioms Derivation.strictOneP_of_mixFree
open TranscendentalSyntax.MLL.ProbePolarised in
#print axioms oneAt_flipAt_iff
