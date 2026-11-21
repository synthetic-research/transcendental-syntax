import TranscendentalSyntax.LocatedOneClassOrientation
import TranscendentalSyntax.LocatedPolarityFlip
import TranscendentalSyntax.LocatedStrictMLL

/-!
# Polarised switching tests for the polarised one-class vehicle

#58 (C3), PR 1 of the one-class completeness study: #337's located switching tests and its strict
interpretation `StrictOne`, transferred to #350's polarised vehicle `[+s_u, −s_v]`
(`oneLinkingVehicle`) through #312's polarity flip at the negative leaves. A reconstruction (#58's
evidence label 6), counting classes, on the library's ray-injective execution, which ES2022
Def 2.16 does not ask for, at the stable sites (`stableLocations`, `selectStable`), in #292's linear
universe `𝒰_L` at #319's leaf sites.

**Class counting is sign-blind** (`singleClass_flipAt_iff`, `linearAt_flipAt_iff`,
`oneAt_flipAt_iff`): one class, `𝒰_L` and #342's `O¹_L` are kept by the flip `flipAt M` at any set
`M` of sites, applied to both sides, from #312's `linkCorrespondence_flipAt` and #205's
`LinkCorrespondence.singleClass`. The isomorphism used is `flipAt`, an involution that keeps
links; #353's `depolarise` is a projection, not invertible, and is not used.

**The tests** (`negLeafSites`, `polarisedTest`, `StrictOneP`). `negLeafSites Γ` are the sites of
the leaves labelled `Xᵢ^⊥`. The polarised switching test `polarisedTest Γ ϕ` is #337's
`switchingTest Γ ϕ` flipped there: `−s_x` at a leaf of `Xᵢ` and `+s_x` at a leaf of `Xᵢ^⊥`, the
opposite of the polarised vehicle at every leaf. `StrictOneP Γ V` is #337's `StrictOne` for the
polarised vehicle: `V ∈ 𝒰_L` and one class against every polarised switching test. It needs no
basis. It is exactly `StrictOne` after the flip (`strictOneP_iff`).

**What is proved** (Lean):
- **the vehicles correspond** (`flipAt_orient`): for a linking joining dual atoms, the flip at the
  negative leaves of #315's vehicle of the oriented linking is the polarised vehicle, an equality,
  from #353's `orient_typed`;
- **`CorrectMLL` exactly when `StrictOneP`**: for a linking `L` of the leaves of `⊢ Γ` joining dual
  atoms, at the polarised vehicle of `orient Γ L` (`correctMLL_iff_strictOneP_of_linking`); for
  derivations, at `d.oneVehicle` (`Derivation.correctMLL_iff_strictOneP`), so the polarised vehicle
  of every MIX-free derivation passes every polarised test (`Derivation.strictOneP_of_mixFree`);
  for #337's eligible structures (well-formed, well-typed, cut-free, with stable vehicle `V`), at
  the flip of `V` (`ProofStructure.correctMLL_iff_strictOneP`).

**Not claimed.**
- No relation to the one-class interpretation `⟦⊢ Γ⟧¹` (#350's `OneClassBasis.sequent`): the
  inclusion `⟦⊢ Γ⟧¹ ⊆ StrictOneP Γ` (the Lemma 6.8 analogue) and completeness are the next PR's.
- Not ES2022 Def 6.13 as printed (`⊥^1` or `⊥^R` among all constellations, over a basis), and not
  Lemma 6.8 or Thm 6.14.
- No atom-index typing: like `StrictOne`, `StrictOneP` ignores atom indices. It sees the
  polarities of the leaves, through `negLeafSites`. Typing comes from `JoinsDual` or `WellTyped`.
- Counting classes only; nothing on sets of entries.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

/-! ## Class counting is blind to a flip at chosen sites -/

section SignBlind

variable {M L : StableSite → Prop}

/-- **One class is kept by the flip at any `M`** (#312's `linkCorrespondence_flipAt`). -/
theorem singleClass_flipAt_iff {Φ : RawConstellation signature} :
    (flipAt M Φ).SingleClass selectStable ↔ Φ.SingleClass selectStable :=
  ⟨fun h => by
    have h' := (linkCorrespondence_flipAt (M := M) (flipAt M Φ)).singleClass h
    rwa [flipAt_flipAt] at h',
   fun h => (linkCorrespondence_flipAt Φ).singleClass h⟩

/-- **`𝒰_L` is kept by the flip at any `M`** (#312's `universeAt_flipAt_iff`). -/
theorem linearAt_flipAt_iff {Φ : RawConstellation signature} :
    stableLocations.LinearAt selectStable L (flipAt M Φ) ↔
      stableLocations.LinearAt selectStable L Φ :=
  universeAt_flipAt_iff

/-- **`O¹_L` is invariant under the flip at any `M`, applied to both sides.** -/
theorem oneAt_flipAt_iff {X Y : RawConstellation signature} :
    OneAt L (flipAt M X) (flipAt M Y) ↔ OneAt L X Y := by
  unfold OneAt
  rw [← flipAt_disjointUnion, linearAt_flipAt_iff, singleClass_flipAt_iff]

end SignBlind

/-! ## Polarised switching tests -/

/-- **The sites of the negative atom leaves of `⊢ Γ`**: the leaves labelled `Xᵢ^⊥`. -/
def negLeafSites (Γ : List Formula) : StableSite → Prop :=
  fun ℓ => ∃ x i, IsVertex Γ x (.negAtom i) ∧ ℓ = .address x

/-- **The polarised switching test**: #337's located switching test with the sign flipped at the
negative leaves, so `−s_x(X)` at a leaf of `Xᵢ` and `+s_x(X)` at a leaf of `Xᵢ^⊥`. -/
noncomputable def polarisedTest (Γ : List Formula) (ϕ : Switching) : RawConstellation signature :=
  flipAt (negLeafSites Γ) (switchingTest Γ ϕ)

/-- **The polarised strict interpretation**: #337's `StrictOne` for the polarised vehicle. `V` lies
in `𝒰_L` at the leaf sites, and `V ⊎ polarisedTest Γ ϕ` has exactly one correct saturated class
for every switching `ϕ`. No basis; counting classes; not ES2022 Def 6.13 as printed, and no
relation to `⟦⊢ Γ⟧¹` is claimed. Like `StrictOne` it ignores atom indices; it sees polarities
through `negLeafSites`. -/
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

/-- **One axiom star**: flipped at a set holding its second end and not its first, #315's
`[+s_u, +s_v]` becomes the polarised `[+s_u, −s_v]`. -/
theorem flipAt_linkStar {N : StableSite → Prop} {u v : SequentVertex} (hu : ¬ N (.address u))
    (hv : N (.address v)) : RawStar.mapRays (flipRay N) (linkStar u v) = oneLinkStar u v := by
  unfold linkStar oneLinkStar binaryStar RawStar.mapRays
  congr 1
  funext k
  dsimp only
  split
  · exact flipRay_stableRay_of_not_mem hu true
  · exact flipRay_stableRay_of_mem hv true

/-- **A linking's vehicle**: flipped at a set holding the second end of each pair and not its
first, #315's vehicle becomes the polarised one. -/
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

/-- **For a linking joining dual atoms, the flip at the negative leaves turns #315's vehicle of the
oriented linking into the polarised one** (#353's `orient_typed`). -/
theorem flipAt_orient {Γ : List Formula} {L : Links} (hd : JoinsDual Γ L) :
    flipAt (negLeafSites Γ) (linkingVehicle (orient Γ L)) = oneLinkingVehicle (orient Γ L) :=
  flipAt_linkingVehicle fun e he => by
    obtain ⟨i, h₁, h₂⟩ := orient_typed hd e he
    refine ⟨fun ⟨x, j, hx, hxe⟩ => ?_, ⟨e.2, i, h₂, rfl⟩⟩
    cases StableSite.address.inj hxe
    cases isVertex_functional h₁ hx

/-! ## The polarised strict interpretation characterises `CorrectMLL` -/

namespace ProofStructure

variable {n : Nat} {p : ProofStructure n}

/-- **For #337's eligible structures**: for a well-formed, well-typed, cut-free structure with
conclusions `Γ` and stable vehicle `V`, `p.CorrectMLL` exactly when the flip of `V` at the
negative leaves is in the polarised strict interpretation (#337's
`ProofStructure.correctMLL_iff_strictOne`, through `strictOneP_iff`). -/
theorem correctMLL_iff_strictOneP (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) {V : RawConstellation signature}
    (hV : p.stableVehicle? = some V) :
    p.CorrectMLL = true ↔ StrictOneP Γ (flipAt (negLeafSites Γ) V) := by
  rw [strictOneP_iff, flipAt_flipAt]
  exact correctMLL_iff_strictOne hwf hcut hty hΓ hV

end ProofStructure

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

/-- **The polarised vehicle of a MIX-free derivation passes every polarised switching test**
(#329's `Derivation.correctMLL`). -/
theorem Derivation.strictOneP_of_mixFree {Γ : List Formula} (d : Derivation Γ) (hm : d.MixFree) :
    StrictOneP Γ d.oneVehicle :=
  (Derivation.correctMLL_iff_strictOneP d).mp (d.correctMLL hm)

end TranscendentalSyntax.MLL
