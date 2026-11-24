import Experiments.LocalisedStellar.ContractionLocality
import Experiments.LocalisedStellar.ContractionNaturality
import Experiments.LocalisedStellar.Representation

/-!
# The localised stellar model: the contraction and relocation

The contraction of a located constellation commutes with relocation, up to presentation, and so does
the execution, in the localised stellar model ((V0) in #58, C3), under the library's assumption on
unification (`hMGU`). The frozen contraction does when nothing is frozen. Like the rest of the
model, this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed;
(c) stays the established reconstruction in the main library.

**What it proves.** For a relocation `ρ` of the stable sites:
- *Rays.* Relocating a ray commutes with plain substitutions and with the renamings of variables
  (`subst_relocateRay`, `rename_relocateRay`), so relocation respects presentations
  (`relocate_presentationEquivalent`). A located constellation corresponds link for link to its
  relocation, for the colours of `L` and those of `ρL` (`linkCorrespondence_relocate`).
- *The contraction* (`contracted_relocate`). No hypothesis on links or partners.
  ```lean
  theorem contracted_relocate
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      (hX : Located M X) :
      (contracted hMGU (ρ.relocate X) (siteColours (ρ.imageSites L))).PresentationEquivalent
        (ρ.relocate (contracted hMGU X (siteColours L)))
  ```
- *The execution*, with every stable site selected, for an objective constellation
  (`execution_relocate`).
- *The frozen contraction* of `ρX` at `ρL` is, up to presentation, the contraction of `X`,
  relocated, then frozen at `ρL` (`frozenContraction_relocate`). It is, up to presentation, the
  relocated frozen contraction when the contraction has no ray left at `L`
  (`frozenContraction_relocate_of_noSelectedRay`). It is not in general: a ray `±ℓ(t)` at a frozen
  site becomes `(ρℓ)(t)` one way and `ℓ(t)` the other, since a relocation moves no plain ray. Up to
  these sites they agree (`LocalisedStellar.CutRelocation`).

**The proof** (#58 issuecomment-7130762144). Relocating a ray renames the colour at its head, which
a plain substitution keeps, so the naturality of the contraction applies (`contracted_mapRays`,
`LocalisedStellar.ContractionNaturality`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`, through its contraction.
- Item 2 [H4]: located rays, relocated.
- Item 3 (the selection): the colours of some sites, or every stable site.
Items 4–10 are not used.

**Changes from the research proofs.** `execution_relocate` asks for an objective constellation,
where the probe asks for a located one, and `contracted_relocate_of_linkCorrespondence` is the
common form of its `contracted_relocate` and `contracted_relocate_stable`. Its ray facts are
`subst_relocateRay`, `rename_relocateRay` and `hasSelectedColour_relocateRay` here (`subst_ray`,
`rename_ray` and `hasSelectedColour_ray`).

**Scope.** Located constellations of `LocalisedStellar.Core`, under the library's ray-injective
execution. Not ES2022 as printed, and no equivalence with ES2022's semantics is claimed.

**Not here.** The example that the frozen contraction does not commute with relocation up to
presentation, which bounds the last fact, is `not_frozenContraction_relocate`, in
`LocalisedStellar.AddressDependence`. The probe's relocation of the heads of plain rays too
(`fullRelocate`), with which the frozen contraction of a located constellation with no variable as a
ray commutes, up to presentation (its `frozenContraction_fullRelocate`), is not promoted. Statements
of the research probe `Probe/FrozenCutRelocation.lean` (its contraction and its freezing under
relocation), of branch `research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Relocating rays -/

section Rays

variable {ρ : SiteRelocation} {L M : StableSite → Prop} {t : Term signature}

/-- **Relocating a ray commutes with a plain substitution**: the colour at its head is the same
before and after, and a variable becomes a plain ray, which is not moved. -/
theorem subst_relocateRay {α : Nat → Term signature} (hα : ∀ z, PlainTerm (α z))
    (t : Term signature) : Term.subst α (ρ.ray t) = ρ.ray (Term.subst α t) := by
  cases t with
  | var x => exact (ρ.ray_plain (hα x)).symm
  | app h args => cases h <;> rfl

/-- **And with a renaming of variables.** -/
theorem rename_relocateRay (π : Nat → Nat) (t : Term signature) :
    Term.rename π (ρ.ray t) = ρ.ray (Term.rename π t) := by
  cases t with
  | var x => rfl
  | app h args => cases h <;> rfl

/-- **Relocation respects presentations.** -/
theorem relocate_presentationEquivalent {Φ Φ' : RawConstellation signature}
    (h : Φ.PresentationEquivalent Φ') :
    (ρ.relocate Φ).PresentationEquivalent (ρ.relocate Φ') :=
  presentationEquivalent_mapRays (fun π => rename_relocateRay π.forward) h

theorem imageSites_map_iff {ℓ : StableSite} : ρ.imageSites L (ρ.map ℓ) ↔ L ℓ :=
  ⟨fun ⟨_, h, e⟩ => ρ.injective e ▸ h, fun h => ⟨ℓ, h, rfl⟩⟩

/-- **A located ray has a colour of `L` exactly when its relocation has one of `ρL`.** -/
theorem hasSelectedColour_relocateRay (ht : LocatedRay M t) :
    HasSelectedColour (siteColours (ρ.imageSites L)) (ρ.ray t) ↔
      HasSelectedColour (siteColours L) t := by
  rcases ht with ⟨b, ℓ, u, -, hu, rfl⟩ | hp
  · rw [relocate_siteRay, hasSelectedColour_siteRay_iff hu, hasSelectedColour_siteRay_iff hu,
      imageSites_map_iff]
  · rw [ρ.ray_plain hp]
    exact iff_of_false (PlainTerm.not_hasSelectedColour hp) (PlainTerm.not_hasSelectedColour hp)

/-- **A located constellation corresponds link for link to its relocation**, for the colours of
`L` and those of `ρL`. -/
theorem linkCorrespondence_relocate {X : RawConstellation signature} (hX : Located M X) :
    X.LinkCorrespondence (ρ.relocate X) (siteColours L) (siteColours (ρ.imageSites L)) := by
  have h := SiteRelocation.linkCorrespondence (ρ := ρ) hX.objective
  refine ⟨h.shape, fun r s r' s' hr hs => ?_, fun r s r' s' hr hs hd =>
    h.solutions r s r' s' hr hs (Dual.mono (siteColours_le_selectStable _) hd)⟩
  have hc : ∀ {i : Nat} (q : IndexedRay X i) (q' : IndexedRay (ρ.relocate X) i),
      q.index.val = q'.index.val → (HasSelectedColour (siteColours (ρ.imageSites L)) q'.value ↔
        HasSelectedColour (siteColours L) q.value) := fun q q' hq => by
    rw [RawConstellation.mapRays_value q' q hq.symm]
    exact hasSelectedColour_relocateRay (hX _ _ _ q.rayRef_eq)
  exact ⟨fun hd => ⟨(hc r r' hr).mpr hd.1, (hc s s' hs).mpr hd.2.1,
      ((h.dual_iff r s r' s' hr hs).mp (Dual.mono (siteColours_le_selectStable _) hd)).2.2⟩,
    fun hd => ⟨(hc r r' hr).mp hd.1, (hc s s' hs).mp hd.2.1,
      ((h.dual_iff r s r' s' hr hs).mpr (Dual.mono (siteColours_le_selectStable _) hd)).2.2⟩⟩

end Rays

/-! ## The contraction and the execution, relocated -/

section Relocate

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {ρ : SiteRelocation} {L M : StableSite → Prop} {X : RawConstellation signature}

/-- **The contraction commutes with a relocation along which the links correspond.** -/
theorem contracted_relocate_of_linkCorrespondence {B B' : Bool → Nat → Prop}
    (h : X.LinkCorrespondence (ρ.relocate X) B B') :
    (contracted hMGU (ρ.relocate X) B').PresentationEquivalent
      (ρ.relocate (contracted hMGU X B)) := by
  have e := contracted_mapRays hMGU (f := ρ.ray) (g := id) h (fun _ _ => rfl)
    fun _ hα t => subst_relocateRay hα t
  rwa [show (contracted hMGU (ρ.relocate X) B').mapRays id = _ from
    RawConstellation.mapRays_eq_self fun _ => rfl] at e

/-- **The contraction commutes with relocation**, up to presentation: for a located `X`, contracting
`ρX` for the colours of `ρL` is relocating the contraction of `X` for those of `L`. -/
theorem contracted_relocate (hX : Located M X) :
    (contracted hMGU (ρ.relocate X) (siteColours (ρ.imageSites L))).PresentationEquivalent
      (ρ.relocate (contracted hMGU X (siteColours L))) :=
  contracted_relocate_of_linkCorrespondence hMGU (linkCorrespondence_relocate hX)

/-- **So does the execution**, with every stable site selected, for an objective `X`. -/
theorem execution_relocate (hX : X.Objective) :
    (rayInjectiveExecutionRaw hMGU (ρ.relocate X) selectStable).PresentationEquivalent
      (ρ.relocate (rayInjectiveExecutionRaw hMGU X selectStable)) := by
  obtain ⟨a⟩ := execution_equiv_contracted hMGU (R := ρ.relocate X) (B := selectStable)
  obtain ⟨b⟩ := contracted_relocate_of_linkCorrespondence hMGU
    (SiteRelocation.linkCorrespondence (ρ := ρ) hX)
  obtain ⟨c⟩ := relocate_presentationEquivalent (ρ := ρ)
    (execution_equiv_contracted hMGU (R := X) (B := selectStable))
  exact ⟨(a.trans b).trans c.symm⟩

/-- **The frozen contraction of a relocated constellation**: the contraction, relocated, then
frozen at the image sites. Freezing first would keep the old sites at the frozen rays. -/
theorem frozenContraction_relocate (hX : Located M X) :
    (frozenContraction hMGU (ρ.imageSites L) (ρ.relocate X)).PresentationEquivalent
      (freeze (ρ.imageSites L) (ρ.relocate (contracted hMGU X (siteColours L)))) := by
  obtain ⟨e⟩ := contracted_relocate hMGU (ρ := ρ) (L := L) hX
  exact ⟨freeze_presentationEquiv _ e⟩

/-- **When nothing is frozen, the frozen contraction commutes with relocation**, up to presentation:
for a located `X` whose contraction has no ray left at the sites of `L`. -/
theorem frozenContraction_relocate_of_noSelectedRay (hX : Located M X)
    (hno : (contracted hMGU X (siteColours L)).NoSelectedRay (siteColours L)) :
    (frozenContraction hMGU (ρ.imageSites L) (ρ.relocate X)).PresentationEquivalent
      (ρ.relocate (frozenContraction hMGU L X)) := by
  have h := frozenContraction_relocate hMGU (ρ := ρ) (L := L) hX
  rwa [freeze_of_noSelectedRay fun r => ?_, ← freeze_of_noSelectedRay hno] at h
  obtain ⟨q, -, hq⟩ := RawConstellation.mapRays_ray r
  rw [hq, hasSelectedColour_relocateRay (contracted_located hMGU hX _ _ _ q.rayRef_eq)]
  exact hno q

end Relocate

end TranscendentalSyntax.MLL.LocalisedStellar
