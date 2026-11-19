import TranscendentalSyntax.ProofStructureStableLocations

/-!
# Relocating constellations between stable sites

Gate (a) of #58's C3 programme, its transport part: moving a constellation from one set of
stable sites (`ProofStructureStableLocations`) to another, as ES2022 needs twice. §6 says that
two behaviours at different addresses "should correspond to the same behaviour modulo
conjugation", which Def 6.1 asks of a basis, and Thm 6.7's ⊗ case says: "By a conjugation µ such that Φax_S1 and Φax_S2 are made distinct, we can relocate the
atoms". Def 5.5 defines a conjugation as replacing the rays of a constellation so that
`D[µ(Φ)] ≃ D[Φ]`. This module is a reconstruction (#58's evidence label 6) of such a conjugation,
for constellations at stable sites.

- **A relocation** (`SiteRelocation`): an injective map of sites. Any one will do, for instance a
  shift of the conclusions' indices (`SiteRelocation.shift`) or a prefix of the routes, as Def
  6.2's `l·t`; only the shift is used here.
- **Its renaming of colours** (`SiteRelocation.colourMap`): a site's colour becomes its image's,
  every other symbol is kept. It is injective (`SiteRelocation.colourMap_injective`) and keeps the
  site colours (`SiteRelocation.selectStable_colourMap_iff`).
- **Relocated rays and constellations** (`SiteRelocation.ray`, `SiteRelocation.relocate`): the
  colour at a ray's head renamed, its argument kept. A ray at a site goes to the ray at its image
  (`SiteRelocation.ray_stableRay`, `SiteRelocation.ray_at`).
- **The same links and solutions** (`SiteRelocation.dual_ray_iff`, `SiteRelocation.solutions`):
  an objective constellation corresponds link for link to its relocation, for the site colours
  (`SiteRelocation.linkCorrespondence`), so its classes correspond (#205's `acrossBijection`), the
  library's reading of Def 5.5's `D[µ(Φ)] ≃ D[Φ]`.
- **Executions, when every moved ray is linked** (`SiteRelocation.recolouring`,
  `SiteRelocation.executionRaw_relocate`, `SiteRelocation.orthogonalFin_relocate_iff`,
  `SiteRelocation.orthogonalOne_relocate_iff`): the relocation is then #205's recolouring, so the
  executions are equivalent presentations, multiplicities included, and `⊥^fin` and `⊥^1` on sets
  of entries are kept. A moved ray that is not linked keeps its colour in an entry, and the
  renaming changes it; entries up to the renaming of colours would need #215's renaming of heads
  for colour heads, which is not done here.
- **Located at the image** (`SiteRelocation.locatedAt_relocate`,
  `SiteRelocation.relocate_linearPair`): a constellation located at `L` relocates to one located at
  the image of `L`, in the same system `stableLocations`, and a colour-separated linear pair
  (#292) to one.
- **Fresh sites, side by side** (`SiteRelocation.ne_shift`,
  `ProofStructure.usesSite_disjoint_shift`, `ProofStructure.stable_context`): shifted past a
  structure's conclusions, another structure's sites are disjoint from the first's
  (`ProofStructure.UsesSite.index_lt`); both stable pairs are colour-separated linear pairs, at
  disjoint sets of sites of one system. Two proofs of one sequent use the same sites until one is
  shifted: identification of sites is by sequent address, freshness by relocation. **This is not
  the assembly of a sequent context.** The shift moves only coloured rays
  (`SiteRelocation.ray_plain`), and the conclusion roots `q_(i, ε)(X)` are uncoloured, so the
  shifted copy keeps its own roots.
  No combined test or vehicle of the concatenated sequent is built, its root observations are not
  identified, and nothing about the ⊗ case of Thm 6.7 follows from this.
- **Relocation and observations.** Executions and `⊥^fin`, `⊥^1` are kept when every moved ray is
  linked, with both operands relocated together. Relocating one operand against a fixed test, and
  arbitrary members of a behaviour, whose free coloured rays would be renamed in the entries, are
  not treated: that needs observations and orthogonality transported up to the site renaming.

Def 6.1 relocates by adding the star `[+t.p_A(t), +t.p_B(u)]` and executing; this module
renames colours instead. That the two agree, and Def 5.6's adapters, are not treated. Readings:
sets of entries under `hMGU`, and counting classes. Scope: the library's ray-injective execution,
which ES2022 Def 2.16 does not ask for, so none of this is an instance of a printed result. Not
treated: freezing, closure of execution in the universe, sites under cut steps, a basis
satisfying Def 6.1, and Thm 6.7. `StableLocationsExamples` (`Calibration`) shifts a second copy of
`⊢ X⊥ ⅋ X`.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-- **A relocation**: an injective map of stable sites. -/
structure SiteRelocation where
  /-- Where each site goes. -/
  map : StableSite → StableSite
  /-- No two sites go to one. -/
  injective : ∀ {ℓ ℓ' : StableSite}, map ℓ = map ℓ' → ℓ = ℓ'

namespace SiteRelocation

variable (ρ : SiteRelocation)

/-! ## The colours, renamed -/

open Classical in
/-- **The renaming of colours**: a site's colour becomes that of its image; every other symbol
is kept. -/
noncomputable def colourMap (f : Nat) : Nat :=
  if h : ∃ ℓ : StableSite, ℓ.colour = f then (ρ.map h.choose).colour else f

theorem colourMap_colour (ℓ : StableSite) : ρ.colourMap ℓ.colour = (ρ.map ℓ).colour := by
  unfold colourMap
  split
  · next h => rw [StableSite.colour_injective h.choose_spec]
  · next h => exact absurd ⟨ℓ, rfl⟩ h

theorem colourMap_other {f : Nat} (hf : ¬ ∃ ℓ : StableSite, ℓ.colour = f) :
    ρ.colourMap f = f := by
  unfold colourMap
  split
  · next h => exact absurd h hf
  · rfl

/-- **The renaming of colours is injective.** -/
theorem colourMap_injective {f g : Nat} (h : ρ.colourMap f = ρ.colourMap g) : f = g := by
  by_cases hf : ∃ ℓ : StableSite, ℓ.colour = f
  · obtain ⟨ℓ, rfl⟩ := hf
    rw [colourMap_colour] at h
    by_cases hg : ∃ ℓ : StableSite, ℓ.colour = g
    · obtain ⟨ℓ', rfl⟩ := hg
      rw [colourMap_colour] at h
      rw [ρ.injective (StableSite.colour_injective h)]
    · rw [colourMap_other ρ hg] at h
      exact absurd ⟨_, h⟩ hg
  · rw [colourMap_other ρ hf] at h
    by_cases hg : ∃ ℓ : StableSite, ℓ.colour = g
    · obtain ⟨ℓ', rfl⟩ := hg
      rw [colourMap_colour] at h
      exact absurd ⟨_, h.symm⟩ hf
    · rw [colourMap_other ρ hg] at h
      exact h

theorem colourMap_colourable {f : Nat} (hf : signature.colourable f) :
    signature.colourable (ρ.colourMap f) := by
  by_cases h : ∃ ℓ : StableSite, ℓ.colour = f
  · obtain ⟨ℓ, rfl⟩ := h
    rw [colourMap_colour]
    exact StableSite.colour_colourable _
  · rw [colourMap_other ρ h]
    exact hf

/-- **A colour is a site colour exactly when its image is.** -/
theorem selectStable_colourMap_iff {b : Bool} {f : Nat} :
    selectStable b (ρ.colourMap f) ↔ selectStable b f := by
  constructor
  · rintro ⟨ℓ', hℓ'⟩
    by_cases h : ∃ ℓ : StableSite, ℓ.colour = f
    · obtain ⟨ℓ, rfl⟩ := h
      exact ⟨ℓ, rfl⟩
    · rw [colourMap_other ρ h] at hℓ'
      exact absurd ⟨ℓ', hℓ'.symm⟩ h
  · rintro ⟨ℓ, rfl⟩
    exact ⟨ρ.map ℓ, colourMap_colour ρ ℓ⟩

/-! ## Rays, relocated -/

private theorem zero_lt_arity {f : Nat} (hf : signature.colourable f) :
    0 < signature.arity f := by
  rw [arity_of_colourable hf]
  exact Nat.one_pos

/-- **A ray, relocated**: a colour at its head renamed by `colourMap`, its argument kept; a ray
without a colour at its head is kept. -/
noncomputable def ray : Term signature → Term signature
  | .app (.colour b f hf) args =>
      colouredBy (ρ.colourMap f) (ρ.colourMap_colourable hf) b (args ⟨0, zero_lt_arity hf⟩)
  | t => t

theorem ray_colouredBy {f : Nat} (hf : signature.colourable f) (b : Bool) (u : Term signature) :
    ρ.ray (colouredBy f hf b u) = colouredBy (ρ.colourMap f) (ρ.colourMap_colourable hf) b u :=
  rfl

/-- **The ray at a site goes to the ray at its image.** -/
theorem ray_stableRay (b : Bool) (ℓ : StableSite) : ρ.ray (stableRay b ℓ) = stableRay b (ρ.map ℓ) :=
  colouredBy_congr (colourMap_colour ρ ℓ) b X

theorem ray_plain {t : Term signature} (ht : PlainTerm t) : ρ.ray t = t := by
  cases ht <;> rfl

/-- **An objective ray with a colour is a coloured plain term.** -/
theorem prefixRay_cases {r : Term signature} (h : PrefixRay r) :
    ∃ (b : Bool) (f : Nat) (hf : signature.colourable f) (u : Term signature),
      PlainTerm u ∧ r = colouredBy f hf b u := by
  obtain ⟨b, f, hf, args, rfl, hargs⟩ := h
  refine ⟨b, f, hf, args ⟨0, zero_lt_arity hf⟩, hargs _, ?_⟩
  show Term.app (.colour b f hf) args = Term.app (.colour b f hf) (fun _ => args ⟨0, zero_lt_arity hf⟩)
  congr 1
  funext i
  congr 1
  apply Fin.ext
  have hi : i.val < 1 := arity_of_colourable hf ▸ i.isLt
  show i.val = 0
  omega

/-- **A relocated objective ray is objective.** -/
theorem objectiveRay_ray {r : Term signature} (h : ObjectiveRay r) : ObjectiveRay (ρ.ray r) := by
  rcases h with h | h
  · rw [ray_plain ρ h]
    exact .inl h
  · obtain ⟨b, f, hf, u, hu, rfl⟩ := prefixRay_cases h
    exact .inr ⟨b, _, ρ.colourMap_colourable hf, fun _ => u, rfl, fun _ => hu⟩

/-- **Objective rays are linked exactly when their relocations are**, for the site colours: the
renaming of colours is injective, keeps the site colours, and keeps the arguments. -/
theorem dual_ray_iff {r s : Term signature} (hr : ObjectiveRay r) (hs : ObjectiveRay s) :
    Dual selectStable r s ↔ Dual selectStable (ρ.ray r) (ρ.ray s) := by
  rcases hr with hr | hr
  · rw [ray_plain ρ hr]
    exact ⟨fun h => absurd h.1 (PlainTerm.not_hasSelectedColour hr),
      fun h => absurd h.1 (PlainTerm.not_hasSelectedColour hr)⟩
  rcases hs with hs | hs
  · rw [ray_plain ρ hs]
    exact ⟨fun h => absurd h.2.1 (PlainTerm.not_hasSelectedColour hs),
      fun h => absurd h.2.1 (PlainTerm.not_hasSelectedColour hs)⟩
  obtain ⟨b, f, hf, u, hu, rfl⟩ := prefixRay_cases hr
  obtain ⟨b', g, hg, u', hu', rfl⟩ := prefixRay_cases hs
  rw [ray_colouredBy, ray_colouredBy, dual_colouredBy_iff hu hu', dual_colouredBy_iff hu hu',
    selectStable_colourMap_iff, selectStable_colourMap_iff]
  constructor
  · rintro ⟨h₁, h₂, hb, rfl, hθ⟩
    exact ⟨h₁, h₂, hb, rfl, hθ⟩
  · rintro ⟨h₁, h₂, hb, hfg, hθ⟩
    exact ⟨h₁, h₂, hb, ρ.colourMap_injective hfg, hθ⟩

/-- **Linked rays keep their solutions**: one colour renamed at both heads
(`sameLinkSolutions_colouredBy`). -/
theorem solutions {r s : Term signature} (hr : ObjectiveRay r) (hs : ObjectiveRay s)
    (hd : Dual selectStable r s) : SameLinkSolutions r s (ρ.ray r) (ρ.ray s) := by
  rcases hr with hr | hr
  · exact absurd hd.1 (PlainTerm.not_hasSelectedColour hr)
  rcases hs with hs | hs
  · exact absurd hd.2.1 (PlainTerm.not_hasSelectedColour hs)
  obtain ⟨b, f, hf, u, hu, rfl⟩ := prefixRay_cases hr
  obtain ⟨b', g, hg, u', hu', rfl⟩ := prefixRay_cases hs
  obtain ⟨-, -, -, rfl, -⟩ := (dual_colouredBy_iff hu hu').mp hd
  rw [ray_colouredBy, ray_colouredBy]
  exact sameLinkSolutions_colouredBy hf (ρ.colourMap_colourable hf) b b' u u'

/-- **A ray at a site, relocated, is at the image site.** -/
theorem ray_at {ℓ : StableSite} {r : Term signature} (hr : stableLocations.At ℓ r)
    (hpre : PrefixRay r) : stableLocations.At (ρ.map ℓ) (ρ.ray r) := by
  obtain ⟨b, f, hf, u, hu, rfl⟩ := prefixRay_cases hpre
  obtain ⟨π, hπ⟩ := hr
  have e : Term.app (.plain f) (fun _ => u) =
      Term.app (.plain ℓ.colour) (fun _ => Term.var (π.forward 0)) := by
    rw [← PlainTerm.underlying_eq hu]
    exact hπ
  injection e with hh ha
  injection hh with hfℓ
  subst hfℓ
  have hu' : u = Term.var (π.forward 0) := congrFun (eq_of_heq ha) ⟨0, zero_lt_arity hf⟩
  refine ⟨π, ?_⟩
  rw [ray_colouredBy]
  show Term.app (.plain (ρ.colourMap ℓ.colour)) (fun _ => Term.underlying u) =
    Term.app (.plain (ρ.map ℓ).colour) (fun _ => Term.var (π.forward 0))
  rw [colourMap_colour, hu']
  rfl

/-! ## Constellations, relocated -/

/-- **A constellation, relocated**: every ray relocated. -/
noncomputable abbrev relocate (Φ : RawConstellation signature) : RawConstellation signature :=
  Φ.mapRays ρ.ray

theorem relocate_disjointUnion (Φ Ψ : RawConstellation signature) :
    ρ.relocate (Φ.disjointUnion Ψ) = (ρ.relocate Φ).disjointUnion (ρ.relocate Ψ) :=
  RawConstellation.mapRays_disjointUnion _ _ _

variable {ρ} {Φ Ψ : RawConstellation signature}

/-- **A relocated objective constellation is objective.** -/
theorem objective_relocate (h : Φ.Objective) : (ρ.relocate Φ).Objective := fun r => by
  obtain ⟨r₀, -, hr⟩ := RawConstellation.mapRays_ray r
  rw [hr]
  exact ρ.objectiveRay_ray (h r₀)

/-- **An objective constellation corresponds link for link to its relocation** (#205), for the
site colours. -/
theorem linkCorrespondence (h : Φ.Objective) :
    Φ.LinkCorrespondence (ρ.relocate Φ) selectStable selectStable where
  shape := RawConstellation.mapRays_shape _ _
  dual_iff r s r' s' hr hs := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    exact ρ.dual_ray_iff (h r) (h s)
  solutions r s r' s' hr hs hd := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    exact ρ.solutions (h r) (h s) hd

/-- **A relocation is a recolouring** (#205) when every ray it moves is linked: then the
executions are equivalent and the entries the same. A ray it moves that is not linked would keep
its colour in an entry, which a renaming of colours changes. -/
theorem recolouring (h : Φ.Objective)
    (hlink : ∀ {i : Nat} (r : IndexedRay Φ i), ρ.ray r.value ≠ r.value →
      ∃ (j : Nat) (s : IndexedRay Φ j), Dual selectStable r.value s.value) :
    Φ.Recolouring (ρ.relocate Φ) selectStable selectStable where
  toLinkCorrespondence := linkCorrespondence h
  linkable_of_ne r r' hpos hne := by
    rw [RawConstellation.mapRays_value r' r hpos.symm] at hne
    exact hlink r (Ne.symm hne)

/-- **Located at `L`, a relocated constellation is located at the image of `L`**, in the one
system `stableLocations`. -/
theorem locatedAt_relocate {L : StableSite → Prop} (h : Φ.Objective)
    (hloc : stableLocations.LocatedAt L selectStable Φ) :
    stableLocations.LocatedAt (fun ℓ' => ∃ ℓ, L ℓ ∧ ρ.map ℓ = ℓ') selectStable (ρ.relocate Φ) := by
  intro i r' hsel
  obtain ⟨r, -, hr⟩ := RawConstellation.mapRays_ray r'
  rw [hr] at hsel ⊢
  rcases h r with hp | hpre
  · rw [ray_plain ρ hp] at hsel
    exact absurd hsel (PlainTerm.not_hasSelectedColour hp)
  · have hsel₀ : HasSelectedColour selectStable r.value := by
      obtain ⟨b, f, hf, u, hu, hru⟩ := prefixRay_cases hpre
      rw [hru, ray_colouredBy] at hsel
      rw [hru]
      rcases hsel with hs | ⟨_, hs⟩
      · exact Or.inl (ρ.selectStable_colourMap_iff.mp hs)
      · exact absurd hs (PlainTerm.not_hasSelectedColour hu)
    obtain ⟨ℓ, hℓ, hat⟩ := hloc r hsel₀
    exact ⟨ρ.map ℓ, ⟨ℓ, hℓ, rfl⟩, ρ.ray_at hat hpre⟩

/-- **A colour-separated linear pair at `L` relocates to one at the image of `L`** (#292's
`Locations.LinearPair`): objective, linear (links correspond), with the same support, and
located at the image. -/
theorem relocate_linearPair {L : StableSite → Prop}
    (h : stableLocations.LinearPair selectStable L Φ Ψ) :
    stableLocations.LinearPair selectStable (fun ℓ' => ∃ ℓ, L ℓ ∧ ρ.map ℓ = ℓ')
      (ρ.relocate Φ) (ρ.relocate Ψ) where
  opClosed := h.opClosed
  separated := h.separated
  objective_left := objective_relocate h.objective_left
  objective_right := objective_relocate h.objective_right
  support :=
    let ⟨N, hN⟩ := h.support
    ⟨N, by
      rw [← relocate_disjointUnion]
      intro i hi
      apply hN i
      simpa [RawConstellation.mapRays] using hi⟩
  linear := by
    rw [← relocate_disjointUnion]
    exact (linkCorrespondence (RawConstellation.Objective.disjointUnion h.objective_left h.objective_right)).atMostOnePartner
      h.linear
  located := by
    rw [← relocate_disjointUnion]
    exact locatedAt_relocate (RawConstellation.Objective.disjointUnion h.objective_left h.objective_right) h.located

section Observations

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  (hobj : (Φ.disjointUnion Ψ).Objective)
  (hlink : ∀ {i : Nat} (r : IndexedRay (Φ.disjointUnion Ψ) i), ρ.ray r.value ≠ r.value →
      ∃ (j : Nat) (s : IndexedRay (Φ.disjointUnion Ψ) j), Dual selectStable r.value s.value)
include hobj hlink

/-- **The relocated pair executes as the pair does**, multiplicities included, when every ray the
relocation moves is linked. -/
noncomputable def executionRaw_relocate :
    (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Ψ) selectStable).PresentationEquiv
      (rayInjectiveExecutionRaw hMGU ((ρ.relocate Φ).disjointUnion (ρ.relocate Ψ)) selectStable) :=
  relocate_disjointUnion ρ Φ Ψ ▸ rayInjectiveExecutionRaw_recolour hMGU (recolouring hobj hlink)

/-- **So orthogonality `⊥^fin` is kept**, on sets of entries. -/
theorem orthogonalFin_relocate_iff :
    OrthogonalFin hMGU selectStable Φ Ψ ↔
      OrthogonalFin hMGU selectStable (ρ.relocate Φ) (ρ.relocate Ψ) := by
  unfold OrthogonalFin
  rw [← relocate_disjointUnion, ← rayInjectiveExecutionEntries_recolour hMGU (recolouring hobj hlink)]

/-- **And `⊥^1`.** -/
theorem orthogonalOne_relocate_iff :
    OrthogonalOne hMGU selectStable Φ Ψ ↔
      OrthogonalOne hMGU selectStable (ρ.relocate Φ) (ρ.relocate Ψ) := by
  unfold OrthogonalOne
  rw [← relocate_disjointUnion, ← rayInjectiveExecutionEntries_recolour hMGU (recolouring hobj hlink)]

end Observations

/-! ## Shifting the conclusions: fresh sites, side by side -/

/-- **The shift by `k`**: the sequent address `(i, π)` becomes `(i + k, π)`, as when a context of
`k` formulas is put before the sequent. -/
def shift (k : Nat) : SiteRelocation where
  map
    | .address w => .address (w.1 + k, w.2)
    | .position w => .position (w.1 + k, w.2)
  injective {ℓ ℓ'} h := by
    cases ℓ with
    | address w =>
        cases ℓ' with
        | address w' =>
            have h' := StableSite.address.inj h
            simp only [Prod.mk.injEq] at h'
            rw [Prod.ext (by omega) h'.2]
        | position w' => cases h
    | position w =>
        cases ℓ' with
        | address w' => cases h
        | position w' =>
            have h' := StableSite.position.inj h
            simp only [Prod.mk.injEq] at h'
            rw [Prod.ext (by omega) h'.2]

theorem index_shift (k : Nat) (ℓ : StableSite) : ((shift k).map ℓ).index = ℓ.index + k := by
  cases ℓ <;> rfl

/-- **Shifted sites are fresh**: a site with index below `k` is not the shift by `k` of any
site. -/
theorem ne_shift {k : Nat} {ℓ : StableSite} (hℓ : ℓ.index < k) (ℓ' : StableSite) :
    (shift k).map ℓ' ≠ ℓ := fun h => by
  have := index_shift k ℓ'
  rw [h] at this
  omega

end SiteRelocation

namespace ProofStructure

variable {n m : Nat} {p : ProofStructure n} {q : ProofStructure m}

/-- **Two structures, the second shifted past the first's conclusions, use disjoint sites**: a
site of `p` has an index below `p`'s number of conclusions (`UsesSite.index_lt`), and a shifted
site of `q` has not. This is the conjugation of ES2022 Thm 6.7's ⊗ case that makes `Φ^ax_{S₁}`
and `Φ^ax_{S₂}` distinct, at the level of sites. -/
theorem usesSite_disjoint_shift (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hnamed : p.Named) {ℓ : StableSite} (hp : p.UsesSite ℓ) :
    ¬ ∃ ℓ', q.UsesSite ℓ' ∧ (SiteRelocation.shift p.conclusions.length).map ℓ' = ℓ :=
  fun ⟨ℓ', _, h⟩ => SiteRelocation.ne_shift (hp.index_lt hwf hcut hnamed) ℓ' h

/-- **The stable pair of `p` beside the shifted stable pair of `q`**: both located, at disjoint
sets of sites, in the one system `stableLocations`. Two separate statements and a disjointness: no
combined test or vehicle is built, and the shift leaves the uncoloured conclusion roots as they are. -/
theorem stable_context {choices : List Bool} {choices' : List Bool}
    (hwf : p.WellFormed = true) (hcut : p.cuts = []) (hnamed : p.Named)
    (hwf' : q.WellFormed = true) (hcut' : q.cuts = []) (hnamed' : q.Named)
    {Φ Ψ Φ' Ψ' Χ Ω Χ' Ω' : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) (hΦ' : p.stableTest? choices = some Φ')
    (hΨ' : p.stableVehicle? = some Ψ') (hΧ : q.test? choices' = some Χ)
    (hΩ : q.testVehicle? = some Ω) (hΧ' : q.stableTest? choices' = some Χ')
    (hΩ' : q.stableVehicle? = some Ω') :
    stableLocations.LinearPair selectStable p.UsesSite Φ' Ψ' ∧
      stableLocations.LinearPair selectStable
        (fun ℓ' => ∃ ℓ, q.UsesSite ℓ ∧ (SiteRelocation.shift p.conclusions.length).map ℓ = ℓ')
        ((SiteRelocation.shift p.conclusions.length).relocate Χ')
        ((SiteRelocation.shift p.conclusions.length).relocate Ω') ∧
      ∀ ℓ, p.UsesSite ℓ →
        ¬ ∃ ℓ', q.UsesSite ℓ' ∧ (SiteRelocation.shift p.conclusions.length).map ℓ' = ℓ :=
  ⟨stable_linearPair hwf hcut hnamed hΦ hΨ hΦ' hΨ',
    SiteRelocation.relocate_linearPair (stable_linearPair hwf' hcut' hnamed' hΧ hΩ hΧ' hΩ'),
    fun _ hℓ => usesSite_disjoint_shift hwf hcut hnamed hℓ⟩

end ProofStructure

end TranscendentalSyntax.MLL
