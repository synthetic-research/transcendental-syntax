import TranscendentalSyntax.StableRelocation

/-!
# Assembled stable pairs: roots shifted with sites, and two structures side by side

The next step of #58's C3 programme, gate (a), set by #294's review: shift a structure's
conclusion roots together with its sites, and relate two stable pairs side by side to the stable
pair of the structure that puts the two side by side. This module is a reconstruction (#58's
evidence label 6) from ES2022 Defs 4.9, 5.4 and 5.5 and the ⊗ case of Thm 6.7, which says: "By a
conjugation µ such that Φax_S1 and Φax_S2 are made distinct, we can relocate the atoms and obtain
a constellation Φµ ∈ (⟦⊢Γ⟧ ⅋ ⟦A⟧) ⊗ (⟦⊢Δ⟧ ⅋ ⟦B⟧) such that Φµ = µ(Φax_S1) ⊎ Φax_S2". Neither
source colours a test per site, or shifts a sequent's roots.

- **The full shift** (`SiteRelocation.fullRay`, `SiteRelocation.fullShift`). #294's
  `SiteRelocation.shift k` renames site colours only (`SiteRelocation.ray_plain`), so the roots
  `q_(i, π)(X)` of Def 5.4 stay. The full shift also renames the root symbols, `q_(i, π)` to
  `q_(i + k, π)` (`SiteRelocation.rootShift`, #215's `HeadRenaming`, injective and keeping
  arities). On an objective ray one of the two acts and the other does nothing
  (`SiteRelocation.fullRay_of_prefixRay`, `SiteRelocation.fullRay_of_plain`); the ray at a site
  goes to the ray at the shifted site and the root `q_w(X)` to `q_(w + k)(X)`
  (`SiteRelocation.fullRay_stableRay`, `SiteRelocation.fullRay_vertexTerm`).
- **What it keeps.** Links and their solutions, for the site colours
  (`SiteRelocation.linkCorrespondence_fullShift`); located constellations, linear pairs and
  members of `𝒰_L` go to the shifted sites (`SiteRelocation.locatedAt_fullShift`,
  `SiteRelocation.fullShift_linearPair`, `SiteRelocation.fullShift_linearAt`). When every coloured
  ray the shift moves is linked and every unlinked ray is an application, it is a recolouring up to
  `rootShift k` (`SiteRelocation.recolouringUpTo_fullShift`), so the entries are the original's
  with their roots renamed (`SiteRelocation.entries_fullShift`), and `⊥^fin`, `⊥^1` and `⊥^R` on
  sets of entries are kept (`SiteRelocation.orthogonalFin_fullShift_iff`,
  `SiteRelocation.orthogonalOne_fullShift_iff`, `SiteRelocation.orthogonalRoots_fullShift_iff`).
  `⊥^R` is kept because `Roots(Φ ⊎ Ψ)` is renamed as the entries are: both are the rays of the one
  union, so the roots move alike on both sides (`SiteRelocation.roots_fullShift`). A structure's
  stable pair meets both conditions (`ProofStructure.stable_prefixRay_linked`,
  `ProofStructure.stable_app`, `ProofStructure.stable_fullShift_observations`).
- **Two structures side by side** (`ProofStructure.juxtapose`): `p`'s positions, then `q`'s, every
  list of links `p`'s and then `q`'s, and no link between them; the structure of the MIX rule of
  ES2022 Figure 23 (ES2022: "the MIX rule corresponds to allowing disjoint union of
  proof-structures"). The library had no such construction. Two well-formed cut-free structures
  give a well-formed cut-free one (`ProofStructure.wellFormed_juxtapose`,
  `ProofStructure.cuts_juxtapose`), whose conclusions are `p`'s and then `q`'s
  (`ProofStructure.conclusions_juxtapose`). `p`'s names are kept and `q`'s shifted past `p`'s `k`
  conclusions (`ProofStructure.name?_juxtapose_left`, `ProofStructure.name?_juxtapose_right`), so
  every live position has a name when it has one on its side (`ProofStructure.named_juxtapose`), and
  the sites used are `p`'s and `q`'s shifted (`ProofStructure.usesSite_juxtapose_iff`).
- **The assembled pair** (`ProofStructure.stableTest?_juxtapose`,
  `ProofStructure.stableVehicle?_juxtapose`). For the combined switching `cp ++ cq`, the stable
  test of the juxtaposed structure is, up to equivalence of presentations, `p`'s stable test beside
  `q`'s fully shifted by `k`; its stable vehicle is `p`'s beside `q`'s fully shifted. The stars are
  the same, star for star; only their order differs (`ProofStructure.perm_sides`). This is the
  correspondence to the stable pair of the juxtaposed structure, roots `q_(i, ε)` and
  `q_(k + j, ε)` included: the structural encoding expected for the concatenated sequent `⊢ Γ, Δ`
  of a MIX. `juxtapose` carries no formulas, so this is not a sequent-level result: no typing of
  the juxtaposed structure is built from typings of the two sides, and it is not related to Def
  5.4's tests of `⊢ Γ, Δ` or to formula interpretations.
- **Not semantic MIX, nor coherence.** The linear pair and `𝒰_L` results below are membership in a
  linear located universe, not in a formula's behaviour: Thm 6.7's MIX case also needs a basis's
  formula-indexed sites, disjointness across all admissible elements and tests (not only these
  stable unions), and `A ⊗ B ⊆ A ⅋ B`. `assembled_entries` gives the entries of either side, not
  one star with all roots. The compatibility of shifts by `k` and `l` with one by `k + l`, the
  associativity of juxtaposition, and naturality under permuting conclusions are not treated.
- **What then follows** (`ProofStructure.sides_noLinkAcross`,
  `ProofStructure.assembled_linearPair`, `ProofStructure.assembled_linearAt`,
  `ProofStructure.sides_executionRaw`, `ProofStructure.assembled_entries`). The two sides have no
  link across, being located at disjoint sites. The assembled pair is a colour-separated linear pair
  (#292) at the sites of both sides (`ProofStructure.AssembledSite`), in the one system
  `stableLocations`; when both switching graphs are forests its union lies in `𝒰_L`. The execution
  of the two sides side by side is the two executions side by side, multiplicities included, and
  the entries of the assembled pair are `p`'s and `q`'s with their roots renamed by `rootShift k`.

**The ⊗ rule is not treated.** Thm 6.7's ⊗ case adds a tensor link over a conclusion of each side;
the atoms above it get new addresses, with a route through the new link, and the conclusions are
renumbered. That needs a relocation by a route prefix as well as a shift, and is not done here, so
nothing here is the ⊗ case of Thm 6.7; the juxtaposition is its MIX analogue. Nor are executions
and orthogonality transported up to the site renaming for arbitrary members of a behaviour, or one
operand relocated against a fixed test: the next step.

Readings: sets of entries under `hMGU`, and counting classes for `𝒰_L`. Scope: the library's
ray-injective execution, for well-formed cut-free proof-structures whose live positions have names
and whose test and vehicle are constructed. The library's diagrams are ray-injective, which ES2022
Def 2.16 does not ask for, so none of this is an instance of a printed result. Def 5.5's
conjugation and Def 6.1's relocation by adapter stars are not shown to agree with this renaming.
Not treated: freezing, closure of execution in the universe, cuts, a basis satisfying Def 6.1, and
Thm 6.7. `AssembledStablePairExamples` (`Calibration`) assembles two copies of `⊢ X⊥ ⅋ X` into
`⊢ X⊥ ⅋ X, Y⊥ ⅋ Y`, with the roots `q_(0, ε)` and `q_(1, ε)`.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## The full shift: sites and roots -/

/-- **A sequent vertex shifted past `k` conclusions**: `(i, π)` becomes `(i + k, π)`. -/
def SequentVertex.shiftIndex (k : Nat) (w : SequentVertex) : SequentVertex := (w.1 + k, w.2)

theorem SequentVertex.shiftIndex_injective {k : Nat} {w w' : SequentVertex}
    (h : w.shiftIndex k = w'.shiftIndex k) : w = w' := by
  unfold SequentVertex.shiftIndex at h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (by omega) h.2

namespace SiteRelocation

open Classical in
/-- **The renaming of roots by `k`**: the symbol `q_w` of a sequent vertex becomes `q_(w + k)`,
where `w + k` is `w` shifted past `k` conclusions; every other symbol is kept. -/
noncomputable def rootMap (k : Nat) (f : Nat) : Nat :=
  if h : ∃ w : SequentVertex, sequentSymbol w.code = f then
    sequentSymbol (h.choose.shiftIndex k).code
  else f

theorem rootMap_vertex (k : Nat) (w : SequentVertex) :
    rootMap k (sequentSymbol w.code) = sequentSymbol (w.shiftIndex k).code := by
  unfold rootMap
  split
  · next h =>
      rw [SequentVertex.code_injective (sequentSymbol_injective h.choose_spec)]
  · next h => exact absurd ⟨w, rfl⟩ h

theorem rootMap_other {k f : Nat} (hf : ¬ ∃ w : SequentVertex, sequentSymbol w.code = f) :
    rootMap k f = f := by
  unfold rootMap
  split
  · next h => exact absurd h hf
  · rfl

theorem rootMap_injective {k f g : Nat} (h : rootMap k f = rootMap k g) : f = g := by
  by_cases hf : ∃ w : SequentVertex, sequentSymbol w.code = f
  · obtain ⟨w, rfl⟩ := hf
    rw [rootMap_vertex] at h
    by_cases hg : ∃ w : SequentVertex, sequentSymbol w.code = g
    · obtain ⟨w', rfl⟩ := hg
      rw [rootMap_vertex] at h
      rw [SequentVertex.shiftIndex_injective
        (SequentVertex.code_injective (sequentSymbol_injective h))]
    · rw [rootMap_other hg] at h
      exact absurd ⟨_, h⟩ hg
  · rw [rootMap_other hf] at h
    by_cases hg : ∃ w : SequentVertex, sequentSymbol w.code = g
    · obtain ⟨w', rfl⟩ := hg
      rw [rootMap_vertex] at h
      exact absurd ⟨_, h.symm⟩ hf
    · rw [rootMap_other hg] at h
      exact h

theorem arity_rootMap (k f : Nat) : signature.arity (rootMap k f) = signature.arity f := by
  by_cases hf : ∃ w : SequentVertex, sequentSymbol w.code = f
  · obtain ⟨w, rfl⟩ := hf
    rw [rootMap_vertex, arity_sequentSymbol, arity_sequentSymbol]
  · rw [rootMap_other hf]

/-- **The renaming of roots by `k`, as a renaming of heads** (#215's `HeadRenaming`): it renames
the plain heads `q_w` and leaves coloured heads alone. -/
noncomputable def rootShift (k : Nat) : HeadRenaming signature where
  map := rootMap k
  arity_map := arity_rootMap k
  injective h := rootMap_injective h

/-- **A ray, fully shifted by `k`**: its site colour relocated by `shift k`, then its root symbol
renamed by `rootShift k`. On an objective ray, one of the two acts and the other does nothing. -/
noncomputable def fullRay (k : Nat) (t : Term signature) : Term signature :=
  (rootShift k).term ((shift k).ray t)

/-- **A constellation, fully shifted by `k`.** -/
noncomputable abbrev fullShift (k : Nat) (Φ : RawConstellation signature) :
    RawConstellation signature :=
  Φ.mapRays (fullRay k)

theorem fullShift_disjointUnion (k : Nat) (Φ Ψ : RawConstellation signature) :
    fullShift k (Φ.disjointUnion Ψ) = (fullShift k Φ).disjointUnion (fullShift k Ψ) :=
  RawConstellation.mapRays_disjointUnion _ _ _

/-- **Renaming heads keeps a term plain.** -/
theorem plainTerm_headRenaming (μ : HeadRenaming signature) {t : Term signature}
    (h : PlainTerm t) : PlainTerm (μ.term t) := by
  cases h with
  | var x => exact .var x
  | app f args h => exact .app _ _ fun i => h _

/-- On a ray with a colour at its head, the full shift is the relocation. -/
theorem fullRay_of_prefixRay (k : Nat) {r : Term signature} (h : PrefixRay r) :
    fullRay k r = (shift k).ray r := by
  obtain ⟨b, f, hf, u, -, rfl⟩ := prefixRay_cases h
  rfl

/-- On a plain ray, it is the renaming of roots. -/
theorem fullRay_of_plain (k : Nat) {r : Term signature} (h : PlainTerm r) :
    fullRay k r = (rootShift k).term r := by
  unfold fullRay
  rw [ray_plain _ h]

/-- **The ray at a site goes to the ray at the shifted site.** -/
theorem fullRay_stableRay (k : Nat) (b : Bool) (ℓ : StableSite) :
    fullRay k (stableRay b ℓ) = stableRay b ((shift k).map ℓ) := by
  have h : PrefixRay (stableRay b ℓ) :=
    ⟨b, _, ℓ.colour_colourable, fun _ => X, rfl, fun _ => plainTerm_X⟩
  rw [fullRay_of_prefixRay k h]
  exact ray_stableRay _ b ℓ

/-- **The root `q_w(X)` goes to the root `q_(w + k)(X)`.** -/
theorem fullRay_vertexTerm (k : Nat) (w : SequentVertex) :
    fullRay k (vertexTerm w X) = vertexTerm (w.shiftIndex k) X := by
  have h : PlainTerm (vertexTerm w X) := .app _ _ fun _ => plainTerm_X
  rw [fullRay_of_plain k h]
  show Term.app (.plain (rootMap k (sequentSymbol w.code))) (fun _ => X) =
    Term.app (.plain (sequentSymbol (w.shiftIndex k).code)) (fun _ => X)
  rw [rootMap_vertex]

theorem objectiveRay_fullRay (k : Nat) {r : Term signature} (h : ObjectiveRay r) :
    ObjectiveRay (fullRay k r) := by
  rcases h with h | h
  · rw [fullRay_of_plain k h]
    exact .inl (plainTerm_headRenaming _ h)
  · rw [fullRay_of_prefixRay k h]
    exact (shift k).objectiveRay_ray (.inr h)

/-- **Objective rays are linked exactly when their full shifts are**, for the site colours. -/
theorem dual_fullRay_iff (k : Nat) {r s : Term signature} (hr : ObjectiveRay r)
    (hs : ObjectiveRay s) :
    Dual selectStable r s ↔ Dual selectStable (fullRay k r) (fullRay k s) := by
  rcases hr with hr | hr
  · rw [fullRay_of_plain k hr]
    exact ⟨fun h => absurd h.1 (PlainTerm.not_hasSelectedColour hr),
      fun h => absurd h.1 (PlainTerm.not_hasSelectedColour (plainTerm_headRenaming _ hr))⟩
  rcases hs with hs | hs
  · rw [fullRay_of_plain k hs]
    exact ⟨fun h => absurd h.2.1 (PlainTerm.not_hasSelectedColour hs),
      fun h => absurd h.2.1 (PlainTerm.not_hasSelectedColour (plainTerm_headRenaming _ hs))⟩
  rw [fullRay_of_prefixRay k hr, fullRay_of_prefixRay k hs]
  exact (shift k).dual_ray_iff (.inr hr) (.inr hs)

/-- **Linked rays keep their solutions.** -/
theorem solutions_fullRay (k : Nat) {r s : Term signature} (hr : ObjectiveRay r)
    (hs : ObjectiveRay s) (hd : Dual selectStable r s) :
    SameLinkSolutions r s (fullRay k r) (fullRay k s) := by
  rcases hr with hr | hr
  · exact absurd hd.1 (PlainTerm.not_hasSelectedColour hr)
  rcases hs with hs | hs
  · exact absurd hd.2.1 (PlainTerm.not_hasSelectedColour hs)
  rw [fullRay_of_prefixRay k hr, fullRay_of_prefixRay k hs]
  exact (shift k).solutions (.inr hr) (.inr hs) hd

variable {k : Nat} {Φ Ψ : RawConstellation signature}

theorem objective_fullShift (h : Φ.Objective) : (fullShift k Φ).Objective := fun r => by
  obtain ⟨r₀, -, hr⟩ := RawConstellation.mapRays_ray r
  rw [hr]
  exact objectiveRay_fullRay k (h r₀)

/-- **An objective constellation corresponds link for link to its full shift** (#205), for the
site colours. -/
theorem linkCorrespondence_fullShift (h : Φ.Objective) :
    Φ.LinkCorrespondence (fullShift k Φ) selectStable selectStable where
  shape := RawConstellation.mapRays_shape _ _
  dual_iff r s r' s' hr hs := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    exact dual_fullRay_iff k (h r) (h s)
  solutions r s r' s' hr hs hd := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    exact solutions_fullRay k (h r) (h s) hd

/-- **The full shift is a recolouring up to the renaming of roots** (#215's
`RawConstellation.RecolouringUpTo`, with `rootShift k`), when every coloured ray the shift moves
is linked and every unlinked ray is an application. An unlinked plain ray is renamed at its head;
an unlinked coloured ray is not moved. -/
theorem recolouringUpTo_fullShift (h : Φ.Objective)
    (hlink : ∀ {i : Nat} (r : IndexedRay Φ i), (shift k).ray r.value ≠ r.value →
      ∃ (j : Nat) (s : IndexedRay Φ j), Dual selectStable r.value s.value)
    (happ : ∀ {i : Nat} (r : IndexedRay Φ i),
      (∀ (j : Nat) (s : IndexedRay Φ j), ¬ Dual selectStable r.value s.value) →
      ∃ (head : Head signature) (args : Fin head.arity → Term signature), r.value = .app head args) :
    Φ.RecolouringUpTo (fullShift k Φ) selectStable selectStable (rootShift k) where
  toLinkCorrespondence := linkCorrespondence_fullShift h
  unlinkable r r' hpos hnot := by
    rw [RawConstellation.mapRays_value r' r hpos.symm]
    rcases h r with hp | hpre
    · exact fullRay_of_plain k hp
    · have hfix : (shift k).ray r.value = r.value := Classical.byContradiction fun hne =>
        let ⟨j, s, hd⟩ := hlink r hne
        hnot j s hd
      rw [fullRay_of_prefixRay k hpre, hfix]
      obtain ⟨b, f, hf, u, -, hu⟩ := prefixRay_cases hpre
      rw [hu]
      rfl
  unlinkable_app := happ

theorem supportBelow_mapRays {f : Term signature → Term signature} {N : Nat}
    (h : Φ.SupportBelow N) : (Φ.mapRays f).SupportBelow N := fun i hi =>
  h i (by simpa [RawConstellation.mapRays] using hi)

theorem supportBelow_mapRays_iff {f : Term signature → Term signature} {N : Nat} :
    (Φ.mapRays f).SupportBelow N ↔ Φ.SupportBelow N :=
  ⟨fun h i hi => h i (by simpa [RawConstellation.mapRays] using hi), supportBelow_mapRays⟩

/-- **Located at `L`, a fully shifted constellation is located at the shift of `L`.** -/
theorem locatedAt_fullShift {L : StableSite → Prop} (h : Φ.Objective)
    (hloc : stableLocations.LocatedAt L selectStable Φ) :
    stableLocations.LocatedAt (fun ℓ' => ∃ ℓ, L ℓ ∧ (shift k).map ℓ = ℓ') selectStable
      (fullShift k Φ) := by
  intro i r' hsel
  obtain ⟨r, -, hr⟩ := RawConstellation.mapRays_ray r'
  rw [hr] at hsel ⊢
  rcases h r with hp | hpre
  · rw [fullRay_of_plain k hp] at hsel
    exact absurd hsel (PlainTerm.not_hasSelectedColour (plainTerm_headRenaming _ hp))
  · rw [fullRay_of_prefixRay k hpre] at hsel ⊢
    have hsel₀ : HasSelectedColour selectStable r.value := by
      obtain ⟨b, f, hf, u, hu, hru⟩ := prefixRay_cases hpre
      rw [hru, ray_colouredBy] at hsel
      rw [hru]
      rcases hsel with hs | ⟨_, hs⟩
      · exact Or.inl ((shift k).selectStable_colourMap_iff.mp hs)
      · exact absurd hs (PlainTerm.not_hasSelectedColour hu)
    obtain ⟨ℓ, hℓ, hat⟩ := hloc r hsel₀
    exact ⟨(shift k).map ℓ, ⟨ℓ, hℓ, rfl⟩, (shift k).ray_at hat hpre⟩

/-- **A colour-separated linear pair at `L` fully shifts to one at the shift of `L`** (#292's
`Locations.LinearPair`). -/
theorem fullShift_linearPair {L : StableSite → Prop}
    (h : stableLocations.LinearPair selectStable L Φ Ψ) :
    stableLocations.LinearPair selectStable (fun ℓ' => ∃ ℓ, L ℓ ∧ (shift k).map ℓ = ℓ')
      (fullShift k Φ) (fullShift k Ψ) where
  opClosed := h.opClosed
  separated := h.separated
  objective_left := objective_fullShift h.objective_left
  objective_right := objective_fullShift h.objective_right
  support :=
    let ⟨N, hN⟩ := h.support
    ⟨N, by
      rw [← fullShift_disjointUnion]
      exact supportBelow_mapRays hN⟩
  linear := by
    rw [← fullShift_disjointUnion]
    exact (linkCorrespondence_fullShift
      (RawConstellation.Objective.disjointUnion h.objective_left h.objective_right)).atMostOnePartner
      h.linear
  located := by
    rw [← fullShift_disjointUnion]
    exact locatedAt_fullShift
      (RawConstellation.Objective.disjointUnion h.objective_left h.objective_right) h.located

/-- **In `𝒰_L`, a fully shifted constellation is in `𝒰` at the shift of `L`.** -/
theorem fullShift_linearAt {L : StableSite → Prop} (hobj : Φ.Objective)
    (h : stableLocations.LinearAt selectStable L Φ) :
    stableLocations.LinearAt selectStable (fun ℓ' => ∃ ℓ, L ℓ ∧ (shift k).map ℓ = ℓ')
      (fullShift k Φ) :=
  have hc := linkCorrespondence_fullShift (k := k) hobj
  let ⟨⟨⟨N, hN⟩, hone, hf⟩, hloc⟩ := h
  ⟨⟨⟨N, supportBelow_mapRays hN⟩, hc.atMostOnePartner hone, hc.finiteClasses hf⟩,
    locatedAt_fullShift hobj hloc⟩

/-! ## The roots, fully shifted -/

private theorem starRays_map {σ : Signature} (f : Term σ → Term σ) :
    ∀ (m : Nat) (a : Fin m → Term σ), starRays m (fun i => f (a i)) = (starRays m a).map f
  | 0, _ => rfl
  | m + 1, a => by
      show f (a 0) :: starRays m (fun i => f (a i.succ)) = f (a 0) :: (starRays m _).map f
      rw [starRays_map f m]

theorem hasColour_fullRay {r : Term signature} (h : ObjectiveRay r) :
    (fullRay k r).hasColour = r.hasColour := by
  rcases h with h | h
  · rw [fullRay_of_plain k h, PlainTerm.hasColour_eq_false h,
      PlainTerm.hasColour_eq_false (plainTerm_headRenaming _ h)]
  · rw [fullRay_of_prefixRay k h]
    obtain ⟨b, f, hf, u, -, rfl⟩ := prefixRay_cases h
    rfl

/-- **The uncoloured rays of a fully shifted objective constellation** are its uncoloured rays,
renamed at their roots. -/
theorem rootRays_fullShift (h : Φ.Objective) (N : Nat) :
    (fullShift k Φ).rootRays N = (Φ.rootRays N).map (rootShift k).term := by
  unfold RawConstellation.rootRays
  rw [List.map_flatMap]
  congr 1
  funext i
  have e : fullShift k Φ i = (Φ i).map (RawStar.mapRays (fullRay k)) := rfl
  rw [e]
  cases hi : Φ i with
  | none => rfl
  | some s =>
      obtain ⟨m, a⟩ := s
      have hobj : ∀ t ∈ starRays m a, ObjectiveRay t := fun t ht => by
        obtain ⟨j, rfl⟩ := mem_starRays ht
        exact h ⟨m, a, hi, j⟩
      show (starRays m (fun j => fullRay k (a j))).filter (fun t => !t.hasColour) =
        ((starRays m a).filter fun t => !t.hasColour).map (rootShift k).term
      rw [starRays_map, List.filter_map]
      have hf : ((starRays m a).filter ((fun t => !t.hasColour) ∘ fullRay k)) =
          (starRays m a).filter fun t => !Term.hasColour t :=
        List.filter_congr fun t ht => by
          simp only [Function.comp, hasColour_fullRay (hobj t ht)]
      rw [hf]
      apply List.map_congr_left
      intro t ht
      obtain ⟨ht, hc⟩ := List.mem_filter.mp ht
      rcases hobj t ht with hp | hpre
      · exact fullRay_of_plain k hp
      · obtain ⟨b, f, hf, u, -, rfl⟩ := prefixRay_cases hpre
        exact absurd hc (by simp [colouredBy, Term.hasColour])

private theorem star_ofList_map {σ : Signature} (g : Term σ → Term σ) (L : List (Term σ)) :
    (⟨(L.map g).length, fun j => (L.map g).get j⟩ : RawStar σ) =
      ⟨L.length, fun j => g (L.get j)⟩ := by
  have key : ∀ {n n' : Nat} (h : n = n') (f : Fin n → Term σ) (f' : Fin n' → Term σ),
      (∀ i, f i = f' (Fin.cast h i)) → (⟨n, f⟩ : RawStar σ) = ⟨n', f'⟩ := by
    intro n n' h f f' H
    subst h
    exact congrArg (Sigma.mk n) (funext fun i => H i)
  exact key (List.length_map _) _ _ fun i => by simp

/-- **The star of uncoloured rays, fully shifted**, is the star of uncoloured rays renamed at its
roots. -/
theorem roots_fullShift (h : Φ.Objective) (N : Nat) :
    (fullShift k Φ).roots N = UnorderedAlphaStar.mapHeads (rootShift k) (Φ.roots N) := by
  unfold RawConstellation.roots
  rw [UnorderedAlphaStar.mapHeads_mk, rootRays_fullShift h, star_ofList_map]
  rfl

/-! ## Observations, up to the renaming of roots -/

section Observations

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  (hobj : (Φ.disjointUnion Ψ).Objective)
  (hlink : ∀ {i : Nat} (r : IndexedRay (Φ.disjointUnion Ψ) i), (shift k).ray r.value ≠ r.value →
      ∃ (j : Nat) (s : IndexedRay (Φ.disjointUnion Ψ) j), Dual selectStable r.value s.value)
  (happ : ∀ {i : Nat} (r : IndexedRay (Φ.disjointUnion Ψ) i),
      (∀ (j : Nat) (s : IndexedRay (Φ.disjointUnion Ψ) j), ¬ Dual selectStable r.value s.value) →
      ∃ (head : Head signature) (args : Fin head.arity → Term signature), r.value = .app head args)
include hobj hlink happ

/-- **The entries of the fully shifted pair are those of the pair, their roots renamed** by
`rootShift k` (#215's `rayInjectiveExecutionEntries_recolourUpTo`). -/
theorem entries_fullShift (s : UnorderedAlphaStar signature) :
    rayInjectiveExecutionEntries hMGU ((fullShift k Φ).disjointUnion (fullShift k Ψ)) selectStable s ↔
      ∃ t, rayInjectiveExecutionEntries hMGU (Φ.disjointUnion Ψ) selectStable t ∧
        UnorderedAlphaStar.mapHeads (rootShift k) t = s := by
  rw [← fullShift_disjointUnion]
  exact rayInjectiveExecutionEntries_recolourUpTo hMGU (recolouringUpTo_fullShift hobj hlink happ) s

/-- **So `⊥^fin` is kept**, on sets of entries: the renaming is injective. -/
theorem orthogonalFin_fullShift_iff :
    OrthogonalFin hMGU selectStable Φ Ψ ↔
      OrthogonalFin hMGU selectStable (fullShift k Φ) (fullShift k Ψ) := by
  unfold OrthogonalFin
  rw [← fullShift_disjointUnion]
  exact (finiteEntries_recolourUpTo_iff hMGU (recolouringUpTo_fullShift hobj hlink happ)).symm

/-- **And `⊥^1`.** -/
theorem orthogonalOne_fullShift_iff :
    OrthogonalOne hMGU selectStable Φ Ψ ↔
      OrthogonalOne hMGU selectStable (fullShift k Φ) (fullShift k Ψ) := by
  unfold OrthogonalOne
  rw [← fullShift_disjointUnion]
  exact (singleEntry_recolourUpTo_iff hMGU (recolouringUpTo_fullShift hobj hlink happ)).symm

/-- **And `⊥^R`**, on sets of entries: the roots `Roots(Φ ⊎ Ψ)` are renamed as the entries are,
since they are rays of the same union (`roots_fullShift`). -/
theorem orthogonalRoots_fullShift_iff :
    OrthogonalRoots hMGU selectStable Φ Ψ ↔
      OrthogonalRoots hMGU selectStable (fullShift k Φ) (fullShift k Ψ) := by
  unfold OrthogonalRoots
  rw [← fullShift_disjointUnion]
  have hE := rayInjectiveExecutionEntries_recolourUpTo hMGU
    (recolouringUpTo_fullShift hobj hlink happ)
  constructor
  · rintro ⟨N, hN, hroots⟩
    refine ⟨N, supportBelow_mapRays hN, fun s => ?_⟩
    rw [hE s, roots_fullShift hobj]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [(hroots t).mp ht]
    · rintro rfl
      exact ⟨_, (hroots _).mpr rfl, rfl⟩
  · rintro ⟨N, hN, hroots⟩
    refine ⟨N, supportBelow_mapRays_iff.mp hN, fun t => ?_⟩
    have ht := hroots (UnorderedAlphaStar.mapHeads (rootShift k) t)
    rw [hE, roots_fullShift hobj] at ht
    constructor
    · intro h
      exact UnorderedAlphaStar.mapHeads_injective _ (ht.mp ⟨t, h, rfl⟩)
    · rintro rfl
      obtain ⟨t', ht', he⟩ := ht.mpr rfl
      rwa [UnorderedAlphaStar.mapHeads_injective _ he] at ht'

end Observations

end SiteRelocation

namespace ProofStructure

open SiteRelocation

/-! ## The stable pair of a structure, fully shifted -/

section StableShift

variable {n : Nat} {p : ProofStructure n} (hwf : p.WellFormed = true) (hcut : p.cuts = [])
  (hnamed : p.Named) {choices : List Bool} {Φ Ψ Φ' Ψ' : RawConstellation signature}
  (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ)
  (hΦ' : p.stableTest? choices = some Φ') (hΨ' : p.stableVehicle? = some Ψ')
include hwf hcut hnamed hΦ hΨ hΦ' hΨ'

/-- **Every coloured ray of the stable union is linked**: its original ray is an address or a
`c`-ray, which has a partner (`test_vehicle_uniquePartners`), and links correspond. -/
theorem stable_prefixRay_linked {i : Nat} (r : IndexedRay (Φ'.disjointUnion Ψ') i)
    (hpre : PrefixRay r.value) :
    ∃ (j : Nat) (s : IndexedRay (Φ'.disjointUnion Ψ') j), Dual selectStable r.value s.value := by
  have corr := stable_linkCorrespondence hwf hcut hnamed hΦ hΨ hΦ' hΨ'
  let r₀ := r.across corr.symm.shape
  have hrel := (stable_union hwf hcut hΦ hΨ hΦ' hΨ').2.2.ray r₀ r rfl
  have hsel : HasSelectedColour selectCT r₀.value := by
    revert hrel hpre
    generalize r₀.value = t
    generalize r.value = t'
    intro hpre hrel
    cases hrel with
    | address b v c π _ => exact Or.inl (Or.inr rfl)
    | position b w _ => exact Or.inl (Or.inl rfl)
    | root w _ =>
        obtain ⟨_, _, _, _, h, _⟩ := hpre
        cases h
  obtain ⟨j, s, hd, -⟩ := test_vehicle_uniquePartners hwf hcut hΦ hΨ r₀ hsel
  exact ⟨j, s.across corr.shape, (corr.dual_iff r₀ s r (s.across corr.shape) rfl rfl).mp hd⟩

omit hnamed in
/-- **Every ray of the stable union is an application**: a ray at a site, or a root. -/
theorem stable_app {i : Nat} (r : IndexedRay (Φ'.disjointUnion Ψ') i) :
    ∃ (head : Head signature) (args : Fin head.arity → Term signature), r.value = .app head args := by
  obtain ⟨t, hrel⟩ := (stable_union hwf hcut hΦ hΨ hΦ' hΨ').2.2.exists_left r
  revert hrel
  generalize r.value = t'
  intro hrel
  cases hrel <;> exact ⟨_, _, rfl⟩

/-- **The fully shifted stable union is a recolouring of the stable union up to the renaming of
roots** `rootShift k`: the moved coloured rays are linked, and the roots `q_w(X)` become
`q_(w + k)(X)`. -/
theorem stable_recolouringUpTo_fullShift (k : Nat) :
    (Φ'.disjointUnion Ψ').RecolouringUpTo (fullShift k (Φ'.disjointUnion Ψ')) selectStable
      selectStable (rootShift k) :=
  have hpair := stable_linearPair hwf hcut hnamed hΦ hΨ hΦ' hΨ'
  recolouringUpTo_fullShift hpair.objective
    (fun r hne => by
      rcases hpair.objective r with hp | hpre
      · exact absurd (ray_plain _ hp) hne
      · exact stable_prefixRay_linked hwf hcut hnamed hΦ hΨ hΦ' hΨ' r hpre)
    (fun r _ => stable_app hwf hcut hΦ hΨ hΦ' hΨ' r)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (k : Nat)

/-- **The observations of the stable pair, fully shifted**: the entries are renamed at their roots
by `rootShift k`, and `⊥^fin`, `⊥^1` and `⊥^R` on sets of entries are kept. -/
theorem stable_fullShift_observations :
    (∀ s, rayInjectiveExecutionEntries hMGU
        ((fullShift k Φ').disjointUnion (fullShift k Ψ')) selectStable s ↔
      ∃ t, rayInjectiveExecutionEntries hMGU (Φ'.disjointUnion Ψ') selectStable t ∧
        UnorderedAlphaStar.mapHeads (rootShift k) t = s) ∧
    (OrthogonalFin hMGU selectStable Φ' Ψ' ↔
      OrthogonalFin hMGU selectStable (fullShift k Φ') (fullShift k Ψ')) ∧
    (OrthogonalOne hMGU selectStable Φ' Ψ' ↔
      OrthogonalOne hMGU selectStable (fullShift k Φ') (fullShift k Ψ')) ∧
    (OrthogonalRoots hMGU selectStable Φ' Ψ' ↔
      OrthogonalRoots hMGU selectStable (fullShift k Φ') (fullShift k Ψ')) := by
  have hpair := stable_linearPair hwf hcut hnamed hΦ hΨ hΦ' hΨ'
  have hobj : (Φ'.disjointUnion Ψ').Objective := hpair.objective
  have hlink : ∀ {i : Nat} (r : IndexedRay (Φ'.disjointUnion Ψ') i),
      (shift k).ray r.value ≠ r.value →
      ∃ (j : Nat) (s : IndexedRay (Φ'.disjointUnion Ψ') j), Dual selectStable r.value s.value :=
    fun r hne => by
      rcases hobj r with hp | hpre
      · exact absurd (ray_plain _ hp) hne
      · exact stable_prefixRay_linked hwf hcut hnamed hΦ hΨ hΦ' hΨ' r hpre
  have happ := fun {i : Nat} (r : IndexedRay (Φ'.disjointUnion Ψ') i)
    (_ : ∀ (j : Nat) (s : IndexedRay (Φ'.disjointUnion Ψ') j), ¬ Dual selectStable r.value s.value) =>
    stable_app hwf hcut hΦ hΨ hΦ' hΨ' r
  exact ⟨entries_fullShift hMGU hobj hlink happ, orthogonalFin_fullShift_iff hMGU hobj hlink happ,
    orthogonalOne_fullShift_iff hMGU hobj hlink happ,
    orthogonalRoots_fullShift_iff hMGU hobj hlink happ⟩

end StableShift

end ProofStructure

/-! ## Two structures side by side -/

/-- A tensor or par link, its positions embedded by `τ`. -/
def BinaryLink.embed {n N : Nat} (τ : Fin n → Fin N) (l : BinaryLink n) : BinaryLink N :=
  ⟨τ l.principal, τ l.left, τ l.right⟩

namespace ProofStructure

open SiteRelocation

variable {n m : Nat}

/-- An axiom or cut link, its ends embedded by `τ`. -/
def edgeEmbed {N : Nat} (τ : Fin n → Fin N) (e : Edge n) : Edge N := (τ e.1, τ e.2)

/-- **Two structures side by side** (the MIX rule of ES2022 Figure 23 on proof-structures): `p`'s
positions first, as `Fin.castAdd m`, then `q`'s, as `Fin.natAdd n`; every list of links is
`p`'s, embedded, then `q`'s. No link joins the two. -/
def juxtapose (p : ProofStructure n) (q : ProofStructure m) : ProofStructure (n + m) where
  live := p.live.map (Fin.castAdd m) ++ q.live.map (Fin.natAdd n)
  axioms := p.axioms.map (edgeEmbed (Fin.castAdd m)) ++ q.axioms.map (edgeEmbed (Fin.natAdd n))
  tensors := p.tensors.map (BinaryLink.embed (Fin.castAdd m)) ++
    q.tensors.map (BinaryLink.embed (Fin.natAdd n))
  pars := p.pars.map (BinaryLink.embed (Fin.castAdd m)) ++
    q.pars.map (BinaryLink.embed (Fin.natAdd n))
  cuts := p.cuts.map (edgeEmbed (Fin.castAdd m)) ++ q.cuts.map (edgeEmbed (Fin.natAdd n))

/-! ### The two embeddings -/

theorem castAdd_inj {a b : Fin n} : Fin.castAdd m a = Fin.castAdd m b ↔ a = b :=
  ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => h ▸ rfl⟩

theorem natAdd_inj {a b : Fin m} : Fin.natAdd n a = Fin.natAdd n b ↔ a = b :=
  ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => h ▸ rfl⟩

theorem castAdd_ne_natAdd (a : Fin n) (b : Fin m) : Fin.castAdd m a ≠ Fin.natAdd n b := fun h => by
  have := congrArg Fin.val h
  simp at this
  omega

theorem natAdd_ne_castAdd (a : Fin n) (b : Fin m) : Fin.natAdd n b ≠ Fin.castAdd m a :=
  fun h => castAdd_ne_natAdd a b h.symm

theorem beq_castAdd (a b : Fin n) : (Fin.castAdd m a == Fin.castAdd m b) = (a == b) := by
  by_cases h : a = b
  · subst h
    simp
  · rw [beq_false_of_ne h, beq_false_of_ne fun e => h (castAdd_inj.mp e)]

theorem beq_natAdd (a b : Fin m) : (Fin.natAdd n a == Fin.natAdd n b) = (a == b) := by
  by_cases h : a = b
  · subst h
    simp
  · rw [beq_false_of_ne h, beq_false_of_ne fun e => h (natAdd_inj.mp e)]

theorem beq_castAdd_natAdd (a : Fin n) (b : Fin m) : (Fin.castAdd m a == Fin.natAdd n b) = false :=
  beq_false_of_ne (castAdd_ne_natAdd a b)

theorem beq_natAdd_castAdd (a : Fin n) (b : Fin m) : (Fin.natAdd n b == Fin.castAdd m a) = false :=
  beq_false_of_ne (natAdd_ne_castAdd a b)

theorem idxOf_map_of_injective {N : Nat} {τ : Fin n → Fin N} (hτ : ∀ a b, τ a = τ b → a = b)
    (l : List (Fin n)) (a : Fin n) : (l.map τ).idxOf (τ a) = l.idxOf a := by
  unfold List.idxOf
  rw [List.findIdx_map]
  congr 1
  funext x
  simp only [Function.comp]
  by_cases h : x = a
  · subst h
    simp
  · rw [beq_false_of_ne h, beq_false_of_ne fun e => h (hτ x a e)]

private theorem sum_map_eq_zero {α : Type} {f : α → Nat} :
    ∀ {l : List α}, (∀ x ∈ l, f x = 0) → (l.map f).sum = 0
  | [], _ => rfl
  | a :: l, h => by
      rw [List.map_cons, List.sum_cons, h a List.mem_cons_self,
        sum_map_eq_zero fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-! ### Counting links -/

variable {p : ProofStructure n} {q : ProofStructure m}

theorem endCount_castAdd (v : Fin n) (e : Edge n) :
    endCount (Fin.castAdd m v) (edgeEmbed (Fin.castAdd m) e) = endCount v e := by
  simp [endCount, edgeEmbed, castAdd_inj]

theorem endCount_natAdd (v : Fin m) (e : Edge m) :
    endCount (Fin.natAdd n v) (edgeEmbed (Fin.natAdd n) e) = endCount v e := by
  simp [endCount, edgeEmbed, natAdd_inj]

theorem endCount_castAdd_natAdd (v : Fin n) (e : Edge m) :
    endCount (Fin.castAdd m v) (edgeEmbed (Fin.natAdd n) e) = 0 := by
  simp [endCount, edgeEmbed, natAdd_ne_castAdd]

theorem endCount_natAdd_castAdd (v : Fin m) (e : Edge n) :
    endCount (Fin.natAdd n v) (edgeEmbed (Fin.castAdd m) e) = 0 := by
  simp [endCount, edgeEmbed, castAdd_ne_natAdd]

theorem premiseCount_castAdd (v : Fin n) (l : BinaryLink n) :
    premiseCount (Fin.castAdd m v) (l.embed (Fin.castAdd m)) = premiseCount v l := by
  simp [premiseCount, BinaryLink.embed, castAdd_inj]

theorem premiseCount_natAdd (v : Fin m) (l : BinaryLink m) :
    premiseCount (Fin.natAdd n v) (l.embed (Fin.natAdd n)) = premiseCount v l := by
  simp [premiseCount, BinaryLink.embed, natAdd_inj]

theorem premiseCount_castAdd_natAdd (v : Fin n) (l : BinaryLink m) :
    premiseCount (Fin.castAdd m v) (l.embed (Fin.natAdd n)) = 0 := by
  simp [premiseCount, BinaryLink.embed, natAdd_ne_castAdd]

theorem premiseCount_natAdd_castAdd (v : Fin m) (l : BinaryLink n) :
    premiseCount (Fin.natAdd n v) (l.embed (Fin.castAdd m)) = 0 := by
  simp [premiseCount, BinaryLink.embed, castAdd_ne_natAdd]

theorem principalCount_castAdd (v : Fin n) (l : BinaryLink n) :
    principalCount (Fin.castAdd m v) (l.embed (Fin.castAdd m)) = principalCount v l := by
  simp [principalCount, BinaryLink.embed, castAdd_inj]

theorem principalCount_natAdd (v : Fin m) (l : BinaryLink m) :
    principalCount (Fin.natAdd n v) (l.embed (Fin.natAdd n)) = principalCount v l := by
  simp [principalCount, BinaryLink.embed, natAdd_inj]

theorem principalCount_castAdd_natAdd (v : Fin n) (l : BinaryLink m) :
    principalCount (Fin.castAdd m v) (l.embed (Fin.natAdd n)) = 0 := by
  simp [principalCount, BinaryLink.embed, natAdd_ne_castAdd]

theorem principalCount_natAdd_castAdd (v : Fin m) (l : BinaryLink n) :
    principalCount (Fin.natAdd n v) (l.embed (Fin.castAdd m)) = 0 := by
  simp [principalCount, BinaryLink.embed, castAdd_ne_natAdd]

theorem introCount_juxtapose_left (v : Fin n) :
    (p.juxtapose q).introCount (Fin.castAdd m v) = p.introCount v := by
  rw [introCount_eq_sum, introCount_eq_sum]
  simp only [juxtapose, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    endCount_castAdd, principalCount_castAdd]
  rw [sum_map_eq_zero (fun e _ => endCount_castAdd_natAdd v e),
    sum_map_eq_zero (fun l _ => principalCount_castAdd_natAdd v l),
    sum_map_eq_zero (fun l _ => principalCount_castAdd_natAdd v l)]
  simp

theorem introCount_juxtapose_right (v : Fin m) :
    (p.juxtapose q).introCount (Fin.natAdd n v) = q.introCount v := by
  rw [introCount_eq_sum, introCount_eq_sum]
  simp only [juxtapose, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    endCount_natAdd, principalCount_natAdd]
  rw [sum_map_eq_zero (fun e _ => endCount_natAdd_castAdd v e),
    sum_map_eq_zero (fun l _ => principalCount_natAdd_castAdd v l),
    sum_map_eq_zero (fun l _ => principalCount_natAdd_castAdd v l)]
  simp

theorem useCount_juxtapose_left (v : Fin n) :
    (p.juxtapose q).useCount (Fin.castAdd m v) = p.useCount v := by
  rw [useCount_eq_sum, useCount_eq_sum]
  simp only [juxtapose, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    endCount_castAdd, premiseCount_castAdd]
  rw [sum_map_eq_zero (fun e _ => endCount_castAdd_natAdd v e),
    sum_map_eq_zero (fun l _ => premiseCount_castAdd_natAdd v l),
    sum_map_eq_zero (fun l _ => premiseCount_castAdd_natAdd v l)]
  simp only [Nat.add_zero]

theorem useCount_juxtapose_right (v : Fin m) :
    (p.juxtapose q).useCount (Fin.natAdd n v) = q.useCount v := by
  rw [useCount_eq_sum, useCount_eq_sum]
  simp only [juxtapose, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    endCount_natAdd, premiseCount_natAdd]
  rw [sum_map_eq_zero (fun e _ => endCount_natAdd_castAdd v e),
    sum_map_eq_zero (fun l _ => premiseCount_natAdd_castAdd v l),
    sum_map_eq_zero (fun l _ => premiseCount_natAdd_castAdd v l)]
  simp only [Nat.zero_add]

/-- **The conclusions side by side**: `p`'s, then `q`'s. -/
theorem conclusions_juxtapose :
    (p.juxtapose q).conclusions =
      p.conclusions.map (Fin.castAdd m) ++ q.conclusions.map (Fin.natAdd n) := by
  unfold conclusions
  rw [show (p.juxtapose q).live = p.live.map (Fin.castAdd m) ++ q.live.map (Fin.natAdd n) from rfl,
    List.filter_append, List.filter_map, List.filter_map]
  congr 2
  · apply List.filter_congr
    intro v _
    simp only [Function.comp, useCount_juxtapose_left]
  · apply List.filter_congr
    intro v _
    simp only [Function.comp, useCount_juxtapose_right]

/-! ### Well formed and cut-free -/

theorem cuts_juxtapose (hcut : p.cuts = []) (hcut' : q.cuts = []) :
    (p.juxtapose q).cuts = [] := by
  simp [juxtapose, hcut, hcut']

theorem mem_live_juxtapose {x : Fin (n + m)} (hx : x ∈ (p.juxtapose q).live) :
    (∃ v ∈ p.live, x = Fin.castAdd m v) ∨ ∃ v ∈ q.live, x = Fin.natAdd n v := by
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact .inl ⟨v, hv, rfl⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact .inr ⟨v, hv, rfl⟩

theorem castAdd_mem_live {v : Fin n} (hv : v ∈ p.live) :
    Fin.castAdd m v ∈ (p.juxtapose q).live :=
  List.mem_append_left _ (List.mem_map_of_mem hv)

theorem natAdd_mem_live {v : Fin m} (hv : v ∈ q.live) :
    Fin.natAdd n v ∈ (p.juxtapose q).live :=
  List.mem_append_right _ (List.mem_map_of_mem hv)

/-- **Side by side, two well-formed cut-free structures are a well-formed cut-free structure**
(Def 4.1's constraints, `wellFormed_iff`). -/
theorem wellFormed_juxtapose (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hwf' : q.WellFormed = true) (hcut' : q.cuts = []) : (p.juxtapose q).WellFormed = true := by
  obtain ⟨hnd, hax, hlk, -, hcnt⟩ := (wellFormed_iff p).mp hwf
  obtain ⟨hnd', hax', hlk', -, hcnt'⟩ := (wellFormed_iff q).mp hwf'
  refine (wellFormed_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (p.live.map (Fin.castAdd m) ++ q.live.map (Fin.natAdd n)).Nodup
    rw [List.nodup_append]
    refine ⟨List.Pairwise.map _ (fun a b h e => h (castAdd_inj.mp e)) hnd,
      List.Pairwise.map _ (fun a b h e => h (natAdd_inj.mp e)) hnd', fun a ha b hb => ?_⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
    exact castAdd_ne_natAdd x y
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      exact ⟨castAdd_mem_live (hax e₀ he₀).1, castAdd_mem_live (hax e₀ he₀).2⟩
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      exact ⟨natAdd_mem_live (hax' e₀ he₀).1, natAdd_mem_live (hax' e₀ he₀).2⟩
  · intro l hl
    have hl' : l ∈ (p.tensors ++ p.pars).map (BinaryLink.embed (Fin.castAdd m)) ∨
        l ∈ (q.tensors ++ q.pars).map (BinaryLink.embed (Fin.natAdd n)) := by
      simp only [juxtapose, List.mem_append, List.mem_map] at hl
      simp only [List.mem_map, List.mem_append]
      rcases hl with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact .inl ⟨a, .inl ha, rfl⟩
      · exact .inr ⟨a, .inl ha, rfl⟩
      · exact .inl ⟨a, .inr ha, rfl⟩
      · exact .inr ⟨a, .inr ha, rfl⟩
    rcases hl' with hl' | hl'
    · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl'
      obtain ⟨h₁, h₂, h₃⟩ := hlk l₀ hl₀
      exact ⟨castAdd_mem_live h₁, castAdd_mem_live h₂, castAdd_mem_live h₃⟩
    · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl'
      obtain ⟨h₁, h₂, h₃⟩ := hlk' l₀ hl₀
      exact ⟨natAdd_mem_live h₁, natAdd_mem_live h₂, natAdd_mem_live h₃⟩
  · rw [cuts_juxtapose hcut hcut']
    intro e he
    cases he
  · intro x hx
    rcases mem_live_juxtapose hx with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · rw [introCount_juxtapose_left, useCount_juxtapose_left]
      exact hcnt v hv
    · rw [introCount_juxtapose_right, useCount_juxtapose_right]
      exact hcnt' v hv

/-! ### Parents, climbs, names and addresses -/

private theorem option_map_or {α β : Type} (f : α → β) (a b : Option α) :
    (a.or b).map f = (a.map f).or (b.map f) := by
  cases a <;> rfl

private theorem find?_false {α : Type} (L : List α) : L.find? (fun _ => false) = none :=
  List.find?_eq_none.mpr fun _ _ => by simp

theorem find?_juxtapose_left (v : Fin n) :
    ((p.juxtapose q).tensors ++ (p.juxtapose q).pars).find?
        (fun l => l.left == Fin.castAdd m v || l.right == Fin.castAdd m v) =
      ((p.tensors ++ p.pars).find? (fun l => l.left == v || l.right == v)).map
        (BinaryLink.embed (Fin.castAdd m)) := by
  simp only [juxtapose, List.find?_append, List.find?_map, Function.comp_def, BinaryLink.embed,
    beq_castAdd, beq_natAdd_castAdd, Bool.or_false, find?_false, Option.map_none, Option.or_none, option_map_or]

theorem find?_juxtapose_right (v : Fin m) :
    ((p.juxtapose q).tensors ++ (p.juxtapose q).pars).find?
        (fun l => l.left == Fin.natAdd n v || l.right == Fin.natAdd n v) =
      ((q.tensors ++ q.pars).find? (fun l => l.left == v || l.right == v)).map
        (BinaryLink.embed (Fin.natAdd n)) := by
  simp only [juxtapose, List.find?_append, List.find?_map, Function.comp_def, BinaryLink.embed,
    beq_natAdd, beq_castAdd_natAdd, Bool.or_false, find?_false, Option.map_none, Option.none_or, option_map_or]

theorem parent?_juxtapose_left (v : Fin n) :
    (p.juxtapose q).parent? (Fin.castAdd m v) =
      (p.parent? v).map fun wb => (Fin.castAdd m wb.1, wb.2) := by
  unfold parent?
  rw [find?_juxtapose_left]
  cases (p.tensors ++ p.pars).find? (fun l => l.left == v || l.right == v) with
  | none => rfl
  | some l => simp only [Option.map_some, BinaryLink.embed, beq_castAdd]

theorem parent?_juxtapose_right (v : Fin m) :
    (p.juxtapose q).parent? (Fin.natAdd n v) =
      (q.parent? v).map fun wb => (Fin.natAdd n wb.1, wb.2) := by
  unfold parent?
  rw [find?_juxtapose_right]
  cases (q.tensors ++ q.pars).find? (fun l => l.left == v || l.right == v) with
  | none => rfl
  | some l => simp only [Option.map_some, BinaryLink.embed, beq_natAdd]

theorem climb_juxtapose_left : ∀ (fuel : Nat) (v : Fin n) (path : List Branch),
    (p.juxtapose q).climb fuel (Fin.castAdd m v) path =
      (p.climb fuel v path).map fun cπ => (Fin.castAdd m cπ.1, cπ.2)
  | 0, v, path => by
      unfold climb
      rw [parent?_juxtapose_left]
      cases p.parent? v <;> rfl
  | fuel + 1, v, path => by
      unfold climb
      rw [parent?_juxtapose_left]
      cases p.parent? v with
      | none => rfl
      | some wb => exact climb_juxtapose_left fuel wb.1 (wb.2 :: path)

theorem climb_juxtapose_right : ∀ (fuel : Nat) (v : Fin m) (path : List Branch),
    (p.juxtapose q).climb fuel (Fin.natAdd n v) path =
      (q.climb fuel v path).map fun cπ => (Fin.natAdd n cπ.1, cπ.2)
  | 0, v, path => by
      unfold climb
      rw [parent?_juxtapose_right]
      cases q.parent? v <;> rfl
  | fuel + 1, v, path => by
      unfold climb
      rw [parent?_juxtapose_right]
      cases q.parent? v with
      | none => rfl
      | some wb => exact climb_juxtapose_right fuel wb.1 (wb.2 :: path)

/-- **A climb that ends goes on ending with more fuel.** -/
theorem climb_add (p : ProofStructure n) : ∀ (fuel k : Nat) (v : Fin n) (path : List Branch)
    {r : Fin n × List Branch}, p.climb fuel v path = some r → p.climb (fuel + k) v path = some r
  | 0, k, v, path, r, h => by
      unfold climb at h
      cases hp : p.parent? v with
      | none =>
          rw [hp] at h
          cases k <;> (unfold climb; rw [hp]; exact h)
      | some _ =>
          rw [hp] at h
          cases h
  | fuel + 1, k, v, path, r, h => by
      unfold climb at h
      rw [show fuel + 1 + k = (fuel + k) + 1 by omega]
      unfold climb
      cases hp : p.parent? v with
      | none =>
          rw [hp] at h
          exact h
      | some wb =>
          obtain ⟨w, b⟩ := wb
          rw [hp] at h
          exact climb_add p fuel k w _ h

theorem mem_conclusions_of_climb (hwf : p.WellFormed = true) (hcut : p.cuts = []) {fuel : Nat}
    {v c : Fin n} {path ρ : List Branch} (hv : v ∈ p.live) (h : p.climb fuel v path = some (c, ρ)) :
    c ∈ p.conclusions := by
  obtain ⟨-, -, hroot, -⟩ := climb_descend hwf fuel v path h
  exact mem_conclusions_of_root hcut (climb_live hwf fuel v path hv h) hroot

theorem idxOf_conclusions_juxtapose_left {c : Fin n} (hc : c ∈ p.conclusions) :
    (p.juxtapose q).conclusions.idxOf (Fin.castAdd m c) = p.conclusions.idxOf c := by
  rw [conclusions_juxtapose, List.idxOf_append, ite_eq_left (List.mem_map_of_mem hc),
    idxOf_map_of_injective (fun a b h => castAdd_inj.mp h)]

theorem idxOf_conclusions_juxtapose_right (c : Fin m) :
    (p.juxtapose q).conclusions.idxOf (Fin.natAdd n c) =
      q.conclusions.idxOf c + p.conclusions.length := by
  rw [conclusions_juxtapose, List.idxOf_append, ite_eq_right,
    idxOf_map_of_injective (fun a b h => natAdd_inj.mp h), List.length_map]
  intro h
  obtain ⟨x, -, hx⟩ := List.mem_map.mp h
  exact castAdd_ne_natAdd x c hx

/-- **`p`'s names are kept**, for its live positions with a name. -/
theorem name?_juxtapose_left (hwf : p.WellFormed = true) (hcut : p.cuts = []) {v : Fin n}
    (hv : v ∈ p.live) {w : SequentVertex} (h : p.name? v = some w) :
    (p.juxtapose q).name? (Fin.castAdd m v) = some w := by
  unfold name? at h ⊢
  cases hc : p.climb n v [] with
  | none =>
      rw [hc] at h
      cases h
  | some cρ =>
      obtain ⟨c, ρ⟩ := cρ
      rw [hc] at h
      rw [climb_juxtapose_left, climb_add p n m v [] hc]
      simp only [Option.map_some, Option.some.injEq] at h ⊢
      rw [idxOf_conclusions_juxtapose_left (mem_conclusions_of_climb hwf hcut hv hc)]
      exact h

/-- **`q`'s names are shifted past `p`'s conclusions**: `(i, π)` becomes `(i + k, π)`. -/
theorem name?_juxtapose_right {v : Fin m} {w : SequentVertex} (h : q.name? v = some w) :
    (p.juxtapose q).name? (Fin.natAdd n v) = some (w.shiftIndex p.conclusions.length) := by
  unfold name? at h ⊢
  cases hc : q.climb m v [] with
  | none =>
      rw [hc] at h
      cases h
  | some cρ =>
      obtain ⟨c, ρ⟩ := cρ
      rw [hc] at h
      have hc' := climb_add q m n v [] hc
      rw [Nat.add_comm m n] at hc'
      rw [climb_juxtapose_right, hc']
      simp only [Option.map_some, Option.some.injEq] at h ⊢
      rw [idxOf_conclusions_juxtapose_right, ← h]
      rfl

theorem isAtom_juxtapose_left (v : Fin n) :
    (p.juxtapose q).IsAtom (Fin.castAdd m v) = p.IsAtom v := by
  unfold IsAtom
  simp [juxtapose, List.any_append, List.any_map, Function.comp_def, edgeEmbed, beq_castAdd,
    beq_natAdd_castAdd]

theorem isAtom_juxtapose_right (v : Fin m) :
    (p.juxtapose q).IsAtom (Fin.natAdd n v) = q.IsAtom v := by
  unfold IsAtom
  simp [juxtapose, List.any_append, List.any_map, Function.comp_def, edgeEmbed, beq_natAdd,
    beq_castAdd_natAdd]

theorem address?_juxtapose_left {v c : Fin n} {ρ : List Branch} (h : p.address? v = some (c, ρ)) :
    (p.juxtapose q).address? (Fin.castAdd m v) = some (Fin.castAdd m c, ρ) := by
  unfold address? at h ⊢
  rw [isAtom_juxtapose_left]
  split at h
  · next hat =>
      rw [ite_eq_left hat, climb_juxtapose_left, climb_add p n m v [] h]
      rfl
  · cases h

theorem address?_juxtapose_right {v c : Fin m} {ρ : List Branch} (h : q.address? v = some (c, ρ)) :
    (p.juxtapose q).address? (Fin.natAdd n v) = some (Fin.natAdd n c, ρ) := by
  unfold address? at h ⊢
  rw [isAtom_juxtapose_right]
  split at h
  · next hat =>
      have hc' := climb_add q m n v [] h
      rw [Nat.add_comm m n] at hc'
      rw [ite_eq_left hat, climb_juxtapose_right, hc']
      rfl
  · cases h

theorem mem_conclusions_of_address (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {v c : Fin n} {ρ : List Branch} (h : p.address? v = some (c, ρ)) : c ∈ p.conclusions := by
  have hv := live_of_address hwf h
  unfold address? at h
  split at h
  · exact mem_conclusions_of_climb hwf hcut hv h
  · cases h

/-- **An axiom's end has an address**, when every live position has a name. -/
theorem address?_of_mem_axiomEnds (hwf : p.WellFormed = true) (hnamed : p.Named) {v : Fin n}
    (hv : v ∈ p.axiomEnds) : ∃ c ρ, p.address? v = some (c, ρ) := by
  obtain ⟨e, he, hve⟩ := List.mem_flatMap.mp hv
  have hends := ((wellFormed_iff p).mp hwf).2.1 e he
  have hatom : p.IsAtom v = true := List.any_eq_true.mpr ⟨e, he, by
    rcases List.mem_cons.mp hve with rfl | hve
    · simp
    · obtain rfl := List.mem_singleton.mp hve
      simp⟩
  have hlive : v ∈ p.live := by
    rcases List.mem_cons.mp hve with rfl | hve
    · exact hends.1
    · obtain rfl := List.mem_singleton.mp hve
      exact hends.2
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hnamed v hlive)
  unfold name? at hw
  unfold address?
  rw [ite_eq_left hatom]
  cases hc : p.climb n v [] with
  | none =>
      rw [hc] at hw
      cases hw
  | some cρ => exact ⟨cρ.1, cρ.2, rfl⟩

/-! ### Sites and stars -/

section Left

variable (hwf : p.WellFormed = true) (hcut : p.cuts = []) (hnamed : p.Named)
include hwf hcut

theorem nameOf_juxtapose_left (hnamed : p.Named) {v : Fin n} (hv : v ∈ p.live) :
    (p.juxtapose q).nameOf (Fin.castAdd m v) = p.nameOf v := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hnamed v hv)
  rw [nameOf_eq (name?_juxtapose_left hwf hcut hv hw), nameOf_eq hw]

theorem positionSite_juxtapose_left (hnamed : p.Named) {v : Fin n} (hv : v ∈ p.live) :
    (p.juxtapose q).positionSite (Fin.castAdd m v) = p.positionSite v := by
  unfold positionSite
  rw [nameOf_juxtapose_left hwf hcut hnamed hv]

omit hwf hcut in
theorem addressSiteOf_juxtapose_left {c : Fin n} (hc : c ∈ p.conclusions) (π : List Branch) :
    (p.juxtapose q).addressSiteOf (Fin.castAdd m c) π = p.addressSiteOf c π := by
  unfold addressSiteOf
  rw [idxOf_conclusions_juxtapose_left hc]

include hnamed

theorem stableAtomStar?_juxtapose_left {v : Fin n} (hv : v ∈ p.axiomEnds) :
    (p.juxtapose q).stableAtomStar? (Fin.castAdd m v) = p.stableAtomStar? v := by
  obtain ⟨c, ρ, ha⟩ := address?_of_mem_axiomEnds hwf hnamed hv
  unfold stableAtomStar?
  rw [address?_juxtapose_left ha, ha]
  show some (binaryStar (stableRay false ((p.juxtapose q).addressSiteOf (Fin.castAdd m c) ρ))
      (stableRay true ((p.juxtapose q).positionSite (Fin.castAdd m v)))) =
    some (binaryStar (stableRay false (p.addressSiteOf c ρ)) (stableRay true (p.positionSite v)))
  rw [addressSiteOf_juxtapose_left (mem_conclusions_of_address hwf hcut ha),
    positionSite_juxtapose_left hwf hcut hnamed (live_of_address hwf ha)]

theorem stableTensorStar_juxtapose_left {l : BinaryLink n} (hl : l ∈ p.tensors ++ p.pars) :
    (p.juxtapose q).stableTensorStar (l.embed (Fin.castAdd m)) = p.stableTensorStar l := by
  obtain ⟨h₁, h₂, h₃⟩ := ((wellFormed_iff p).mp hwf).2.2.1 l hl
  unfold stableTensorStar
  simp only [BinaryLink.embed]
  rw [positionSite_juxtapose_left hwf hcut hnamed h₁, positionSite_juxtapose_left hwf hcut hnamed h₂,
    positionSite_juxtapose_left hwf hcut hnamed h₃]

theorem stableParStars_juxtapose_left {l : BinaryLink n} (hl : l ∈ p.tensors ++ p.pars)
    (b : Bool) :
    (p.juxtapose q).stableParStars (l.embed (Fin.castAdd m)) b = p.stableParStars l b := by
  obtain ⟨h₁, h₂, h₃⟩ := ((wellFormed_iff p).mp hwf).2.2.1 l hl
  unfold stableParStars
  simp only [BinaryLink.embed]
  rw [positionSite_juxtapose_left hwf hcut hnamed h₁, positionSite_juxtapose_left hwf hcut hnamed h₂,
    positionSite_juxtapose_left hwf hcut hnamed h₃]

theorem stableConclusionStar_juxtapose_left {v : Fin n} (hv : v ∈ p.live) :
    (p.juxtapose q).stableConclusionStar (Fin.castAdd m v) = p.stableConclusionStar v := by
  unfold stableConclusionStar
  rw [positionSite_juxtapose_left hwf hcut hnamed hv, nameOf_juxtapose_left hwf hcut hnamed hv]

theorem stableAxiomStar?_juxtapose_left {e : Edge n} (he : e ∈ p.axioms) :
    (p.juxtapose q).stableAxiomStar? (edgeEmbed (Fin.castAdd m) e) = p.stableAxiomStar? e := by
  obtain ⟨c₁, ρ₁, ha₁⟩ := address?_of_mem_axiomEnds hwf hnamed
    (List.mem_flatMap.mpr ⟨e, he, List.mem_cons_self⟩)
  obtain ⟨c₂, ρ₂, ha₂⟩ := address?_of_mem_axiomEnds hwf hnamed
    (List.mem_flatMap.mpr ⟨e, he, List.mem_cons_of_mem _ List.mem_cons_self⟩)
  unfold stableAxiomStar?
  simp only [edgeEmbed]
  rw [address?_juxtapose_left ha₁, address?_juxtapose_left ha₂, ha₁, ha₂]
  show some (binaryStar (stableRay true ((p.juxtapose q).addressSiteOf (Fin.castAdd m c₁) ρ₁))
      (stableRay true ((p.juxtapose q).addressSiteOf (Fin.castAdd m c₂) ρ₂))) =
    some (binaryStar (stableRay true (p.addressSiteOf c₁ ρ₁)) (stableRay true (p.addressSiteOf c₂ ρ₂)))
  rw [addressSiteOf_juxtapose_left (mem_conclusions_of_address hwf hcut ha₁),
    addressSiteOf_juxtapose_left (mem_conclusions_of_address hwf hcut ha₂)]

end Left

section Right

variable (hwf' : q.WellFormed = true) (hnamed' : q.Named)

theorem nameOf_juxtapose_right (hnamed' : q.Named) {v : Fin m} (hv : v ∈ q.live) :
    (p.juxtapose q).nameOf (Fin.natAdd n v) = (q.nameOf v).shiftIndex p.conclusions.length := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hnamed' v hv)
  rw [nameOf_eq (name?_juxtapose_right hw), nameOf_eq hw]

theorem positionSite_juxtapose_right (hnamed' : q.Named) {v : Fin m} (hv : v ∈ q.live) :
    (p.juxtapose q).positionSite (Fin.natAdd n v) =
      (shift p.conclusions.length).map (q.positionSite v) := by
  unfold positionSite
  rw [nameOf_juxtapose_right hnamed' hv]
  rfl

theorem addressSiteOf_juxtapose_right (c : Fin m) (π : List Branch) :
    (p.juxtapose q).addressSiteOf (Fin.natAdd n c) π =
      (shift p.conclusions.length).map (q.addressSiteOf c π) := by
  unfold addressSiteOf
  rw [idxOf_conclusions_juxtapose_right]
  rfl

include hwf' hnamed'

theorem stableAtomStar?_juxtapose_right {v : Fin m} (hv : v ∈ q.axiomEnds) :
    (p.juxtapose q).stableAtomStar? (Fin.natAdd n v) =
      (q.stableAtomStar? v).map (RawStar.mapRays (fullRay p.conclusions.length)) := by
  obtain ⟨c, ρ, ha⟩ := address?_of_mem_axiomEnds hwf' hnamed' hv
  unfold stableAtomStar?
  rw [address?_juxtapose_right ha, ha]
  show some (binaryStar (stableRay false ((p.juxtapose q).addressSiteOf (Fin.natAdd n c) ρ))
      (stableRay true ((p.juxtapose q).positionSite (Fin.natAdd n v)))) =
    (some (binaryStar (stableRay false (q.addressSiteOf c ρ))
      (stableRay true (q.positionSite v)))).map _
  rw [Option.map_some, RawStar.mapRays_binaryStar, fullRay_stableRay, fullRay_stableRay,
    addressSiteOf_juxtapose_right, positionSite_juxtapose_right hnamed' (live_of_address hwf' ha)]

theorem stableTensorStar_juxtapose_right {l : BinaryLink m} (hl : l ∈ q.tensors ++ q.pars) :
    (p.juxtapose q).stableTensorStar (l.embed (Fin.natAdd n)) =
      RawStar.mapRays (fullRay p.conclusions.length) (q.stableTensorStar l) := by
  obtain ⟨h₁, h₂, h₃⟩ := ((wellFormed_iff q).mp hwf').2.2.1 l hl
  unfold stableTensorStar
  simp only [BinaryLink.embed]
  rw [RawStar.mapRays_ternaryStar, fullRay_stableRay, fullRay_stableRay, fullRay_stableRay,
    positionSite_juxtapose_right hnamed' h₁, positionSite_juxtapose_right hnamed' h₂,
    positionSite_juxtapose_right hnamed' h₃]

theorem stableParStars_juxtapose_right {l : BinaryLink m} (hl : l ∈ q.tensors ++ q.pars)
    (b : Bool) :
    (p.juxtapose q).stableParStars (l.embed (Fin.natAdd n)) b =
      (q.stableParStars l b).map (RawStar.mapRays (fullRay p.conclusions.length)) := by
  obtain ⟨h₁, h₂, h₃⟩ := ((wellFormed_iff q).mp hwf').2.2.1 l hl
  unfold stableParStars
  cases b <;>
    simp only [BinaryLink.embed, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      RawStar.mapRays_unaryStar, RawStar.mapRays_binaryStar, fullRay_stableRay,
      positionSite_juxtapose_right hnamed' h₁, positionSite_juxtapose_right hnamed' h₂,
      positionSite_juxtapose_right hnamed' h₃]

omit hwf' in
theorem stableConclusionStar_juxtapose_right {v : Fin m} (hv : v ∈ q.live) :
    (p.juxtapose q).stableConclusionStar (Fin.natAdd n v) =
      RawStar.mapRays (fullRay p.conclusions.length) (q.stableConclusionStar v) := by
  unfold stableConclusionStar
  rw [RawStar.mapRays_binaryStar, fullRay_stableRay, fullRay_vertexTerm,
    positionSite_juxtapose_right hnamed' hv, nameOf_juxtapose_right hnamed' hv]

theorem stableAxiomStar?_juxtapose_right {e : Edge m} (he : e ∈ q.axioms) :
    (p.juxtapose q).stableAxiomStar? (edgeEmbed (Fin.natAdd n) e) =
      (q.stableAxiomStar? e).map (RawStar.mapRays (fullRay p.conclusions.length)) := by
  obtain ⟨c₁, ρ₁, ha₁⟩ := address?_of_mem_axiomEnds hwf' hnamed'
    (List.mem_flatMap.mpr ⟨e, he, List.mem_cons_self⟩)
  obtain ⟨c₂, ρ₂, ha₂⟩ := address?_of_mem_axiomEnds hwf' hnamed'
    (List.mem_flatMap.mpr ⟨e, he, List.mem_cons_of_mem _ List.mem_cons_self⟩)
  unfold stableAxiomStar?
  simp only [edgeEmbed]
  rw [address?_juxtapose_right ha₁, address?_juxtapose_right ha₂, ha₁, ha₂]
  show some (binaryStar (stableRay true ((p.juxtapose q).addressSiteOf (Fin.natAdd n c₁) ρ₁))
      (stableRay true ((p.juxtapose q).addressSiteOf (Fin.natAdd n c₂) ρ₂))) =
    (some (binaryStar (stableRay true (q.addressSiteOf c₁ ρ₁))
      (stableRay true (q.addressSiteOf c₂ ρ₂)))).map _
  rw [Option.map_some, RawStar.mapRays_binaryStar, fullRay_stableRay, fullRay_stableRay,
    addressSiteOf_juxtapose_right, addressSiteOf_juxtapose_right]

end Right

/-! ### The assembled test and vehicle -/

theorem axiomEnds_juxtapose :
    (p.juxtapose q).axiomEnds = p.axiomEnds.map (Fin.castAdd m) ++ q.axiomEnds.map (Fin.natAdd n) := by
  simp [axiomEnds, juxtapose, List.flatMap_append, List.flatMap_map, List.map_flatMap, edgeEmbed]

private theorem mapM_map_option {α β γ : Type} (f : α → Option β) (g : β → γ) :
    ∀ l : List α, l.mapM (fun a => (f a).map g) = (l.mapM f).map (List.map g)
  | [] => rfl
  | a :: l => by
      rw [List.mapM_cons, List.mapM_cons, mapM_map_option f g l]
      cases f a <;> cases l.mapM f <;> rfl

private theorem flatMap_congr_mem {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
      rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
        flatMap_congr_mem fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The stars of the assembled test, by kinds, against the stars of each side, side by side. -/
theorem perm_sides {α : Type} (a a' b b' c c' d d' : List α) :
    (a ++ a' ++ (b ++ b') ++ (c ++ c') ++ (d ++ d')).Perm
      ((a ++ b ++ c ++ d) ++ (a' ++ b' ++ c' ++ d')) := by
  classical
  exact List.perm_iff_count.mpr fun x => by
    simp only [List.count_append]
    omega

/-- **Every live position of the assembled structure has a name.** -/
theorem named_juxtapose (hwf : p.WellFormed = true) (hcut : p.cuts = []) (hnamed : p.Named)
    (hnamed' : q.Named) : (p.juxtapose q).Named := by
  intro x hx
  rcases mem_live_juxtapose hx with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hnamed v hv)
    rw [name?_juxtapose_left hwf hcut hv hw]
    rfl
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hnamed' v hv)
    rw [name?_juxtapose_right hw]
    rfl

section Assembled

variable (hwf : p.WellFormed = true) (hcut : p.cuts = []) (hnamed : p.Named)
  (hwf' : q.WellFormed = true) (hnamed' : q.Named)
include hwf hcut hnamed hwf' hnamed'

/-- **The stable test of the assembled structure is `p`'s beside `q`'s fully shifted**, up to
presentation: for the combined switching `cp ++ cq`, its stars are those of `p`'s stable test and
those of `q`'s with sites and roots shifted past `p`'s conclusions, kind by kind (`perm_sides`). -/
theorem stableTest?_juxtapose {cp cq : List Bool} {Φ' Χ' : RawConstellation signature}
    (hΦ' : p.stableTest? cp = some Φ') (hΧ' : q.stableTest? cq = some Χ') :
    ∃ Θ, (p.juxtapose q).stableTest? (cp ++ cq) = some Θ ∧
      Θ.PresentationEquivalent (Φ'.disjointUnion (fullShift p.conclusions.length Χ')) := by
  unfold stableTest? at hΦ' hΧ'
  split at hΦ'
  case isFalse => cases hΦ'
  case isTrue hlen =>
  split at hΧ'
  case isFalse => cases hΧ'
  case isTrue hlen' =>
  obtain ⟨Ap, hAp, rfl⟩ := Option.map_eq_some_iff.mp hΦ'
  obtain ⟨Aq, hAq, rfl⟩ := Option.map_eq_some_iff.mp hΧ'
  have hJlen : (cp ++ cq).length = (p.juxtapose q).pars.length := by
    simp [juxtapose, hlen, hlen']
  have hA : (p.juxtapose q).axiomEnds.mapM (p.juxtapose q).stableAtomStar? =
      some (Ap ++ Aq.map (RawStar.mapRays (fullRay p.conclusions.length))) := by
    rw [axiomEnds_juxtapose, List.mapM_append, List.mapM_map, List.mapM_map,
      List.mapM_congr_mem (g := (p.juxtapose q).stableAtomStar? ∘ Fin.castAdd m)
        (f := p.stableAtomStar?)
        (fun v hv => stableAtomStar?_juxtapose_left hwf hcut hnamed hv), hAp,
      List.mapM_congr_mem (g := (p.juxtapose q).stableAtomStar? ∘ Fin.natAdd n)
        (f := fun v => (q.stableAtomStar? v).map (RawStar.mapRays (fullRay p.conclusions.length)))
        (fun v hv => stableAtomStar?_juxtapose_right hwf' hnamed' hv),
      mapM_map_option, hAq]
    rfl
  have hT : (p.juxtapose q).tensors.map (p.juxtapose q).stableTensorStar =
      p.tensors.map p.stableTensorStar ++
        (q.tensors.map q.stableTensorStar).map (RawStar.mapRays (fullRay p.conclusions.length)) := by
    rw [show (p.juxtapose q).tensors = p.tensors.map (BinaryLink.embed (Fin.castAdd m)) ++
        q.tensors.map (BinaryLink.embed (Fin.natAdd n)) from rfl,
      List.map_append, List.map_map, List.map_map, List.map_map]
    congr 1
    · exact List.map_congr_left fun l hl =>
        stableTensorStar_juxtapose_left hwf hcut hnamed (List.mem_append_left _ hl)
    · exact List.map_congr_left fun l hl =>
        stableTensorStar_juxtapose_right hwf' hnamed' (List.mem_append_left _ hl)
  have hP : ((p.juxtapose q).pars.zip (cp ++ cq)).flatMap
        (fun lc => (p.juxtapose q).stableParStars lc.1 lc.2) =
      (p.pars.zip cp).flatMap (fun lc => p.stableParStars lc.1 lc.2) ++
        ((q.pars.zip cq).flatMap (fun lc => q.stableParStars lc.1 lc.2)).map
          (RawStar.mapRays (fullRay p.conclusions.length)) := by
    rw [show (p.juxtapose q).pars = p.pars.map (BinaryLink.embed (Fin.castAdd m)) ++
        q.pars.map (BinaryLink.embed (Fin.natAdd n)) from rfl,
      List.zip_append (by simp [hlen]), List.flatMap_append, List.zip_map_left, List.zip_map_left,
      List.flatMap_map, List.flatMap_map, List.map_flatMap]
    congr 1
    · exact flatMap_congr_mem fun lc hlc =>
        stableParStars_juxtapose_left hwf hcut hnamed
          (List.mem_append_right _ (List.of_mem_zip hlc).1) lc.2
    · exact flatMap_congr_mem fun lc hlc =>
        stableParStars_juxtapose_right hwf' hnamed'
          (List.mem_append_right _ (List.of_mem_zip hlc).1) lc.2
  have hC : (p.juxtapose q).conclusions.map (p.juxtapose q).stableConclusionStar =
      p.conclusions.map p.stableConclusionStar ++
        (q.conclusions.map q.stableConclusionStar).map
          (RawStar.mapRays (fullRay p.conclusions.length)) := by
    rw [conclusions_juxtapose, List.map_append, List.map_map, List.map_map, List.map_map]
    congr 1
    · exact List.map_congr_left fun v hv =>
        stableConclusionStar_juxtapose_left hwf hcut hnamed (List.mem_filter.mp hv).1
    · exact List.map_congr_left fun v hv =>
        stableConclusionStar_juxtapose_right hnamed' (List.mem_filter.mp hv).1
  refine ⟨RawConstellation.ofList
    (Ap ++ Aq.map (RawStar.mapRays (fullRay p.conclusions.length)) ++
      (p.juxtapose q).tensors.map (p.juxtapose q).stableTensorStar ++
      ((p.juxtapose q).pars.zip (cp ++ cq)).flatMap
        (fun lc => (p.juxtapose q).stableParStars lc.1 lc.2) ++
      (p.juxtapose q).conclusions.map (p.juxtapose q).stableConclusionStar), ?_, ?_⟩
  · unfold stableTest?
    rw [ite_eq_left hJlen, hA]
    rfl
  · unfold fullShift
    rw [hT, hP, hC, RawConstellation.mapRays_ofList]
    simp only [List.map_append]
    obtain ⟨e⟩ := RawConstellation.ofList_perm (perm_sides _ _ _ _ _ _ _ _)
    exact ⟨e.trans (RawConstellation.ofListAppend _ _)⟩

/-- **The stable vehicle of the assembled structure is `p`'s beside `q`'s fully shifted**, up to
presentation: its axioms are `p`'s, then `q`'s shifted. -/
theorem stableVehicle?_juxtapose {Ψ' Ω' : RawConstellation signature}
    (hΨ' : p.stableVehicle? = some Ψ') (hΩ' : q.stableVehicle? = some Ω') :
    ∃ Θ, (p.juxtapose q).stableVehicle? = some Θ ∧
      Θ.PresentationEquivalent (Ψ'.disjointUnion (fullShift p.conclusions.length Ω')) := by
  unfold stableVehicle? at hΨ' hΩ'
  obtain ⟨Vp, hVp, rfl⟩ := Option.map_eq_some_iff.mp hΨ'
  obtain ⟨Vq, hVq, rfl⟩ := Option.map_eq_some_iff.mp hΩ'
  refine ⟨RawConstellation.ofList (Vp ++ Vq.map (RawStar.mapRays (fullRay p.conclusions.length))),
    ?_, ?_⟩
  · unfold stableVehicle?
    rw [show (p.juxtapose q).axioms = p.axioms.map (edgeEmbed (Fin.castAdd m)) ++
        q.axioms.map (edgeEmbed (Fin.natAdd n)) from rfl,
      List.mapM_append, List.mapM_map, List.mapM_map,
      List.mapM_congr_mem (g := (p.juxtapose q).stableAxiomStar? ∘ edgeEmbed (Fin.castAdd m))
        (f := p.stableAxiomStar?)
        (fun e he => stableAxiomStar?_juxtapose_left hwf hcut hnamed he), hVp,
      List.mapM_congr_mem (g := (p.juxtapose q).stableAxiomStar? ∘ edgeEmbed (Fin.natAdd n))
        (f := fun e => (q.stableAxiomStar? e).map (RawStar.mapRays (fullRay p.conclusions.length)))
        (fun e he => stableAxiomStar?_juxtapose_right hwf' hnamed' he),
      mapM_map_option, hVq]
    rfl
  · unfold fullShift
    rw [RawConstellation.mapRays_ofList]
    exact ⟨RawConstellation.ofListAppend _ _⟩

end Assembled

/-! ### What follows: one linear pair, and the execution split -/

/-- Four constellations, the middle two exchanged. -/
noncomputable def medial (a b c d : RawConstellation signature) :
    ((a.disjointUnion b).disjointUnion (c.disjointUnion d)).PresentationEquiv
      ((a.disjointUnion c).disjointUnion (b.disjointUnion d)) :=
  (RawConstellation.disjointUnion_assoc a b (c.disjointUnion d)).trans
    (((RawConstellation.PresentationEquiv.refl a).disjointUnion
      ((RawConstellation.disjointUnion_assoc b c d).symm.trans
        (((RawConstellation.disjointUnion_comm b c).disjointUnion
          (RawConstellation.PresentationEquiv.refl d)).trans
          (RawConstellation.disjointUnion_assoc c b d)))).trans
      (RawConstellation.disjointUnion_assoc a c (b.disjointUnion d)).symm)

theorem supportBelow_disjointUnion {X Y : RawConstellation signature} {N M : Nat}
    (hX : X.SupportBelow N) (hY : Y.SupportBelow M) :
    (X.disjointUnion Y).SupportBelow (2 * (N + M)) := by
  intro k hk
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [RawConstellation.disjointUnion_of_even X Y h] at hk
    have := hX _ hk
    omega
  · rw [RawConstellation.disjointUnion_of_odd X Y h] at hk
    have := hY _ hk
    omega

/-- **The sites of the assembled pair**: those `p` uses, and those `q` uses shifted past `p`'s
conclusions. -/
def AssembledSite (p : ProofStructure n) (q : ProofStructure m) (ℓ : StableSite) : Prop :=
  p.UsesSite ℓ ∨ ∃ ℓ', q.UsesSite ℓ' ∧ (shift p.conclusions.length).map ℓ' = ℓ

theorem fin_add_cases (x : Fin (n + m)) : (∃ a, x = Fin.castAdd m a) ∨ ∃ b, x = Fin.natAdd n b :=
  Fin.addCases (motive := fun x => (∃ a, x = Fin.castAdd m a) ∨ ∃ b, x = Fin.natAdd n b)
    (fun a => .inl ⟨a, rfl⟩) (fun b => .inr ⟨b, rfl⟩) x

theorem address?_of_isAtom (hwf : p.WellFormed = true) (hnamed : p.Named) {v : Fin n}
    (h : p.IsAtom v = true) : ∃ c ρ, p.address? v = some (c, ρ) := by
  obtain ⟨e, he, hv⟩ := List.any_eq_true.mp h
  refine address?_of_mem_axiomEnds hwf hnamed (List.mem_flatMap.mpr ⟨e, he, ?_⟩)
  simp only [Bool.or_eq_true, beq_iff_eq] at hv
  rcases hv with rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

theorem isAtom_of_address? {v c : Fin n} {ρ : List Branch} (h : p.address? v = some (c, ρ)) :
    p.IsAtom v = true := by
  unfold address? at h
  split at h
  · assumption
  · cases h

/-- **The sites the assembled structure uses are those of both sides**: `p`'s, and `q`'s shifted
past `p`'s conclusions. -/
theorem usesSite_juxtapose_iff (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hnamed : p.Named) (hwf' : q.WellFormed = true) (hnamed' : q.Named) (ℓ : StableSite) :
    (p.juxtapose q).UsesSite ℓ ↔ AssembledSite p q ℓ := by
  constructor
  · rintro (⟨x, c, π, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · rcases fin_add_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · have hat := isAtom_of_address? hx
        rw [isAtom_juxtapose_left] at hat
        obtain ⟨c₀, ρ₀, ha⟩ := address?_of_isAtom hwf hnamed hat
        rw [address?_juxtapose_left ha] at hx
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
        exact .inl (.inl ⟨a, c₀, ρ₀, ha,
          addressSiteOf_juxtapose_left (mem_conclusions_of_address hwf hcut ha) ρ₀⟩)
      · have hat := isAtom_of_address? hx
        rw [isAtom_juxtapose_right] at hat
        obtain ⟨c₀, ρ₀, ha⟩ := address?_of_isAtom hwf' hnamed' hat
        rw [address?_juxtapose_right ha] at hx
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
        exact .inr ⟨_, .inl ⟨b, c₀, ρ₀, ha, rfl⟩, (addressSiteOf_juxtapose_right c₀ ρ₀).symm⟩
    · rcases mem_live_juxtapose hx with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact .inl (.inr ⟨v, hv, positionSite_juxtapose_left hwf hcut hnamed hv⟩)
      · exact .inr ⟨_, .inr ⟨v, hv, rfl⟩, (positionSite_juxtapose_right hnamed' hv).symm⟩
  · rintro ((⟨v, c, π, hv, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨ℓ', (⟨v, c, π, hv, rfl⟩ | ⟨w, hw, rfl⟩), rfl⟩)
    · exact .inl ⟨_, _, π, address?_juxtapose_left hv,
        (addressSiteOf_juxtapose_left (mem_conclusions_of_address hwf hcut hv) π).symm⟩
    · exact .inr ⟨_, castAdd_mem_live hw, (positionSite_juxtapose_left hwf hcut hnamed hw).symm⟩
    · exact .inl ⟨_, _, π, address?_juxtapose_right hv, (addressSiteOf_juxtapose_right c π).symm⟩
    · exact .inr ⟨_, natAdd_mem_live hw, (positionSite_juxtapose_right hnamed' hw).symm⟩

section Consequences

variable (hwf : p.WellFormed = true) (hcut : p.cuts = []) (hnamed : p.Named)
  (hwf' : q.WellFormed = true) (hcut' : q.cuts = []) (hnamed' : q.Named)
  {cp cq : List Bool} {Φ Ψ Φ' Ψ' Χ Ω Χ' Ω' : RawConstellation signature}
  (hΦ : p.test? cp = some Φ) (hΨ : p.testVehicle? = some Ψ)
  (hΦ' : p.stableTest? cp = some Φ') (hΨ' : p.stableVehicle? = some Ψ')
  (hΧ : q.test? cq = some Χ) (hΩ : q.testVehicle? = some Ω)
  (hΧ' : q.stableTest? cq = some Χ') (hΩ' : q.stableVehicle? = some Ω')
include hwf hcut hnamed hwf' hcut' hnamed' hΦ hΨ hΦ' hΨ' hΧ hΩ hΧ' hΩ'

/-- **No link across the two sides**: `p`'s stable union and `q`'s fully shifted one are located
at disjoint sets of sites (`usesSite_disjoint_shift`). -/
theorem sides_noLinkAcross :
    (Φ'.disjointUnion Ψ').NoLinkAcross
      ((fullShift p.conclusions.length Χ').disjointUnion (fullShift p.conclusions.length Ω'))
      selectStable :=
  Locations.LocatedAt.noLinkAcross (fun _ h₁ h₂ => usesSite_disjoint_shift hwf hcut hnamed h₁ h₂)
    (stable_linearPair hwf hcut hnamed hΦ hΨ hΦ' hΨ').located
    (fullShift_linearPair (stable_linearPair hwf' hcut' hnamed' hΧ hΩ hΧ' hΩ')).located

omit hcut' hΦ hΨ hΧ hΩ in
/-- **The assembled pair is the two sides, up to presentation**: the union of the assembled
structure's stable test and vehicle is `p`'s stable union beside `q`'s fully shifted one. -/
theorem assembled_presentationEquivalent {Θ Θ' : RawConstellation signature}
    (hΘ : (p.juxtapose q).stableTest? (cp ++ cq) = some Θ)
    (hΘ' : (p.juxtapose q).stableVehicle? = some Θ') :
    (Θ.PresentationEquivalent (Φ'.disjointUnion (fullShift p.conclusions.length Χ'))) ∧
      (Θ'.PresentationEquivalent (Ψ'.disjointUnion (fullShift p.conclusions.length Ω'))) ∧
      (Θ.disjointUnion Θ').PresentationEquivalent
        ((Φ'.disjointUnion Ψ').disjointUnion
          ((fullShift p.conclusions.length Χ').disjointUnion
            (fullShift p.conclusions.length Ω'))) := by
  obtain ⟨Θ₀, h₀, ⟨e₁⟩⟩ := stableTest?_juxtapose hwf hcut hnamed hwf' hnamed' hΦ' hΧ'
  obtain ⟨Θ₀', h₀', ⟨e₂⟩⟩ := stableVehicle?_juxtapose hwf hcut hnamed hwf' hnamed' hΨ' hΩ'
  rw [hΘ] at h₀
  rw [hΘ'] at h₀'
  cases h₀
  cases h₀'
  exact ⟨⟨e₁⟩, ⟨e₂⟩, ⟨(e₁.disjointUnion e₂).trans (medial _ _ _ _)⟩⟩

/-- **The assembled pair is a colour-separated linear pair** (#292's `Locations.LinearPair`) at
the sites of both sides, in the one system `stableLocations`. -/
theorem assembled_linearPair {Θ Θ' : RawConstellation signature}
    (hΘ : (p.juxtapose q).stableTest? (cp ++ cq) = some Θ)
    (hΘ' : (p.juxtapose q).stableVehicle? = some Θ') :
    stableLocations.LinearPair selectStable (AssembledSite p q) Θ Θ' := by
  obtain ⟨⟨e₁⟩, ⟨e₂⟩, ⟨E⟩⟩ := assembled_presentationEquivalent hwf hcut hnamed hwf' hnamed'
    hΦ' hΨ' hΧ' hΩ' hΘ hΘ'
  have hp := stable_linearPair hwf hcut hnamed hΦ hΨ hΦ' hΨ'
  have hq := fullShift_linearPair (k := p.conclusions.length)
    (stable_linearPair hwf' hcut' hnamed' hΧ hΩ hΧ' hΩ')
  have hno : (Φ'.disjointUnion Ψ').NoLinkAcross
      ((fullShift p.conclusions.length Χ').disjointUnion (fullShift p.conclusions.length Ω'))
      selectStable :=
    sides_noLinkAcross hwf hcut hnamed hwf' hcut' hnamed' hΦ hΨ hΦ' hΨ' hΧ hΩ hΧ' hΩ'
  exact
    { opClosed := hp.opClosed
      separated := hp.separated
      objective_left := RawConstellation.Objective.of_presentationEquiv e₁.symm
        (RawConstellation.Objective.disjointUnion hp.objective_left hq.objective_left)
      objective_right := RawConstellation.Objective.of_presentationEquiv e₂.symm
        (RawConstellation.Objective.disjointUnion hp.objective_right hq.objective_right)
      support :=
        let ⟨_, hN⟩ := hp.support
        let ⟨_, hM⟩ := hq.support
        RawConstellation.SupportBelow.exists_of_presentationEquiv E.symm
          (supportBelow_disjointUnion hN hM)
      linear := RawConstellation.AtMostOnePartner.of_presentationEquiv E.symm
        (RawConstellation.AtMostOnePartner.disjointUnion hno hp.linear hq.linear)
      located := Locations.LocatedAt.of_presentationEquiv E.symm
        (Locations.LocatedAt.disjointUnion
          (Locations.LocatedAt.mono (fun _ h => .inl h) hp.located)
          (Locations.LocatedAt.mono (fun _ h => .inr h) hq.located)) }

/-- **With forests, the assembled union lies in #292's `𝒰_L`**, at the sites of both sides: each
side's union does (`stable_linearAt`, `fullShift_linearAt`), with no link across. -/
theorem assembled_linearAt {Θ Θ' : RawConstellation signature}
    (hΘ : (p.juxtapose q).stableTest? (cp ++ cq) = some Θ)
    (hΘ' : (p.juxtapose q).stableVehicle? = some Θ')
    (hforest : (p.switching cp).forest = true) (hforest' : (q.switching cq).forest = true) :
    stableLocations.LinearAt selectStable (AssembledSite p q) (Θ.disjointUnion Θ') := by
  obtain ⟨-, -, ⟨E⟩⟩ := assembled_presentationEquivalent hwf hcut hnamed hwf' hnamed'
    hΦ' hΨ' hΧ' hΩ' hΘ hΘ'
  have hp := stable_linearAt hwf hcut hnamed hΦ hΨ hΦ' hΨ' hforest
  have hq := fullShift_linearAt (k := p.conclusions.length)
    (stable_linearPair hwf' hcut' hnamed' hΧ hΩ hΧ' hΩ').objective
    (stable_linearAt hwf' hcut' hnamed' hΧ hΩ hΧ' hΩ' hforest')
  rw [fullShift_disjointUnion] at hq
  have hno : (Φ'.disjointUnion Ψ').NoLinkAcross
      ((fullShift p.conclusions.length Χ').disjointUnion (fullShift p.conclusions.length Ω'))
      selectStable :=
    sides_noLinkAcross hwf hcut hnamed hwf' hcut' hnamed' hΦ hΨ hΦ' hΨ' hΧ hΩ hΧ' hΩ'
  have hbase := baseUniverse_linearConstellations (σ := signature) selectStable
  exact ⟨(hbase.congr E).mpr (hbase.disjointUnion hno hp.1 hq.1),
    Locations.LocatedAt.of_presentationEquiv E.symm
      (Locations.LocatedAt.disjointUnion (Locations.LocatedAt.mono (fun _ h => .inl h) hp.2)
        (Locations.LocatedAt.mono (fun _ h => .inr h) hq.2))⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The execution of the two sides, side by side, is the two executions side by side**
(`rayInjectiveExecutionRaw_disjointUnion`, through `sides_noLinkAcross`), multiplicities
included. -/
noncomputable def sides_executionRaw :
    (rayInjectiveExecutionRaw hMGU ((Φ'.disjointUnion Ψ').disjointUnion
        ((fullShift p.conclusions.length Χ').disjointUnion (fullShift p.conclusions.length Ω')))
        selectStable).PresentationEquiv
      ((rayInjectiveExecutionRaw hMGU (Φ'.disjointUnion Ψ') selectStable).disjointUnion
        (rayInjectiveExecutionRaw hMGU
          ((fullShift p.conclusions.length Χ').disjointUnion (fullShift p.conclusions.length Ω'))
          selectStable)) :=
  rayInjectiveExecutionRaw_disjointUnion hMGU
    (sides_noLinkAcross hwf hcut hnamed hwf' hcut' hnamed' hΦ hΨ hΦ' hΨ' hΧ hΩ hΧ' hΩ')

/-- **The entries of the assembled pair** are `p`'s, and `q`'s with their roots renamed by
`rootShift k`, `k` the number of `p`'s conclusions: on sets of entries, under `hMGU`. -/
theorem assembled_entries {Θ Θ' : RawConstellation signature}
    (hΘ : (p.juxtapose q).stableTest? (cp ++ cq) = some Θ)
    (hΘ' : (p.juxtapose q).stableVehicle? = some Θ') (s : UnorderedAlphaStar signature) :
    rayInjectiveExecutionEntries hMGU (Θ.disjointUnion Θ') selectStable s ↔
      rayInjectiveExecutionEntries hMGU (Φ'.disjointUnion Ψ') selectStable s ∨
        ∃ t, rayInjectiveExecutionEntries hMGU (Χ'.disjointUnion Ω') selectStable t ∧
          UnorderedAlphaStar.mapHeads (rootShift p.conclusions.length) t = s := by
  obtain ⟨-, -, ⟨E⟩⟩ := assembled_presentationEquivalent hwf hcut hnamed hwf' hnamed'
    hΦ' hΨ' hΧ' hΩ' hΘ hΘ'
  rw [rayInjectiveExecutionEntries_presentationEquiv hMGU E,
    rayInjectiveExecutionEntries_disjointUnion hMGU
      (sides_noLinkAcross hwf hcut hnamed hwf' hcut' hnamed' hΦ hΨ hΦ' hΨ' hΧ hΩ hΧ' hΩ'),
    (stable_fullShift_observations hwf' hcut' hnamed' hΧ hΩ hΧ' hΩ' hMGU _).1 s]

end Consequences

end ProofStructure

end TranscendentalSyntax.MLL
