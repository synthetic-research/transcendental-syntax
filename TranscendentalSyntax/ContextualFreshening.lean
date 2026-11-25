import TranscendentalSyntax.RelocationNaturality

/-!
# Relative freshening and contextual orthogonality

The next step of #58's C3 programme, set by #296's review (section 1): one component relocated into
sites fresh relative to another, possibly from overlapping local site names, against tests of the
other or separately scoped tests, and related to the assembled structure. One global injective map
cannot keep a site fixed for one operand and move it for the other, so each side gets its own map.
This module is a reconstruction (#58's evidence label 6) from ES2022 Thm 6.7's ⊗ and MIX cases
("By a conjugation µ such that Φax_S1 and Φax_S2 are made distinct, we can relocate the atoms";
"the MIX rule only places two proofs next to each other") and Defs 5.14–5.18 (disjoint
behaviours, pre-tensor, tensor, par).

- **Scoped embeddings** (`ScopedEmbedding`). Two local site spaces `L₁` and `L₂`, which may share
  sites or be equal, and a renaming of heads for each (#296's `FullHeadRenaming`, keeping the site
  colours), whose images of `L₁` and `L₂` are apart (`ScopedEmbedding.images_apart`). Instances:
  two relocations with apart images (`ScopedEmbedding.ofRelocations`), and the first side kept and
  the second fully shifted past `k` conclusions, sites and roots, when `L₁`'s indices are below `k`
  (`ScopedEmbedding.shiftPast`, with `FullHeadRenaming.id`). A constellation located at `L` goes to
  one located at the renamed sites (`renamedSites`, `locatedAt_mapRays`).
- **No link across, and execution side by side** (`ScopedEmbedding.noLinkAcross`,
  `ScopedEmbedding.executionRaw`, `ScopedEmbedding.entries`). `ι₁Φ` and `ι₂Ψ`, for `Φ` at `L₁` and
  `Ψ` at `L₂`, have no link across, whatever `L₁` and `L₂` share; so `Ex(ι₁Φ ⊎ ι₂Ψ)` presents
  `Ex(ι₁Φ) ⊎ Ex(ι₂Ψ)`, multiplicities included (`rayInjectiveExecutionRaw_disjointUnion`, ES2022 Lemma 3.14 for two
  blocks), and its entries are `Φ`'s renamed by `ι₁` and `Ψ`'s
  renamed by `ι₂`, as alternatives, when unlinked rays are applications.
- **Orthogonality against a scoped test `ι₁T₁ ⊎ ι₂T₂`** (`ScopedEmbedding.scopes`). The pair and the
  test present the two scopes `ι₁(Φ₁ ⊎ T₁)` and `ι₂(Φ₂ ⊎ T₂)` side by side, so:
  - `⊥^fin` splits into both scopes, counting classes with no condition on unlinked rays, and on
    sets of entries (`ScopedEmbedding.orthogonalFinClasses_iff`, `ScopedEmbedding.orthogonalFin_iff`);
  - `⊥^1` does not: the classes and entries of the two scopes are alternatives, not one star. The
    pair has one class exactly when one scope is `⊥^1` and the other has no class
    (`ScopedEmbedding.orthogonalOneClasses_iff`, `singleClass_disjointUnion_iff`), so both scopes
    with a class give a pair that is not `⊥^1` (`ScopedEmbedding.not_orthogonalOneClasses`); on sets
    of entries, one entry exactly when one scope is `⊥^1` and the other has none, or both scopes
    have one entry each and their renamings coincide (`ScopedEmbedding.orthogonalOne_iff`,
    `singleEntry_or_iff`);
  - freshening is invisible to each side: `ι₁Φ ⊥ ι₁T` exactly when `Φ ⊥ T`, #296's joint
    transport for the one map (`ScopedEmbedding.orthogonalFinClasses_left_iff`, `_right_iff`).
  `⊥^R` is not treated. By hand, not proved: `Roots` of the union is one star with the uncoloured
  rays of both scopes, while its entries are the scopes' alternatives, so when both scopes have an
  entry the pair cannot be `⊥^R` unless the two entries coincide.
- **Behaviours in context** (`ScopedEmbedding.pretensor_universeAt`,
  `ScopedEmbedding.orthogonalIn_tensorIn`, `ScopedEmbedding.mem_tensorIn_of_mem`,
  `ScopedEmbedding.mem_tensorIn_iff`). For a base `U` (#290's `PreBehaviour.BaseUniverse`) that
  does not see the two maps on site-prefixed constellations, behaviours `A` at `L₁` and `B` at `L₂`
  embedded as `ι₁A` and `ι₂B`: their pre-tensor lies in `𝒰` at the common sites
  (`ScopedEmbedding.sites`), the orthogonal of their tensor is that of the pre-tensor (#290, #292),
  and `ι₁Φ ⊎ ι₂Ψ` lies in the tensor when `Φ ∈ A` and `Ψ ∈ B`. The converse holds for `Φ` in
  `𝒰_{L₁}` and `Ψ` in `𝒰_{L₂}` when `U` splits along a union with no link across: a test of `A`,
  embedded by `ι₁`, is a test of the pre-tensor. Counting classes splits
  (`finiteClasses_disjointUnion_iff`), so there the membership is an equivalence
  (`ScopedEmbedding.mem_tensorIn_normalisingClassesAt_iff`); in #292's linear universe only the
  direction from `A` and `B` is proved (`ScopedEmbedding.mem_tensorIn_linearAt_of_mem`), as
  splitting the linear constellations is not.
- **MIX at disjoint sites** (`localParAt`, `tensorIn_subset_localParAt`, `mix_parIn_tests_twice`,
  `not_atMostOnePartner_twice`). With `A^⊥` taken in `𝒰_{L₁}` and `B^⊥` in `𝒰_{L₂}`, so that they
  are disjoint as ES2022 Def 5.16 asks of the tensor in Def 5.18's par, `A ⊗ B ⊆ A ⅋ B` in `𝒰_L`,
  for any base and any pre-behaviours. With every orthogonal taken in `𝒰_L` (`PreBehaviour.parIn`), a
  test of `B` at `L₂` is also a test of `A`, so two copies of it lie in `A^⊥ ⊗ B^⊥`; in the linear
  universe this fails (`ContextualFresheningExamples.global_mix_fails`): a ray of a member of `B`
  then has two partners. That comes from the linear universe's condition of at most one partner,
  which ES2022's `⊥^fin` does not have; whether MIX with every orthogonal in `𝒰_L` holds counting
  classes alone is not decided here. Reading Def 5.16's disjointness as asked of `A^⊥` and `B^⊥` in
  Def 5.18's par excludes this case, and that reading is the local par.
  - **`localParAt` is a different connective from `PreBehaviour.parIn`**, not a reformulation:
    each negation is taken in its own local universe before they are combined in `𝒰_L`, and
    `global_mix_fails` shows that the difference matters. So this MIX law does not prove Thm 6.7's
    MIX case. A semantic choice is open: either show that the formula interpretation uses local
    negations and that the source par agrees with `localParAt` on the intended disjoint behaviours,
    or treat `localParAt` as an alternative, site-indexed connective and establish its laws
    (involution, De Morgan, duality, associativity, invariance under the choice of embeddings)
    before using it for soundness.
  - `tensorIn_subset_localParAt` holds for any pre-behaviours, but local orthogonals of sets with
    members outside `𝒰_{L₁}` or `𝒰_{L₂}` can be weak or empty, so without local support it is not
    evidence that the connective interprets arbitrary formula behaviours adequately.
  - `global_mix_fails` is a counterexample to this library's globally relativised par in the linear
    universe, not to ES2022 Thm 6.7, whose domain and disjointness differ.
- **#295's assembled pair** (`ProofStructure.scopedEmbedding`, `ProofStructure.assembled_scoped`,
  `ProofStructure.assembled_orthogonalFinClasses_iff`,
  `ProofStructure.assembled_orthogonalOneClasses_iff`). The assembled stable test and vehicle are,
  up to presentation, the scoped embedding of the two sides with `ι₁` the identity and `ι₂` the full
  shift past the first structure's conclusions. So the law applies to juxtaposed proofs: the
  assembled pair is `⊥^fin` counting classes exactly when both sides' stable pairs are, and `⊥^1`
  only when one side has no class.

**What is not proved.** The ⊗ rule's prefix relocation (a route through a new tensor link), Def
6.1's basis and Def 5.6's adapters, typed sequents, and Thm 6.7 are not treated. The behaviour
results are for #290's and #292's located universes, read as ES2022 §6's localised formulas: they
are statements on universes and relations, not on the interpretation of formulas. The scoped
embeddings rename heads; Def 6.1 relocates by adding a star and executing, and the two are not
compared. On sets of entries the results ask that unlinked rays be applications, as #296's do; no
universe on sets of entries is used for behaviours here (#296's transported one is restricted to
constellations with no variable ray).

Readings: counting classes, and sets of entries under `hMGU`. Scope: the library's ray-injective
execution, which ES2022 Def 2.16 does not ask for, so none of this is an instance of a printed
result; ES2022 Def 5.14's disjointness is read as #285's no link across, which located
constellations at apart sites have. That is a sufficient separation, not ES2022's condition: Def 5.14
asks for empty shared-variable sets (Def 3.15, by access paths), and no bridge between the two is
proved here. Not treated either: coherence of scoped embeddings for more than two scopes
(reassociation, swap, repeated shifts and the transport of roots), and the converse membership in
the linear universe, which a splitting of linear constellations (finite support, at most one
partner and finite classes on each side) may give. `ContextualFresheningExamples` (`Calibration`) makes two
copies of one local site space fresh.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## The identity renaming of heads -/

/-- **The identity renaming of heads**: no plain symbol and no colour is renamed. -/
def FullHeadRenaming.id : FullHeadRenaming σ where
  plain := HeadRenaming.id
  colour f := f
  colourable_colour h := h
  arity_colour _ := rfl
  colour_injective h := h

theorem FullHeadRenaming.term_id (t : Term σ) : FullHeadRenaming.id.term t = t := by
  cases t with
  | var x => rfl
  | app head args => cases head <;> rfl

theorem FullHeadRenaming.mapRays_id (Φ : RawConstellation σ) :
    Φ.mapRays FullHeadRenaming.id.term = Φ :=
  RawConstellation.mapRays_eq_self fun r => FullHeadRenaming.term_id r.value

/-! ## The classes and entries of a union with no link across, side by side -/

/-- **No class**: `Φ` has no correct saturated class for `A`. -/
def RawConstellation.NoClass (Φ : RawConstellation σ) (A : Bool → Nat → Prop) : Prop :=
  RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A → False

/-- **No class, in every link-for-link correspondent**: the classes correspond (#205). -/
theorem RawConstellation.LinkCorrespondence.noClass {R R' : RawConstellation σ}
    {S S' : Bool → Nat → Prop} (h : R.LinkCorrespondence R' S S') (hR : R.NoClass S) :
    R'.NoClass S' :=
  fun d => hR (d.across h.symm)

section Union

/-- **No class does not see the presentation.** -/
theorem noClass_of_presentationEquiv {Φ Φ' : RawConstellation σ} {B : Bool → Nat → Prop}
    (e : Φ.PresentationEquiv Φ') (h : Φ.NoClass B) : Φ'.NoClass B :=
  fun d => h ((RayInjectiveCorrectSaturatedDiagram.transportBijection (A := B) e).backward d)

variable {X Y : RawConstellation σ} {S : Bool → Nat → Prop} (h : X.NoLinkAcross Y S)
include h

/-- **The union has finitely many classes exactly when both sides have**: its classes are those
of its sides (`RayInjectiveCorrectSaturatedDiagram.unionBijection`). -/
theorem finiteClasses_disjointUnion_iff :
    (X.disjointUnion Y).FiniteClasses S ↔ X.FiniteClasses S ∧ Y.FiniteClasses S := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨⟨L.filterMap fun d => (d.split h).getLeft?, fun c => List.mem_filterMap.mpr
        ⟨_, hL (RayInjectiveCorrectSaturatedDiagram.inl Y h c), ?_⟩⟩,
      ⟨L.filterMap fun d => (d.split h).getRight?, fun c => List.mem_filterMap.mpr
        ⟨_, hL (RayInjectiveCorrectSaturatedDiagram.inr X h c), ?_⟩⟩⟩
    · rw [RayInjectiveCorrectSaturatedDiagram.split_inl]
      rfl
    · rw [RayInjectiveCorrectSaturatedDiagram.split_inr]
      rfl
  · exact fun ⟨hX, hY⟩ => normalisingClasses_disjointUnion h hX hY

/-- **The union has exactly one class exactly when one side has one and the other none.** Its
classes are the two sides' classes, as alternatives: one class on each side makes two classes of
the union, not one. -/
theorem singleClass_disjointUnion_iff :
    (X.disjointUnion Y).SingleClass S ↔
      (X.SingleClass S ∧ Y.NoClass S) ∨ (X.NoClass S ∧ Y.SingleClass S) := by
  constructor
  · rintro ⟨d, hd⟩
    have hsplit : ∀ d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (X.disjointUnion Y)) S,
        d'.split h = d.split h := fun d' => by rw [hd d']
    cases hs : d.split h with
    | inl c =>
        refine .inl ⟨⟨c, fun c' => ?_⟩, fun e => ?_⟩
        · have := hsplit (RayInjectiveCorrectSaturatedDiagram.inl Y h c')
          rw [RayInjectiveCorrectSaturatedDiagram.split_inl, hs] at this
          exact Sum.inl.inj this
        · have := hsplit (RayInjectiveCorrectSaturatedDiagram.inr X h e)
          rw [RayInjectiveCorrectSaturatedDiagram.split_inr, hs] at this
          cases this
    | inr c =>
        refine .inr ⟨fun e => ?_, ⟨c, fun c' => ?_⟩⟩
        · have := hsplit (RayInjectiveCorrectSaturatedDiagram.inl Y h e)
          rw [RayInjectiveCorrectSaturatedDiagram.split_inl, hs] at this
          cases this
        · have := hsplit (RayInjectiveCorrectSaturatedDiagram.inr X h c')
          rw [RayInjectiveCorrectSaturatedDiagram.split_inr, hs] at this
          exact Sum.inr.inj this
  · rintro (⟨⟨c, hc⟩, hY⟩ | ⟨hX, ⟨c, hc⟩⟩)
    · refine ⟨RayInjectiveCorrectSaturatedDiagram.inl Y h c, fun d => ?_⟩
      rw [← RayInjectiveCorrectSaturatedDiagram.elim_split h d]
      cases d.split h with
      | inl c' => rw [hc c']; rfl
      | inr e => exact (hY e).elim
    · refine ⟨RayInjectiveCorrectSaturatedDiagram.inr X h c, fun d => ?_⟩
      rw [← RayInjectiveCorrectSaturatedDiagram.elim_split h d]
      cases d.split h with
      | inl e => exact (hX e).elim
      | inr c' => rw [hc c']; rfl

end Union

/-- **A union of two sets of entries is finite exactly when both are.** -/
theorem finiteEntries_or_iff {P Q : UnorderedAlphaStar σ → Prop} :
    FiniteEntries (fun s => P s ∨ Q s) ↔ FiniteEntries P ∧ FiniteEntries Q :=
  ⟨fun ⟨L, hL⟩ => ⟨⟨L, fun s h => hL s (.inl h)⟩, ⟨L, fun s h => hL s (.inr h)⟩⟩,
    fun ⟨⟨L, hL⟩, ⟨L', hL'⟩⟩ => ⟨L ++ L', fun s h => h.elim
      (fun h => List.mem_append_left _ (hL s h)) (fun h => List.mem_append_right _ (hL' s h))⟩⟩

/-- **A union of two sets of entries has exactly one element** exactly when one has one and the
other none, or both have the same one. The entries of a union are alternatives. -/
theorem singleEntry_or_iff {P Q : UnorderedAlphaStar σ → Prop} :
    SingleEntry (fun s => P s ∨ Q s) ↔
      (SingleEntry P ∧ ∀ s, ¬ Q s) ∨ ((∀ s, ¬ P s) ∧ SingleEntry Q) ∨
        ∃ s, (∀ t, P t ↔ t = s) ∧ (∀ t, Q t ↔ t = s) := by
  constructor
  · rintro ⟨s, hs⟩
    by_cases hP : ∃ t, P t
    · by_cases hQ : ∃ t, Q t
      · obtain ⟨t₁, h₁⟩ := hP
        obtain ⟨t₂, h₂⟩ := hQ
        have e₁ := (hs t₁).mp (.inl h₁)
        have e₂ := (hs t₂).mp (.inr h₂)
        subst e₁
        exact .inr (.inr ⟨t₁, fun t => ⟨fun h => (hs t).mp (.inl h), fun e => e ▸ h₁⟩,
          fun t => ⟨fun h => (hs t).mp (.inr h), fun e => e ▸ e₂ ▸ h₂⟩⟩)
      · refine .inl ⟨⟨s, fun t => ⟨fun h => (hs t).mp (.inl h), fun e => ?_⟩⟩,
          fun t h => hQ ⟨t, h⟩⟩
        exact ((hs t).mpr e).resolve_right fun h => hQ ⟨t, h⟩
    · refine .inr (.inl ⟨fun t h => hP ⟨t, h⟩, ⟨s, fun t => ⟨fun h => (hs t).mp (.inr h),
        fun e => ?_⟩⟩⟩)
      exact ((hs t).mpr e).resolve_left fun h => hP ⟨t, h⟩
  · rintro (⟨⟨s, hs⟩, hQ⟩ | ⟨hP, ⟨s, hs⟩⟩ | ⟨s, hP, hQ⟩)
    · exact ⟨s, fun t => ⟨fun h => h.elim (hs t).mp fun h => (hQ t h).elim,
        fun e => .inl ((hs t).mpr e)⟩⟩
    · exact ⟨s, fun t => ⟨fun h => h.elim (fun h => (hP t h).elim) (hs t).mp,
        fun e => .inr ((hs t).mpr e)⟩⟩
    · exact ⟨s, fun t => ⟨fun h => h.elim (hP t).mp (hQ t).mp, fun e => .inl ((hP t).mpr e)⟩⟩

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## Sites renamed by a renaming of heads -/

theorem keepsSites_id : KeepsSites (FullHeadRenaming.id (σ := signature)) := fun _ _ => Iff.rfl

/-- **The sites `L`, renamed by `μ`**: the sites whose colour is the new name of the colour of a
site of `L`. -/
def renamedSites (μ : FullHeadRenaming signature) (L : StableSite → Prop) : StableSite → Prop :=
  fun ℓ' => ∃ ℓ, L ℓ ∧ μ.colour ℓ.colour = ℓ'.colour

/-- **A constellation located at `L`, renamed by a renaming that keeps the site colours, is
located at the renamed sites.** -/
theorem locatedAt_mapRays {μ : FullHeadRenaming signature} (hμ : KeepsSites μ)
    {L : StableSite → Prop} {Φ : RawConstellation signature}
    (h : stableLocations.LocatedAt L selectStable Φ) :
    stableLocations.LocatedAt (renamedSites μ L) selectStable (Φ.mapRays μ.term) := by
  intro i r' hsel
  obtain ⟨r, -, hr⟩ := RawConstellation.mapRays_ray r'
  rw [hr] at hsel ⊢
  have hsel₀ := (μ.hasSelectedColour_term_iff (S := selectStable) hμ r.value).mp hsel
  obtain ⟨ℓ, hL, hat⟩ := h r hsel₀
  obtain ⟨b, hf, y, hy⟩ := eq_colouredBy_of_at hat hsel₀
  rw [hy] at hat ⊢
  rw [term_colouredBy]
  obtain ⟨ℓ', hℓ'⟩ : selectStable b (μ.colour ℓ.colour) := (hμ b _).mpr ⟨ℓ, rfl⟩
  obtain ⟨-, π, hπ⟩ := at_colouredBy_iff.mp hat
  exact ⟨ℓ', ⟨ℓ, hL, hℓ'⟩, at_colouredBy_iff.mpr ⟨hℓ', π, hπ⟩⟩

/-! ## Scoped embeddings -/

/-- **A scoped embedding** of two local site spaces `L₁` and `L₂` into one: a renaming of heads
for each, each keeping the site colours, whose images of `L₁` and `L₂` are apart. `L₁` and `L₂`
may overlap, or be equal: each side's sites are renamed by its own map. -/
structure ScopedEmbedding (L₁ L₂ : StableSite → Prop) where
  /-- The embedding of the first side. -/
  left : FullHeadRenaming signature
  /-- The embedding of the second side. -/
  right : FullHeadRenaming signature
  /-- The first keeps the site colours. -/
  keepsSites_left : KeepsSites left
  /-- The second keeps the site colours. -/
  keepsSites_right : KeepsSites right
  /-- The images of `L₁` and `L₂` are apart. -/
  apart : ∀ ℓ₁ ℓ₂, L₁ ℓ₁ → L₂ ℓ₂ → left.colour ℓ₁.colour ≠ right.colour ℓ₂.colour

namespace ScopedEmbedding

variable {L₁ L₂ : StableSite → Prop} (ι : ScopedEmbedding L₁ L₂)

/-- **The common sites**: those of `L₁` renamed by the first map, and those of `L₂` by the
second. -/
def sites : StableSite → Prop :=
  fun ℓ => renamedSites ι.left L₁ ℓ ∨ renamedSites ι.right L₂ ℓ

/-- **The two images are disjoint.** -/
theorem images_apart : ∀ ℓ, renamedSites ι.left L₁ ℓ → ¬ renamedSites ι.right L₂ ℓ := by
  rintro ℓ ⟨ℓ₁, h₁, e₁⟩ ⟨ℓ₂, h₂, e₂⟩
  exact ι.apart ℓ₁ ℓ₂ h₁ h₂ (e₁.trans e₂.symm)

/-- **Two relocations whose images of `L₁` and `L₂` are apart.** -/
noncomputable def ofRelocations (ρ₁ ρ₂ : SiteRelocation)
    (h : ∀ ℓ₁ ℓ₂, L₁ ℓ₁ → L₂ ℓ₂ → ρ₁.map ℓ₁ ≠ ρ₂.map ℓ₂) : ScopedEmbedding L₁ L₂ where
  left := ρ₁.heads
  right := ρ₂.heads
  keepsSites_left := ρ₁.keepsSites_heads
  keepsSites_right := ρ₂.keepsSites_heads
  apart ℓ₁ ℓ₂ h₁ h₂ e := h ℓ₁ ℓ₂ h₁ h₂ (StableSite.colour_injective (by
    have e' : ρ₁.colourMap ℓ₁.colour = ρ₂.colourMap ℓ₂.colour := e
    rwa [SiteRelocation.colourMap_colour, SiteRelocation.colourMap_colour] at e'))

/-- **The first side kept, the second fully shifted past `k` conclusions** (#295's full shift,
sites and roots), when the sites of `L₁` have indices below `k`. -/
noncomputable def shiftPast (k : Nat) (h : ∀ ℓ, L₁ ℓ → ℓ.index < k) : ScopedEmbedding L₁ L₂ where
  left := FullHeadRenaming.id
  right := SiteRelocation.fullHeads k
  keepsSites_left := keepsSites_id
  keepsSites_right := SiteRelocation.keepsSites_fullHeads k
  apart ℓ₁ ℓ₂ h₁ _ e := SiteRelocation.ne_shift (h ℓ₁ h₁) ℓ₂ (StableSite.colour_injective (by
    have e' : ℓ₁.colour = (SiteRelocation.shift k).colourMap ℓ₂.colour := e
    rw [SiteRelocation.colourMap_colour] at e'
    exact e'.symm))

theorem shiftPast_left {k : Nat} {h : ∀ ℓ, L₁ ℓ → ℓ.index < k} (Φ : RawConstellation signature) :
    Φ.mapRays (shiftPast (L₂ := L₂) k h).left.term = Φ :=
  FullHeadRenaming.mapRays_id Φ

theorem shiftPast_right {k : Nat} {h : ∀ ℓ, L₁ ℓ → ℓ.index < k} (Ψ : RawConstellation signature) :
    Ψ.mapRays (shiftPast (L₂ := L₂) k h).right.term = SiteRelocation.fullShift k Ψ :=
  (SiteRelocation.fullShift_eq k Ψ).symm

/-! ## The disjoint-context law: no link across, and execution side by side -/

variable {Φ Ψ : RawConstellation signature}

/-- **No link across**: a constellation at `L₁` and one at `L₂`, embedded each by its own map,
have no link across, whatever `L₁` and `L₂` share. -/
theorem noLinkAcross (hΦ : stableLocations.LocatedAt L₁ selectStable Φ)
    (hΨ : stableLocations.LocatedAt L₂ selectStable Ψ) :
    (Φ.mapRays ι.left.term).NoLinkAcross (Ψ.mapRays ι.right.term) selectStable :=
  Locations.LocatedAt.noLinkAcross ι.images_apart (locatedAt_mapRays ι.keepsSites_left hΦ)
    (locatedAt_mapRays ι.keepsSites_right hΨ)

/-- **Located at the common sites.** -/
theorem locatedAt_sites (hΦ : stableLocations.LocatedAt L₁ selectStable Φ)
    (hΨ : stableLocations.LocatedAt L₂ selectStable Ψ) :
    stableLocations.LocatedAt ι.sites selectStable
      ((Φ.mapRays ι.left.term).disjointUnion (Ψ.mapRays ι.right.term)) :=
  Locations.LocatedAt.disjointUnion
    (Locations.LocatedAt.mono (fun _ => Or.inl) (locatedAt_mapRays ι.keepsSites_left hΦ))
    (Locations.LocatedAt.mono (fun _ => Or.inr) (locatedAt_mapRays ι.keepsSites_right hΨ))

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The embedded pair executes side by side** (`rayInjectiveExecutionRaw_disjointUnion`):
`Ex(ι₁Φ ⊎ ι₂Ψ)` is an equivalent presentation of `Ex(ι₁Φ) ⊎ Ex(ι₂Ψ)`, multiplicities
included. -/
noncomputable def executionRaw (hΦ : stableLocations.LocatedAt L₁ selectStable Φ)
    (hΨ : stableLocations.LocatedAt L₂ selectStable Ψ) :
    (rayInjectiveExecutionRaw hMGU
        ((Φ.mapRays ι.left.term).disjointUnion (Ψ.mapRays ι.right.term)) selectStable).PresentationEquiv
      ((rayInjectiveExecutionRaw hMGU (Φ.mapRays ι.left.term) selectStable).disjointUnion
        (rayInjectiveExecutionRaw hMGU (Ψ.mapRays ι.right.term) selectStable)) :=
  rayInjectiveExecutionRaw_disjointUnion hMGU (ι.noLinkAcross hΦ hΨ)

/-- **The entries of the embedded pair** are those of `Φ` renamed by the first map, and those of
`Ψ` renamed by the second, as alternatives, when every ray with no partner is an application. -/
theorem entries (hΦ : stableLocations.LocatedAt L₁ selectStable Φ)
    (hΨ : stableLocations.LocatedAt L₂ selectStable Ψ) (happ₁ : UnlinkedApplications Φ)
    (happ₂ : UnlinkedApplications Ψ) (s : UnorderedAlphaStar signature) :
    rayInjectiveExecutionEntries hMGU
        ((Φ.mapRays ι.left.term).disjointUnion (Ψ.mapRays ι.right.term)) selectStable s ↔
      (∃ t, rayInjectiveExecutionEntries hMGU Φ selectStable t ∧
          UnorderedAlphaStar.mapFullHeads ι.left t = s) ∨
        ∃ t, rayInjectiveExecutionEntries hMGU Ψ selectStable t ∧
          UnorderedAlphaStar.mapFullHeads ι.right t = s := by
  rw [rayInjectiveExecutionEntries_disjointUnion hMGU (ι.noLinkAcross hΦ hΨ),
    entries_mapRays hMGU ι.keepsSites_left (SitePrefixed.of_locatedAt hΦ) happ₁,
    entries_mapRays hMGU ι.keepsSites_right (SitePrefixed.of_locatedAt hΨ) happ₂]

/-! ## Orthogonality against a scoped test -/

variable {Φ₁ T₁ Φ₂ T₂ : RawConstellation signature}

/-- **The pair against the test is the two scopes side by side**: `(ι₁Φ₁ ⊎ ι₂Φ₂) ⊎ (ι₁T₁ ⊎ ι₂T₂)`
presents `ι₁(Φ₁ ⊎ T₁) ⊎ ι₂(Φ₂ ⊎ T₂)`. -/
noncomputable def scopes (Φ₁ T₁ Φ₂ T₂ : RawConstellation signature) :
    (((Φ₁.mapRays ι.left.term).disjointUnion (Φ₂.mapRays ι.right.term)).disjointUnion
        ((T₁.mapRays ι.left.term).disjointUnion (T₂.mapRays ι.right.term))).PresentationEquiv
      (((Φ₁.disjointUnion T₁).mapRays ι.left.term).disjointUnion
        ((Φ₂.disjointUnion T₂).mapRays ι.right.term)) := by
  rw [RawConstellation.mapRays_disjointUnion, RawConstellation.mapRays_disjointUnion]
  exact ProofStructure.medial _ _ _ _

/-- **Freshening is invisible to each side, `⊥^fin` counting classes**: `ι₁Φ ⊥ ι₁T` exactly when
`Φ ⊥ T`, by #296's joint transport for the one map. -/
theorem orthogonalFinClasses_left_iff
    (h : stableLocations.LocatedAt L₁ selectStable (Φ₁.disjointUnion T₁)) :
    OrthogonalFinClasses selectStable (Φ₁.mapRays ι.left.term) (T₁.mapRays ι.left.term) ↔
      OrthogonalFinClasses selectStable Φ₁ T₁ :=
  orthogonalFinClasses_mapRays_iff ι.keepsSites_left (SitePrefixed.of_locatedAt h)

/-- **And for the second side.** -/
theorem orthogonalFinClasses_right_iff
    (h : stableLocations.LocatedAt L₂ selectStable (Φ₂.disjointUnion T₂)) :
    OrthogonalFinClasses selectStable (Φ₂.mapRays ι.right.term) (T₂.mapRays ι.right.term) ↔
      OrthogonalFinClasses selectStable Φ₂ T₂ :=
  orthogonalFinClasses_mapRays_iff ι.keepsSites_right (SitePrefixed.of_locatedAt h)

section Scoped

variable (h₁ : stableLocations.LocatedAt L₁ selectStable (Φ₁.disjointUnion T₁))
  (h₂ : stableLocations.LocatedAt L₂ selectStable (Φ₂.disjointUnion T₂))
include h₁ h₂

/-- **`⊥^fin` counting classes against a scoped test splits into the two scopes**:
`ι₁Φ₁ ⊎ ι₂Φ₂ ⊥ ι₁T₁ ⊎ ι₂T₂` exactly when `Φ₁ ⊥ T₁` and `Φ₂ ⊥ T₂`. No condition on unlinked
rays. -/
theorem orthogonalFinClasses_iff :
    OrthogonalFinClasses selectStable
        ((Φ₁.mapRays ι.left.term).disjointUnion (Φ₂.mapRays ι.right.term))
        ((T₁.mapRays ι.left.term).disjointUnion (T₂.mapRays ι.right.term)) ↔
      OrthogonalFinClasses selectStable Φ₁ T₁ ∧ OrthogonalFinClasses selectStable Φ₂ T₂ := by
  have E := ι.scopes Φ₁ T₁ Φ₂ T₂
  have hno : RawConstellation.NoLinkAcross _ _ selectStable := ι.noLinkAcross h₁ h₂
  have lc₁ := linkCorrespondence_term ι.keepsSites_left (SitePrefixed.of_locatedAt h₁)
  have lc₂ := linkCorrespondence_term ι.keepsSites_right (SitePrefixed.of_locatedAt h₂)
  unfold OrthogonalFinClasses
  constructor
  · intro h
    obtain ⟨a, b⟩ := (finiteClasses_disjointUnion_iff hno).mp (h.of_presentationEquiv E)
    exact ⟨lc₁.symm.finiteClasses a, lc₂.symm.finiteClasses b⟩
  · rintro ⟨a, b⟩
    exact ((finiteClasses_disjointUnion_iff hno).mpr
      ⟨lc₁.finiteClasses a, lc₂.finiteClasses b⟩).of_presentationEquiv E.symm

/-- **`⊥^1` counting classes against a scoped test**: the classes of the two scopes are
alternatives, so the pair has exactly one class when one scope is `⊥^1` and the other has no
class at all. Both scopes `⊥^1` give two classes, and the pair is not `⊥^1`
(`not_orthogonalOneClasses`). -/
theorem orthogonalOneClasses_iff :
    OrthogonalOneClasses selectStable
        ((Φ₁.mapRays ι.left.term).disjointUnion (Φ₂.mapRays ι.right.term))
        ((T₁.mapRays ι.left.term).disjointUnion (T₂.mapRays ι.right.term)) ↔
      (OrthogonalOneClasses selectStable Φ₁ T₁ ∧ (Φ₂.disjointUnion T₂).NoClass selectStable) ∨
        ((Φ₁.disjointUnion T₁).NoClass selectStable ∧ OrthogonalOneClasses selectStable Φ₂ T₂) := by
  have E := ι.scopes Φ₁ T₁ Φ₂ T₂
  have hno : RawConstellation.NoLinkAcross _ _ selectStable := ι.noLinkAcross h₁ h₂
  have lc₁ := linkCorrespondence_term ι.keepsSites_left (SitePrefixed.of_locatedAt h₁)
  have lc₂ := linkCorrespondence_term ι.keepsSites_right (SitePrefixed.of_locatedAt h₂)
  unfold OrthogonalOneClasses
  constructor
  · intro h
    rcases (singleClass_disjointUnion_iff hno).mp (h.of_presentationEquiv E) with
      ⟨a, b⟩ | ⟨a, b⟩
    · exact .inl ⟨lc₁.symm.singleClass a, lc₂.symm.noClass b⟩
    · exact .inr ⟨lc₁.symm.noClass a, lc₂.symm.singleClass b⟩
  · intro h
    refine RawConstellation.SingleClass.of_presentationEquiv E.symm
      ((singleClass_disjointUnion_iff hno).mpr ?_)
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inl ⟨lc₁.singleClass a, lc₂.noClass b⟩
    · exact .inr ⟨lc₁.noClass a, lc₂.singleClass b⟩

/-- **Both scopes with a class: the pair is not `⊥^1` counting classes**, whatever each scope's
own `⊥^1`. -/
theorem not_orthogonalOneClasses
    (c₁ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Φ₁.disjointUnion T₁)) selectStable)
    (c₂ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Φ₂.disjointUnion T₂)) selectStable) :
    ¬ OrthogonalOneClasses selectStable
        ((Φ₁.mapRays ι.left.term).disjointUnion (Φ₂.mapRays ι.right.term))
        ((T₁.mapRays ι.left.term).disjointUnion (T₂.mapRays ι.right.term)) := fun h => by
  rcases (ι.orthogonalOneClasses_iff h₁ h₂).mp h with ⟨-, b⟩ | ⟨a, -⟩
  · exact b c₂
  · exact a c₁

variable (happ₁ : UnlinkedApplications (Φ₁.disjointUnion T₁))
  (happ₂ : UnlinkedApplications (Φ₂.disjointUnion T₂))
include happ₁ happ₂

/-- **The entries of the pair against the scoped test** are those of the two scopes, each renamed
by its map, as alternatives. -/
theorem scopes_entries (s : UnorderedAlphaStar signature) :
    rayInjectiveExecutionEntries hMGU
        (((Φ₁.mapRays ι.left.term).disjointUnion (Φ₂.mapRays ι.right.term)).disjointUnion
          ((T₁.mapRays ι.left.term).disjointUnion (T₂.mapRays ι.right.term))) selectStable s ↔
      (∃ t, rayInjectiveExecutionEntries hMGU (Φ₁.disjointUnion T₁) selectStable t ∧
          UnorderedAlphaStar.mapFullHeads ι.left t = s) ∨
        ∃ t, rayInjectiveExecutionEntries hMGU (Φ₂.disjointUnion T₂) selectStable t ∧
          UnorderedAlphaStar.mapFullHeads ι.right t = s := by
  rw [rayInjectiveExecutionEntries_presentationEquiv hMGU (ι.scopes Φ₁ T₁ Φ₂ T₂)]
  exact ι.entries hMGU h₁ h₂ happ₁ happ₂ s

/-- **`⊥^fin` on sets of entries against a scoped test splits into the two scopes.** -/
theorem orthogonalFin_iff :
    OrthogonalFin hMGU selectStable
        ((Φ₁.mapRays ι.left.term).disjointUnion (Φ₂.mapRays ι.right.term))
        ((T₁.mapRays ι.left.term).disjointUnion (T₂.mapRays ι.right.term)) ↔
      OrthogonalFin hMGU selectStable Φ₁ T₁ ∧ OrthogonalFin hMGU selectStable Φ₂ T₂ := by
  unfold OrthogonalFin
  rw [rayInjectiveExecutionEntries_presentationEquiv hMGU (ι.scopes Φ₁ T₁ Φ₂ T₂)]
  have hE : rayInjectiveExecutionEntries hMGU
      (((Φ₁.disjointUnion T₁).mapRays ι.left.term).disjointUnion
        ((Φ₂.disjointUnion T₂).mapRays ι.right.term)) selectStable =
      fun s => rayInjectiveExecutionEntries hMGU ((Φ₁.disjointUnion T₁).mapRays ι.left.term)
          selectStable s ∨
        rayInjectiveExecutionEntries hMGU ((Φ₂.disjointUnion T₂).mapRays ι.right.term)
          selectStable s :=
    funext fun s => propext (rayInjectiveExecutionEntries_disjointUnion hMGU
      (ι.noLinkAcross h₁ h₂) s)
  rw [hE, finiteEntries_or_iff,
    finiteEntries_recolourUpToFull_iff hMGU
      (recolouringUpToFull_term ι.keepsSites_left (SitePrefixed.of_locatedAt h₁) happ₁),
    finiteEntries_recolourUpToFull_iff hMGU
      (recolouringUpToFull_term ι.keepsSites_right (SitePrefixed.of_locatedAt h₂) happ₂)]

/-- **`⊥^1` on sets of entries against a scoped test.** The entries of the two scopes are
alternatives: the pair has exactly one entry when one scope is `⊥^1` and the other has no entry,
or when both scopes have one entry each and their renamings coincide. -/
theorem orthogonalOne_iff :
    OrthogonalOne hMGU selectStable
        ((Φ₁.mapRays ι.left.term).disjointUnion (Φ₂.mapRays ι.right.term))
        ((T₁.mapRays ι.left.term).disjointUnion (T₂.mapRays ι.right.term)) ↔
      (OrthogonalOne hMGU selectStable Φ₁ T₁ ∧
          ∀ s, ¬ rayInjectiveExecutionEntries hMGU (Φ₂.disjointUnion T₂) selectStable s) ∨
        ((∀ s, ¬ rayInjectiveExecutionEntries hMGU (Φ₁.disjointUnion T₁) selectStable s) ∧
          OrthogonalOne hMGU selectStable Φ₂ T₂) ∨
        ∃ s, (∀ t, (∃ u, rayInjectiveExecutionEntries hMGU (Φ₁.disjointUnion T₁) selectStable u ∧
              UnorderedAlphaStar.mapFullHeads ι.left u = t) ↔ t = s) ∧
          (∀ t, (∃ u, rayInjectiveExecutionEntries hMGU (Φ₂.disjointUnion T₂) selectStable u ∧
              UnorderedAlphaStar.mapFullHeads ι.right u = t) ↔ t = s) := by
  have hE := funext fun s => propext (ι.scopes_entries hMGU h₁ h₂ happ₁ happ₂ s)
  unfold OrthogonalOne
  rw [hE, singleEntry_or_iff]
  have e₁ := entries_mapRays hMGU ι.keepsSites_left (SitePrefixed.of_locatedAt h₁) happ₁
  have e₂ := entries_mapRays hMGU ι.keepsSites_right (SitePrefixed.of_locatedAt h₂) happ₂
  have s₁ : SingleEntry (fun s => ∃ t, rayInjectiveExecutionEntries hMGU (Φ₁.disjointUnion T₁)
      selectStable t ∧ UnorderedAlphaStar.mapFullHeads ι.left t = s) ↔
      SingleEntry (rayInjectiveExecutionEntries hMGU (Φ₁.disjointUnion T₁) selectStable) := by
    rw [← funext fun s => propext (e₁ s)]
    exact singleEntry_recolourUpToFull_iff hMGU
      (recolouringUpToFull_term ι.keepsSites_left (SitePrefixed.of_locatedAt h₁) happ₁)
  have s₂ : SingleEntry (fun s => ∃ t, rayInjectiveExecutionEntries hMGU (Φ₂.disjointUnion T₂)
      selectStable t ∧ UnorderedAlphaStar.mapFullHeads ι.right t = s) ↔
      SingleEntry (rayInjectiveExecutionEntries hMGU (Φ₂.disjointUnion T₂) selectStable) := by
    rw [← funext fun s => propext (e₂ s)]
    exact singleEntry_recolourUpToFull_iff hMGU
      (recolouringUpToFull_term ι.keepsSites_right (SitePrefixed.of_locatedAt h₂) happ₂)
  have n : ∀ {E : UnorderedAlphaStar signature → Prop} {μ : FullHeadRenaming signature},
      (∀ s, ¬ ∃ t, E t ∧ UnorderedAlphaStar.mapFullHeads μ t = s) ↔ ∀ s, ¬ E s :=
    ⟨fun h s hs => h _ ⟨s, hs, rfl⟩, fun h _ ⟨t, ht, _⟩ => h t ht⟩
  rw [s₁, s₂, n, n]

end Scoped

/-! ## Behaviours in context -/

section Behaviours

variable {U : PreBehaviour signature}

/-- Three constellations, the last two exchanged. -/
noncomputable def swapRight (X Y Z : RawConstellation signature) :
    ((X.disjointUnion Y).disjointUnion Z).PresentationEquiv ((X.disjointUnion Z).disjointUnion Y) :=
  (RawConstellation.disjointUnion_assoc X Y Z).trans
    (((RawConstellation.PresentationEquiv.refl X).disjointUnion
      (RawConstellation.disjointUnion_comm Y Z)).trans
      (RawConstellation.disjointUnion_assoc X Z Y).symm)

/-- Three constellations, the first two exchanged. -/
noncomputable def swapLeft (X Y Z : RawConstellation signature) :
    (X.disjointUnion (Y.disjointUnion Z)).PresentationEquiv (Y.disjointUnion (X.disjointUnion Z)) :=
  (RawConstellation.disjointUnion_assoc X Y Z).symm.trans
    (((RawConstellation.disjointUnion_comm X Y).disjointUnion
      (RawConstellation.PresentationEquiv.refl Z)).trans
      (RawConstellation.disjointUnion_assoc Y X Z))

/-- **A member of `𝒰_{L₁}`, embedded by the first map, lies in `𝒰` at the renamed sites**, for a
base that does not see the first map on site-prefixed constellations. -/
theorem universeAt_left
    (hinvL : ∀ Z, SitePrefixed Z → (U (Z.mapRays ι.left.term) ↔ U Z)) {Φ : RawConstellation signature}
    (h : stableLocations.UniverseAt selectStable U L₁ Φ) :
    stableLocations.UniverseAt selectStable U (renamedSites ι.left L₁) (Φ.mapRays ι.left.term) :=
  ⟨(hinvL Φ (SitePrefixed.of_locatedAt h.2)).mpr h.1, locatedAt_mapRays ι.keepsSites_left h.2⟩

/-- **And the second.** -/
theorem universeAt_right
    (hinvR : ∀ Z, SitePrefixed Z → (U (Z.mapRays ι.right.term) ↔ U Z)) {Ψ : RawConstellation signature}
    (h : stableLocations.UniverseAt selectStable U L₂ Ψ) :
    stableLocations.UniverseAt selectStable U (renamedSites ι.right L₂) (Ψ.mapRays ι.right.term) :=
  ⟨(hinvR Ψ (SitePrefixed.of_locatedAt h.2)).mpr h.1, locatedAt_mapRays ι.keepsSites_right h.2⟩

variable (hU : PreBehaviour.BaseUniverse selectStable U)
  (hinvL : ∀ Z, SitePrefixed Z → (U (Z.mapRays ι.left.term) ↔ U Z))
  (hinvR : ∀ Z, SitePrefixed Z → (U (Z.mapRays ι.right.term) ↔ U Z))
  {A B : PreBehaviour signature}

include hU hinvL hinvR in
/-- **The pre-tensor of the embedded pre-behaviours lies in the universe at the common sites**,
for pre-behaviours of `𝒰_{L₁}` and `𝒰_{L₂}`: the hypothesis that #290's and #292's tensor results
put on it. -/
theorem pretensor_universeAt (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable U L₁ Φ)
    (hB : ∀ Ψ, B Ψ → stableLocations.UniverseAt selectStable U L₂ Ψ) :
    ∀ Θ, (PreBehaviour.image (·.mapRays ι.left.term) A).pretensor
        (PreBehaviour.image (·.mapRays ι.right.term) B) Θ →
      stableLocations.UniverseAt selectStable U ι.sites Θ :=
  Locations.pretensor_universeAt hU ι.images_apart (fun _ => Or.inl) (fun _ => Or.inr)
    (fun _ ⟨Φ, hΦ, e⟩ => e ▸ ι.universeAt_left hinvL (hA Φ hΦ))
    (fun _ ⟨Ψ, hΨ, e⟩ => e ▸ ι.universeAt_right hinvR (hB Ψ hΨ))

include hU hinvL hinvR in
/-- **The orthogonal of the tensor of the embedded pre-behaviours is that of their pre-tensor**,
computed in the universe at the common sites (`Locations.orthogonalIn_tensorIn_universeAt`, #290,
#292). -/
theorem orthogonalIn_tensorIn (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable U L₁ Φ)
    (hB : ∀ Ψ, B Ψ → stableLocations.UniverseAt selectStable U L₂ Ψ) :
    PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U ι.sites)
        (stableLocations.OrthogonalAt selectStable U ι.sites)
        (PreBehaviour.tensorIn (stableLocations.UniverseAt selectStable U ι.sites)
          (stableLocations.OrthogonalAt selectStable U ι.sites)
          (PreBehaviour.image (·.mapRays ι.left.term) A)
          (PreBehaviour.image (·.mapRays ι.right.term) B)) =
      PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U ι.sites)
        (stableLocations.OrthogonalAt selectStable U ι.sites)
        ((PreBehaviour.image (·.mapRays ι.left.term) A).pretensor
          (PreBehaviour.image (·.mapRays ι.right.term) B)) :=
  Locations.orthogonalIn_tensorIn_universeAt hU ι.images_apart (fun _ => Or.inl) (fun _ => Or.inr)
    (fun _ ⟨Φ, hΦ, e⟩ => e ▸ ι.universeAt_left hinvL (hA Φ hΦ))
    (fun _ ⟨Ψ, hΨ, e⟩ => e ▸ ι.universeAt_right hinvR (hB Ψ hΨ))

include hU hinvL hinvR in
/-- **The embedded pair of members lies in the tensor of the embedded pre-behaviours**, computed
at the common sites: the honest direction, for any base that does not see the two maps. -/
theorem mem_tensorIn_of_mem (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable U L₁ Φ)
    (hB : ∀ Ψ, B Ψ → stableLocations.UniverseAt selectStable U L₂ Ψ) {Φ Ψ : RawConstellation signature}
    (hΦ : A Φ) (hΨ : B Ψ) :
    PreBehaviour.tensorIn (stableLocations.UniverseAt selectStable U ι.sites)
      (stableLocations.OrthogonalAt selectStable U ι.sites)
      (PreBehaviour.image (·.mapRays ι.left.term) A)
      (PreBehaviour.image (·.mapRays ι.right.term) B)
      ((Φ.mapRays ι.left.term).disjointUnion (Ψ.mapRays ι.right.term)) :=
  Locations.pretensor_subset_tensorIn_universeAt hU ι.images_apart (fun _ => Or.inl)
    (fun _ => Or.inr) (fun _ ⟨Φ, hΦ, e⟩ => e ▸ ι.universeAt_left hinvL (hA Φ hΦ))
    (fun _ ⟨Ψ, hΨ, e⟩ => e ▸ ι.universeAt_right hinvR (hB Ψ hΨ)) _
    ⟨_, _, ⟨Φ, hΦ, rfl⟩, ⟨Ψ, hΨ, rfl⟩, rfl⟩

include hU hinvL hinvR in
/-- **Freshening is invisible to membership of the tensor in context.** For behaviours `A` at
`L₁` and `B` at `L₂` (relative to `𝒰_{L₁}` and `𝒰_{L₂}`) and members `Φ` of `𝒰_{L₁}` and `Ψ` of
`𝒰_{L₂}`, `ι₁Φ ⊎ ι₂Ψ` lies in the tensor of `ι₁A` and `ι₂B`, computed at the common sites, exactly
when `Φ` lies in `A` and `Ψ` in `B`. The converse direction uses a test of `A` alone, embedded by
the first map, as a test of the pre-tensor, and needs the base to split along a union with no link
across (`hsplit`); `Φ` and `Ψ` are taken in their own located universes, as their embeddings could
otherwise use sites of the other side. -/
theorem mem_tensorIn_iff
    (hsplit : ∀ X Y : RawConstellation signature, X.NoLinkAcross Y selectStable →
      U (X.disjointUnion Y) → U X ∧ U Y)
    (hA : PreBehaviour.IsBehaviourIn (stableLocations.UniverseAt selectStable U L₁)
      (stableLocations.OrthogonalAt selectStable U L₁) A)
    (hB : PreBehaviour.IsBehaviourIn (stableLocations.UniverseAt selectStable U L₂)
      (stableLocations.OrthogonalAt selectStable U L₂) B)
    {Φ Ψ : RawConstellation signature} (hΦ : stableLocations.UniverseAt selectStable U L₁ Φ)
    (hΨ : stableLocations.UniverseAt selectStable U L₂ Ψ) :
    PreBehaviour.tensorIn (stableLocations.UniverseAt selectStable U ι.sites)
        (stableLocations.OrthogonalAt selectStable U ι.sites)
        (PreBehaviour.image (·.mapRays ι.left.term) A)
        (PreBehaviour.image (·.mapRays ι.right.term) B)
        ((Φ.mapRays ι.left.term).disjointUnion (Ψ.mapRays ι.right.term)) ↔ A Φ ∧ B Ψ := by
  have hA' : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable U L₁ Φ :=
    fun _ h => PreBehaviour.lemma6_6_in hA h
  have hB' : ∀ Ψ, B Ψ → stableLocations.UniverseAt selectStable U L₂ Ψ :=
    fun _ h => PreBehaviour.lemma6_6_in hB h
  have hP := Locations.isPole_universeAt (Λ := stableLocations) hU ι.sites
  refine ⟨fun hΘ => ⟨?_, ?_⟩, fun ⟨a, b⟩ => ι.mem_tensorIn_of_mem hU hinvL hinvR hA' hB' a b⟩
  · rw [(PreBehaviour.isBehaviourIn_iff (Locations.isPole_universeAt hU L₁).symm A).mp hA]
    refine ⟨hΦ, fun T hT => ?_⟩
    have hTU : stableLocations.UniverseAt selectStable U L₁ T := hT.1
    have htest : PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U ι.sites)
        (stableLocations.OrthogonalAt selectStable U ι.sites)
        ((PreBehaviour.image (·.mapRays ι.left.term) A).pretensor
          (PreBehaviour.image (·.mapRays ι.right.term) B)) (T.mapRays ι.left.term) := by
      refine ⟨Locations.UniverseAt.mono (fun _ => Or.inl) (ι.universeAt_left hinvL hTU), ?_⟩
      rintro _ ⟨_, _, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, rfl⟩
      have hc := Locations.UniverseAt.disjointUnion hU ι.images_apart
        (ι.universeAt_left hinvL (hT.2 a ha)) (ι.universeAt_right hinvR (hB' b hb))
      rw [RawConstellation.mapRays_disjointUnion] at hc
      exact (hP.congr (swapRight _ _ _)).mpr hc
    have hc := (hP.congr (RawConstellation.disjointUnion_assoc _ _ _).symm).mp (hΘ.2 _ htest)
    rw [← RawConstellation.mapRays_disjointUnion] at hc
    have hloc : stableLocations.LocatedAt L₁ selectStable (T.disjointUnion Φ) :=
      Locations.LocatedAt.disjointUnion hTU.2 hΦ.2
    exact ⟨(hinvL _ (SitePrefixed.of_locatedAt hloc)).mp
      (hsplit _ _ (ι.noLinkAcross hloc hΨ.2) hc.1).1, hloc⟩
  · rw [(PreBehaviour.isBehaviourIn_iff (Locations.isPole_universeAt hU L₂).symm B).mp hB]
    refine ⟨hΨ, fun T hT => ?_⟩
    have hTU : stableLocations.UniverseAt selectStable U L₂ T := hT.1
    have htest : PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U ι.sites)
        (stableLocations.OrthogonalAt selectStable U ι.sites)
        ((PreBehaviour.image (·.mapRays ι.left.term) A).pretensor
          (PreBehaviour.image (·.mapRays ι.right.term) B)) (T.mapRays ι.right.term) := by
      refine ⟨Locations.UniverseAt.mono (fun _ => Or.inr) (ι.universeAt_right hinvR hTU), ?_⟩
      rintro _ ⟨_, _, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, rfl⟩
      have hc := Locations.UniverseAt.disjointUnion hU ι.images_apart
        (ι.universeAt_left hinvL (hA' a ha)) (ι.universeAt_right hinvR (hT.2 b hb))
      rw [RawConstellation.mapRays_disjointUnion] at hc
      exact (hP.congr (RawConstellation.disjointUnion_assoc _ _ _)).mpr hc
    have hc := (hP.congr (swapLeft _ _ _)).mp (hΘ.2 _ htest)
    rw [← RawConstellation.mapRays_disjointUnion] at hc
    have hloc : stableLocations.LocatedAt L₂ selectStable (T.disjointUnion Ψ) :=
      Locations.LocatedAt.disjointUnion hTU.2 hΨ.2
    exact ⟨(hinvR _ (SitePrefixed.of_locatedAt hloc)).mp
      (hsplit _ _ (ι.noLinkAcross hΦ.2 hloc) hc.1).2, hloc⟩

end Behaviours

end ScopedEmbedding

/-! ## The bases -/

section Bases

variable {μ : FullHeadRenaming signature} {X Y Z : RawConstellation signature}

/-- **Counting classes does not see a renaming of heads keeping the site colours**, on
site-prefixed constellations: the classes correspond (#205). -/
theorem normalisingClasses_mapRays_iff (hμ : KeepsSites μ) (h : SitePrefixed Z) :
    NormalisingClasses selectStable (Z.mapRays μ.term) ↔ NormalisingClasses selectStable Z :=
  ⟨(linkCorrespondence_term hμ h).symm.finiteClasses, (linkCorrespondence_term hμ h).finiteClasses⟩

/-- **Nor do the linear constellations** (#292). -/
theorem linearConstellations_mapRays_iff (hμ : KeepsSites μ) (h : SitePrefixed Z) :
    LinearConstellations selectStable (Z.mapRays μ.term) ↔ LinearConstellations selectStable Z := by
  have lc := linkCorrespondence_term hμ h
  exact ⟨fun ⟨⟨N, hN⟩, hone, hf⟩ => ⟨⟨N, SiteRelocation.supportBelow_mapRays_iff.mp hN⟩,
      lc.symm.atMostOnePartner hone, lc.symm.finiteClasses hf⟩,
    fun ⟨⟨N, hN⟩, hone, hf⟩ => ⟨⟨N, SiteRelocation.supportBelow_mapRays hN⟩,
      lc.atMostOnePartner hone, lc.finiteClasses hf⟩⟩

/-- **A union with no link across with finitely many classes has sides with finitely many.** -/
theorem normalisingClasses_split (h : X.NoLinkAcross Y selectStable)
    (hXY : NormalisingClasses selectStable (X.disjointUnion Y)) :
    NormalisingClasses selectStable X ∧ NormalisingClasses selectStable Y :=
  (finiteClasses_disjointUnion_iff h).mp hXY

end Bases

namespace ScopedEmbedding

variable {L₁ L₂ : StableSite → Prop} (ι : ScopedEmbedding L₁ L₂) {A B : PreBehaviour signature}

/-- **Membership of the tensor in context, counting classes**: for behaviours `A` at `L₁` and `B`
at `L₂` of the located universes counting classes (#290), and members `Φ` of `𝒰_{L₁}` and `Ψ` of
`𝒰_{L₂}`, `ι₁Φ ⊎ ι₂Ψ` lies in the tensor of `ι₁A` and `ι₂B` at the common sites exactly when
`Φ ∈ A` and `Ψ ∈ B`. -/
theorem mem_tensorIn_normalisingClassesAt_iff
    (hA : PreBehaviour.IsBehaviourIn (stableLocations.NormalisingClassesAt selectStable L₁)
      (stableLocations.OrthogonalFinClassesAt selectStable L₁) A)
    (hB : PreBehaviour.IsBehaviourIn (stableLocations.NormalisingClassesAt selectStable L₂)
      (stableLocations.OrthogonalFinClassesAt selectStable L₂) B)
    {Φ Ψ : RawConstellation signature} (hΦ : stableLocations.NormalisingClassesAt selectStable L₁ Φ)
    (hΨ : stableLocations.NormalisingClassesAt selectStable L₂ Ψ) :
    PreBehaviour.tensorIn (stableLocations.NormalisingClassesAt selectStable ι.sites)
        (stableLocations.OrthogonalFinClassesAt selectStable ι.sites)
        (PreBehaviour.image (·.mapRays ι.left.term) A)
        (PreBehaviour.image (·.mapRays ι.right.term) B)
        ((Φ.mapRays ι.left.term).disjointUnion (Ψ.mapRays ι.right.term)) ↔ A Φ ∧ B Ψ :=
  ι.mem_tensorIn_iff (baseUniverse_normalisingClasses selectStable)
    (fun _ h => normalisingClasses_mapRays_iff ι.keepsSites_left h)
    (fun _ h => normalisingClasses_mapRays_iff ι.keepsSites_right h)
    (fun _ _ h hXY => normalisingClasses_split h hXY) hA hB hΦ hΨ

/-- **In the linear located universes** (#292), the embedded pair of members lies in the tensor
at the common sites. The converse is not proved here: it would need the linear constellations to
split along a union with no link across. -/
theorem mem_tensorIn_linearAt_of_mem
    (hA : ∀ Φ, A Φ → stableLocations.LinearAt selectStable L₁ Φ)
    (hB : ∀ Ψ, B Ψ → stableLocations.LinearAt selectStable L₂ Ψ) {Φ Ψ : RawConstellation signature}
    (hΦ : A Φ) (hΨ : B Ψ) :
    PreBehaviour.tensorIn (stableLocations.LinearAt selectStable ι.sites)
      (stableLocations.OrthogonalLinearAt selectStable ι.sites)
      (PreBehaviour.image (·.mapRays ι.left.term) A)
      (PreBehaviour.image (·.mapRays ι.right.term) B)
      ((Φ.mapRays ι.left.term).disjointUnion (Ψ.mapRays ι.right.term)) :=
  ι.mem_tensorIn_of_mem (baseUniverse_linearConstellations selectStable)
    (fun _ h => linearConstellations_mapRays_iff ι.keepsSites_left h)
    (fun _ h => linearConstellations_mapRays_iff ι.keepsSites_right h) hA hB hΦ hΨ

end ScopedEmbedding

/-! ## MIX at disjoint sites -/

section Mix

variable {U : PreBehaviour signature} (hU : PreBehaviour.BaseUniverse selectStable U)
  {L₁ L₂ L : StableSite → Prop} (hL : ∀ ℓ, L₁ ℓ → ¬ L₂ ℓ) (h₁ : ∀ ℓ, L₁ ℓ → L ℓ)
  (h₂ : ∀ ℓ, L₂ ℓ → L ℓ) {A B : PreBehaviour signature}
include hU hL h₁ h₂

/-- **The par with local orthogonals**: `(A^⊥ ⊗ B^⊥)^⊥` computed in `𝒰_L`, with `A^⊥` taken in
`𝒰_{L₁}` and `B^⊥` in `𝒰_{L₂}`. ES2022 Def 5.18 defines `A ⅋ B` for disjoint behaviours, and its
tensor (Def 5.16) asks that `A^⊥` and `B^⊥` be disjoint; orthogonals taken in `𝒰_{L₁}` and
`𝒰_{L₂}` are, by their locations. -/
def localParAt (U : PreBehaviour signature) (L₁ L₂ L : StableSite → Prop)
    (A B : PreBehaviour signature) : PreBehaviour signature :=
  PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U L)
    (stableLocations.OrthogonalAt selectStable U L)
    (PreBehaviour.tensorIn (stableLocations.UniverseAt selectStable U L)
      (stableLocations.OrthogonalAt selectStable U L)
      (PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U L₁)
        (stableLocations.OrthogonalAt selectStable U L₁) A)
      (PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U L₂)
        (stableLocations.OrthogonalAt selectStable U L₂) B))

omit hU hL h₁ h₂ in
/-- **MIX at disjoint sites, with local orthogonals: `A ⊗ B ⊆ A ⅋ B`**, the tensor and the par
computed in `𝒰_L`, for any pre-behaviours `A` and `B` and any base. ES2022 Thm 6.7's MIX case
reduces to it. For `a ∈ A`, `b ∈ B`, `a' ∈ A^⊥` and `b' ∈ B^⊥`, `a ⊎ a'` lies in `𝒰_{L₁}` and
`b ⊎ b'` in `𝒰_{L₂}`, with no link across, so `(a ⊎ b) ⊎ (a' ⊎ b')` lies in `𝒰_L`: the pre-tensor
of the orthogonals is orthogonal to that of `A` and `B`, and the closures follow. The "crossed
interaction" the printed proof rules out cannot arise: a test of `A` is located at `L₁`. This is for
the local par, a different connective from `PreBehaviour.parIn`: it is not the source's MIX case. -/
theorem tensorIn_subset_localParAt (hU : PreBehaviour.BaseUniverse selectStable U)
    (hL : ∀ ℓ, L₁ ℓ → ¬ L₂ ℓ) (h₁ : ∀ ℓ, L₁ ℓ → L ℓ) (h₂ : ∀ ℓ, L₂ ℓ → L ℓ)
    (Θ : RawConstellation signature)
    (hΘ : PreBehaviour.tensorIn (stableLocations.UniverseAt selectStable U L)
      (stableLocations.OrthogonalAt selectStable U L) A B Θ) :
    localParAt U L₁ L₂ L A B Θ := by
  unfold localParAt
  rw [Locations.orthogonalIn_tensorIn_universeAt hU hL h₁ h₂ (fun _ h => h.1) (fun _ h => h.1)]
  refine ⟨hΘ.1, fun χ hχ => hΘ.2 χ ⟨Locations.pretensor_universeAt hU hL h₁ h₂ (fun _ h => h.1)
    (fun _ h => h.1) χ hχ, ?_⟩⟩
  obtain ⟨a', b', ha', hb', rfl⟩ := hχ
  rintro _ ⟨a, b, ha, hb, rfl⟩
  have hc := Locations.UniverseAt.mono (fun ℓ h => h.elim (h₁ ℓ) (h₂ ℓ))
    (Locations.UniverseAt.disjointUnion hU hL (ha'.2 a ha) (hb'.2 b hb))
  exact ((Locations.isPole_universeAt hU L).congr (ProofStructure.medial a b a' b')).mpr hc

/-- **With the orthogonals taken in `𝒰_L`, MIX would test a member against one test twice.** If
`A ⊗ B ⊆ A ⅋ B` with every orthogonal computed in `𝒰_L` (`PreBehaviour.parIn`), `∅ ∈ A`, `b ∈ B`, and
`b'` a test of `B` in `𝒰_L` located at `L₂` with `b' ⊎ b'` in `𝒰_L`, then `b'` is also a test of
`A`, `b' ⊎ b'` lies in `A^⊥ ⊗ B^⊥`, and `(b' ⊎ b') ⊎ (∅ ⊎ b)` must lie in `𝒰_L`. Then `A^⊥` and
`B^⊥` are not disjoint, as ES2022 Def 5.16 asks; in a linear universe a ray of `b` linked to `b'`
has two partners there (`not_atMostOnePartner_twice`). The failure comes from the linear universe's
condition of at most one partner, not from finiteness of classes. -/
theorem mix_parIn_tests_twice
    (hA : ∀ Φ, A Φ → stableLocations.UniverseAt selectStable U L₁ Φ)
    (hB : ∀ Ψ, B Ψ → stableLocations.UniverseAt selectStable U L₂ Ψ)
    (hA0 : A (emptyConstellation signature))
    (hmix : ∀ Θ, PreBehaviour.tensorIn (stableLocations.UniverseAt selectStable U L)
        (stableLocations.OrthogonalAt selectStable U L) A B Θ →
      PreBehaviour.parIn (stableLocations.UniverseAt selectStable U L)
        (stableLocations.OrthogonalAt selectStable U L) A B Θ)
    {b b' : RawConstellation signature} (hb : B b)
    (hb' : PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U L)
      (stableLocations.OrthogonalAt selectStable U L) B b')
    (hb'₂ : stableLocations.LocatedAt L₂ selectStable b')
    (hdouble : stableLocations.UniverseAt selectStable U L (b'.disjointUnion b')) :
    stableLocations.UniverseAt selectStable U L
      ((b'.disjointUnion b').disjointUnion ((emptyConstellation signature).disjointUnion b)) := by
  have hP := Locations.isPole_universeAt (Λ := stableLocations) hU L
  have hΘ := Locations.pretensor_subset_tensorIn_universeAt hU hL h₁ h₂ hA hB _
    ⟨_, _, hA0, hb, rfl⟩
  have hb'A : PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable U L)
      (stableLocations.OrthogonalAt selectStable U L) A b' :=
    ⟨hb'.1, fun a ha => Locations.UniverseAt.mono (fun ℓ h => h.elim (h₁ ℓ) (h₂ ℓ))
      (Locations.UniverseAt.disjointUnion hU hL (hA a ha) ⟨hb'.1.1, hb'₂⟩)⟩
  exact (hmix _ hΘ).2 _ (hP.mem_biorthogonalIn ⟨b', b', hb'A, hb', rfl⟩ hdouble)

end Mix

/-- **A member linked to a test has a ray with two partners against two copies of the test**:
`(b' ⊎ b') ⊎ (∅ ⊎ b)` is not linear when a ray of `b` is dual to a ray of `b'`. -/
theorem not_atMostOnePartner_twice {b b' : RawConstellation signature} {i j : Nat}
    (r : IndexedRay b i) (s : IndexedRay b' j) (hd : Dual selectStable r.value s.value) :
    ¬ ((b'.disjointUnion b').disjointUnion
      ((emptyConstellation signature).disjointUnion b)).AtMostOnePartner selectStable := by
  intro hone
  have er : ((b'.disjointUnion b').disjointUnion
      ((emptyConstellation signature).disjointUnion b)) (4 * i + 3) = b i := by
    rw [RawConstellation.disjointUnion_of_odd _ _ (show (4 * i + 3) % 2 = 1 by omega),
      show (4 * i + 3) / 2 = 2 * i + 1 by omega,
      RawConstellation.disjointUnion_of_odd _ _ (show (2 * i + 1) % 2 = 1 by omega),
      show (2 * i + 1) / 2 = i by omega]
  have e₁ : ((b'.disjointUnion b').disjointUnion
      ((emptyConstellation signature).disjointUnion b)) (4 * j) = b' j := by
    rw [RawConstellation.disjointUnion_of_even _ _ (show (4 * j) % 2 = 0 by omega),
      show 4 * j / 2 = 2 * j by omega,
      RawConstellation.disjointUnion_of_even _ _ (show (2 * j) % 2 = 0 by omega),
      show 2 * j / 2 = j by omega]
  have e₂ : ((b'.disjointUnion b').disjointUnion
      ((emptyConstellation signature).disjointUnion b)) (4 * j + 2) = b' j := by
    rw [RawConstellation.disjointUnion_of_even _ _ (show (4 * j + 2) % 2 = 0 by omega),
      show (4 * j + 2) / 2 = 2 * j + 1 by omega,
      RawConstellation.disjointUnion_of_odd _ _ (show (2 * j + 1) % 2 = 1 by omega),
      show (2 * j + 1) / 2 = j by omega]
  have := (hone (r.relabel er) (s.relabel e₁) (s.relabel e₂) hd hd).1
  omega

/-! ## Relation to #295's assembled stable pair -/

namespace ProofStructure

variable {n m : Nat} {p : ProofStructure n} {q : ProofStructure m}

/-- **The scoped embedding of two structures' sites**, #295's: `p`'s sites kept, `q`'s fully
shifted past `p`'s conclusions (`ScopedEmbedding.shiftPast`). `p`'s sites have indices below its
number of conclusions (`UsesSite.index_lt`). -/
noncomputable def scopedEmbedding (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hnamed : p.Named) (q : ProofStructure m) : ScopedEmbedding p.UsesSite q.UsesSite :=
  ScopedEmbedding.shiftPast p.conclusions.length fun _ h => h.index_lt hwf hcut hnamed

theorem scopedEmbedding_left (hwf : p.WellFormed = true) (hcut : p.cuts = []) (hnamed : p.Named)
    (Φ : RawConstellation signature) : Φ.mapRays (scopedEmbedding hwf hcut hnamed q).left.term = Φ :=
  FullHeadRenaming.mapRays_id Φ

theorem scopedEmbedding_right (hwf : p.WellFormed = true) (hcut : p.cuts = []) (hnamed : p.Named)
    (Ψ : RawConstellation signature) :
    Ψ.mapRays (scopedEmbedding hwf hcut hnamed q).right.term =
      SiteRelocation.fullShift p.conclusions.length Ψ :=
  (SiteRelocation.fullShift_eq _ Ψ).symm

section Assembled

variable (hwf : p.WellFormed = true) (hcut : p.cuts = []) (hnamed : p.Named)
  (hwf' : q.WellFormed = true) (hcut' : q.cuts = []) (hnamed' : q.Named)
  {cp cq : List Bool} {Φ Ψ Φ' Ψ' Χ Ω Χ' Ω' Θ Θ' : RawConstellation signature}
  (hΦ : p.test? cp = some Φ) (hΨ : p.testVehicle? = some Ψ)
  (hΦ' : p.stableTest? cp = some Φ') (hΨ' : p.stableVehicle? = some Ψ')
  (hΧ : q.test? cq = some Χ) (hΩ : q.testVehicle? = some Ω)
  (hΧ' : q.stableTest? cq = some Χ') (hΩ' : q.stableVehicle? = some Ω')
  (hΘ : (p.juxtapose q).stableTest? (cp ++ cq) = some Θ)
  (hΘ' : (p.juxtapose q).stableVehicle? = some Θ')
include hwf hcut hnamed hwf' hnamed' hΦ' hΨ' hΧ' hΩ' hΘ hΘ'

/-- **#295's assembled stable pair is the scoped embedding of the two sides**: up to presentation,
the assembled test is `p`'s stable test beside `q`'s embedded by the second map, and likewise the
vehicle, with `ι₁` the identity and `ι₂` the full shift past `p`'s conclusions. -/
theorem assembled_scoped :
    Θ.PresentationEquivalent ((Φ'.mapRays (scopedEmbedding hwf hcut hnamed q).left.term).disjointUnion
        (Χ'.mapRays (scopedEmbedding hwf hcut hnamed q).right.term)) ∧
      Θ'.PresentationEquivalent ((Ψ'.mapRays (scopedEmbedding hwf hcut hnamed q).left.term).disjointUnion
        (Ω'.mapRays (scopedEmbedding hwf hcut hnamed q).right.term)) := by
  rw [scopedEmbedding_left, scopedEmbedding_left, scopedEmbedding_right, scopedEmbedding_right]
  obtain ⟨e₁, e₂, -⟩ := assembled_presentationEquivalent hwf hcut hnamed hwf' hnamed'
    hΦ' hΨ' hΧ' hΩ' hΘ hΘ'
  exact ⟨e₁, e₂⟩

include hcut' hΦ hΨ hΧ hΩ

/-- **So the contextual law applies to juxtaposed proofs: the assembled pair is `⊥^fin` counting
classes exactly when both sides' stable pairs are** (`ScopedEmbedding.orthogonalFinClasses_iff`).
#295 gave the entries of the assembled pair; this is the observation `⊥^fin`, counting classes,
split into the two scopes. -/
theorem assembled_orthogonalFinClasses_iff :
    OrthogonalFinClasses selectStable Θ Θ' ↔
      OrthogonalFinClasses selectStable Φ' Ψ' ∧ OrthogonalFinClasses selectStable Χ' Ω' := by
  obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := assembled_scoped hwf hcut hnamed hwf' hnamed' hΦ' hΨ' hΧ' hΩ' hΘ hΘ'
  have h := (scopedEmbedding hwf hcut hnamed q).orthogonalFinClasses_iff
    (stable_linearPair hwf hcut hnamed hΦ hΨ hΦ' hΨ').located
    (stable_linearPair hwf' hcut' hnamed' hΧ hΩ hΧ' hΩ').located
  exact ⟨fun hc => h.mp (RawConstellation.FiniteClasses.of_presentationEquiv (e₁.disjointUnion e₂) hc),
    fun hc => RawConstellation.FiniteClasses.of_presentationEquiv (e₁.disjointUnion e₂).symm
      (h.mpr hc)⟩

/-- **And `⊥^1` counting classes**: the assembled pair has one class exactly when one side has one
and the other none. Two stable pairs each with a class give an assembled pair with two classes,
not one: the entries of a union are alternatives. -/
theorem assembled_orthogonalOneClasses_iff :
    OrthogonalOneClasses selectStable Θ Θ' ↔
      (OrthogonalOneClasses selectStable Φ' Ψ' ∧ (Χ'.disjointUnion Ω').NoClass selectStable) ∨
        ((Φ'.disjointUnion Ψ').NoClass selectStable ∧ OrthogonalOneClasses selectStable Χ' Ω') := by
  obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := assembled_scoped hwf hcut hnamed hwf' hnamed' hΦ' hΨ' hΧ' hΩ' hΘ hΘ'
  have h := (scopedEmbedding hwf hcut hnamed q).orthogonalOneClasses_iff
    (stable_linearPair hwf hcut hnamed hΦ hΨ hΦ' hΨ').located
    (stable_linearPair hwf' hcut' hnamed' hΧ hΩ hΧ' hΩ').located
  exact ⟨fun hc => h.mp (RawConstellation.SingleClass.of_presentationEquiv (e₁.disjointUnion e₂) hc),
    fun hc => RawConstellation.SingleClass.of_presentationEquiv (e₁.disjointUnion e₂).symm
      (h.mpr hc)⟩

end Assembled

end ProofStructure

end TranscendentalSyntax.MLL
