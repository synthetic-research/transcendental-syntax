import Calibration.ParDisjointnessExamples
import TranscendentalSyntax.IndexedAssociativity

/-!
# A base in which the indexed tensor is not associative

A calibration for #58's C3 gate set by #299's review (section 2): whether `IndexedBehaviours`'
hypothesis `hAB` of `tensorAt_assoc` follows from the axioms of a base
(`PreBehaviour.BaseUniverse`, whose located universes are poles, `Locations.isPole_universeAt`).
It does not. In the stable sites, with three single sites `K₁ = {c₁}`, `K₂ = {c₂}`, `K₃ = {c₃}`:

- **The base** (`V`, `hV`): the constellations with no *bad* configuration (`Bad`): a star with a
  linked ray at `c₁` and a linked ray at `c₂`, the star of whose `c₁` partner has a linked ray at
  `c₃`. It does not see presentations (`Bad.transport`), holds `∅` (`not_bad_empty`), and holds
  the union of two members with no link across, since the three links of a bad configuration
  stay on one side (`Bad.side`). So it is a base, and every `𝒰_L` over it is a pole.
- **The behaviours** (`A₁`, `A₂`, `A₃`): `{∅}^⊥` at `K₁`, `K₂` and `K₃`, as indexed behaviours
  (`indexedA₁`, `indexedA₂`, `indexedA₃`), at pairwise apart sites (`apart₁₂`, `apart₂₃`,
  `apart₁₃`).
- **`hAB` fails** (`not_hAB`): `x = [−c₁(X), −c₂(X)]` lies in `A₁ ⊗ A₂`, closed at `K₁ ∪ K₂`
  (`x_mem_tensor`), since no constellation located at `K₁ ∪ K₂` is bad. But
  `τ = [+c₁(X), +c₃(X)] + [−c₃(X)] + [+c₂(X)]` is a test of `A₁ ⊙ A₂` at `K₁ ∪ K₂ ∪ K₃`
  (`τ_test`), as no star of `τ`, nor of a member of `A₁` or `A₂`, has rays at both `c₁` and `c₂`
  (`Mixed`), and `τ ⊎ x` is bad (`bad_τ`): `x`'s star is linked at `c₁` to `τ`'s first star, whose
  `c₃` ray is linked to `τ`'s second, and at `c₂` to its third.
- **Associativity fails** (`not_assoc`, `indexed_not_assoc`): `x ⊎ ∅` lies in `(A₁ ⊗ A₂) ⊗ A₃` and
  not in `A₁ ⊗ (A₂ ⊗ A₃)`, against which `τ` is a test as well. So the indexed connectives over a
  base need not be associative, even at pairwise apart sites.
- **Foreign sites are not eliminable** (`not_sitesEliminable`, `not_foreignSitesEliminable`):
  `IndexedAssociativity.tensorAt_subset_closure` would give `hAB`.
- **The neutral object at no site is not `{∅}`** (`unitAt_ne_one`), counting classes: the one
  star `[X]`, with an uncoloured ray, lies in `𝒰_∅`. ES2022 Def 5.25 defines `1 := {∅}`; trying to
  reconstruct it as the biorthogonal closure of `{∅}` in the empty-site universe
  (`IndexedAssociativity.oneAt_none`) does not give `{∅}`: a source-correspondence gap.

**What is not claimed.** `V` is not a base the library uses: it is not the normalising
constellations, counting classes or on sets of entries, and whether `hAB` holds for those is
not decided here. The result says only that the axioms of a base, and the pole property of its
located universes, do not give associativity: a proof for the normalising base must use more of
execution. Nothing here is an instance of, or refutes, a printed result: ES2022 Prop 5.17(2) is
stated for its own orthogonality, with Def 5.14's disjointness (Def 3.15, not formalised), and
the indexed connectives are a reconstruction (#58's evidence label 6). Scope: the library's
ray-injective reconstruction, which ES2022 Def 2.16 does not ask for; `unitAt_ne_one` is counting
classes.
-/

namespace TranscendentalSyntax.MLL.IndexedAssociativityExamples

open SourceStellar
open ParDisjointnessExamples (Spec rayOf con exists_ray locatedAt c₁ c₂ c₃ dual_rayOf_iff
  single_finiteClasses)

/-! ## The base -/

/-- **A bad configuration**: a star with a linked ray at `c₁` (`d₁`) and a linked ray at `c₂`
(`d₂`), the star of whose `c₁` partner has a linked ray at `c₃` (`d₃`). -/
def Bad (Φ : RawConstellation signature) : Prop :=
  ∃ d₁ d₂ d₃ : DependencyEdge Φ selectStable,
    d₂.source = d₁.source ∧ d₃.source = d₁.target ∧
    stableLocations.At c₁ d₁.left.value ∧ stableLocations.At c₂ d₂.left.value ∧
    stableLocations.At c₃ d₃.left.value

/-- **The base**: the constellations with no bad configuration. -/
def V : PreBehaviour signature := fun Φ => ¬ Bad Φ

/-- **A bad configuration does not depend on the presentation**: the edges are transported, and
the rays renamed. -/
theorem Bad.transport {Φ Φ' : RawConstellation signature} (e : Φ.PresentationEquiv Φ') :
    Bad Φ → Bad Φ' := by
  rintro ⟨d₁, d₂, d₃, h₂, h₃, a₁, a₂, a₃⟩
  refine ⟨e.edge d₁, e.edge d₂, e.edge d₃, ?_, ?_, ?_, ?_, ?_⟩
  · show (e.occurrence.forward d₂.left.occurrence).val =
      (e.occurrence.forward d₁.left.occurrence).val
    rw [show d₂.left.occurrence = d₁.left.occurrence from Subtype.ext h₂]
  · show (e.occurrence.forward d₃.left.occurrence).val =
      (e.occurrence.forward d₁.right.occurrence).val
    rw [show d₃.left.occurrence = d₁.right.occurrence from Subtype.ext h₃]
  · show stableLocations.At c₁ (e.ray d₁.left).value
    rw [e.ray_value]
    exact a₁.rename _
  · show stableLocations.At c₂ (e.ray d₂.left).value
    rw [e.ray_value]
    exact a₂.rename _
  · show stableLocations.At c₃ (e.ray d₃.left).value
    rw [e.ray_value]
    exact a₃.rename _

/-- **A bad configuration of a union with no link across lies on one side**: its three links keep
the parity of their ends. -/
theorem Bad.side {X Y : RawConstellation signature} (h : X.NoLinkAcross Y selectStable) :
    Bad (X.disjointUnion Y) → Bad X ∨ Bad Y := by
  rintro ⟨d₁, d₂, d₃, h₂, h₃, a₁, a₂, a₃⟩
  have p₁ := h.parity d₁
  have p₂ := h.parity d₂
  have p₃ := h.parity d₃
  rcases Nat.mod_two_eq_zero_or_one d₁.source with hs | hs
  · refine Or.inl ⟨d₁.relabel (· / 2) (RawConstellation.disjointUnion_of_even X Y hs).symm
        (RawConstellation.disjointUnion_of_even X Y (by omega)).symm,
      d₂.relabel (· / 2) (RawConstellation.disjointUnion_of_even X Y (by omega)).symm
        (RawConstellation.disjointUnion_of_even X Y (by omega)).symm,
      d₃.relabel (· / 2) (RawConstellation.disjointUnion_of_even X Y (by omega)).symm
        (RawConstellation.disjointUnion_of_even X Y (by omega)).symm,
      congrArg (· / 2) h₂, congrArg (· / 2) h₃, a₁, a₂, a₃⟩
  · refine Or.inr ⟨d₁.relabel (· / 2) (RawConstellation.disjointUnion_of_odd X Y hs).symm
        (RawConstellation.disjointUnion_of_odd X Y (by omega)).symm,
      d₂.relabel (· / 2) (RawConstellation.disjointUnion_of_odd X Y (by omega)).symm
        (RawConstellation.disjointUnion_of_odd X Y (by omega)).symm,
      d₃.relabel (· / 2) (RawConstellation.disjointUnion_of_odd X Y (by omega)).symm
        (RawConstellation.disjointUnion_of_odd X Y (by omega)).symm,
      congrArg (· / 2) h₂, congrArg (· / 2) h₃, a₁, a₂, a₃⟩

/-- **The empty constellation is not bad**: it has no ray. -/
theorem not_bad_empty : ¬ Bad (emptyConstellation signature) := by
  rintro ⟨d₁, -⟩
  have h := d₁.left.found
  simp [emptyConstellation] at h

/-- **`V` is a base.** -/
theorem hV : PreBehaviour.BaseUniverse selectStable V where
  congr e := ⟨fun h hb => h (Bad.transport e.symm hb), fun h hb => h (Bad.transport e hb)⟩
  empty := not_bad_empty
  disjointUnion h hX hY hb := (Bad.side h hb).elim hX hY

/-- **A constellation located away from `c₃` is not bad**: the ray of `d₃` would be at `c₃`. -/
theorem not_bad_of_located {L : StableSite → Prop} {Φ : RawConstellation signature}
    (hΦ : stableLocations.LocatedAt L selectStable Φ) (hL : ¬ L c₃) : ¬ Bad Φ := by
  rintro ⟨-, -, d₃, -, -, -, -, a₃⟩
  obtain ⟨ℓ, hℓ, h⟩ := hΦ d₃.left d₃.dual.1
  exact hL (by rw [at_unique d₃.dual.1 a₃ h]; exact hℓ)

/-! ## Stars with rays at both `c₁` and `c₂` -/

/-- **A mixed star**: one with a ray of a site colour at `c₁` and one at `c₂`. -/
def Mixed (Φ : RawConstellation signature) : Prop :=
  ∃ (i j : Nat) (r : IndexedRay Φ i) (r' : IndexedRay Φ j), i = j ∧
    HasSelectedColour selectStable r.value ∧ HasSelectedColour selectStable r'.value ∧
    stableLocations.At c₁ r.value ∧ stableLocations.At c₂ r'.value

/-- **A bad configuration has a mixed star.** -/
theorem Bad.mixed {Φ : RawConstellation signature} : Bad Φ → Mixed Φ := by
  rintro ⟨d₁, d₂, -, h₂, -, a₁, a₂, -⟩
  exact ⟨_, _, d₁.left, d₂.left, h₂.symm, d₁.dual.1, d₂.dual.1, a₁, a₂⟩

/-- **A mixed star of a union is one of a side.** -/
theorem Mixed.side {X Y : RawConstellation signature} :
    Mixed (X.disjointUnion Y) → Mixed X ∨ Mixed Y := by
  rintro ⟨i, _, r, r', rfl, s, s', a, a'⟩
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · exact Or.inl ⟨_, _, r.relabel (RawConstellation.disjointUnion_of_even X Y hi).symm,
      r'.relabel (RawConstellation.disjointUnion_of_even X Y hi).symm, rfl, s, s', a, a'⟩
  · exact Or.inr ⟨_, _, r.relabel (RawConstellation.disjointUnion_of_odd X Y hi).symm,
      r'.relabel (RawConstellation.disjointUnion_of_odd X Y hi).symm, rfl, s, s', a, a'⟩

/-- **A constellation located away from `c₁` or from `c₂` has no mixed star.** -/
theorem not_mixed_of_located {L : StableSite → Prop} {Φ : RawConstellation signature}
    (hΦ : stableLocations.LocatedAt L selectStable Φ) (hL : ¬ L c₁ ∨ ¬ L c₂) : ¬ Mixed Φ := by
  rintro ⟨i, j, r, r', -, s, s', a, a'⟩
  obtain ⟨ℓ, hℓ, h⟩ := hΦ r s
  obtain ⟨ℓ', hℓ', h'⟩ := hΦ r' s'
  rcases hL with hL | hL
  · exact hL (by rw [at_unique s a h]; exact hℓ)
  · exact hL (by rw [at_unique s' a' h']; exact hℓ')

/-! ## The sites and the behaviours -/

/-- The site `c₁`. -/
abbrev K₁ : StableSite → Prop := fun ℓ => ℓ = c₁
/-- The site `c₂`. -/
abbrev K₂ : StableSite → Prop := fun ℓ => ℓ = c₂
/-- The site `c₃`. -/
abbrev K₃ : StableSite → Prop := fun ℓ => ℓ = c₃
/-- All three. -/
abbrev K : StableSite → Prop := sitesUnion K₁ (sitesUnion K₂ K₃)

theorem apart₁₂ : Apart K₁ K₂ := by intro ℓ h₁ h₂; subst h₁; exact absurd h₂ (by decide)
theorem apart₂₃ : Apart K₂ K₃ := by intro ℓ h₁ h₂; subst h₁; exact absurd h₂ (by decide)
theorem apart₁₃ : Apart K₁ K₃ := by intro ℓ h₁ h₂; subst h₁; exact absurd h₂ (by decide)

/-- `{∅}`. -/
abbrev empty : PreBehaviour signature := fun Ψ => Ψ = emptyConstellation signature

theorem empty_universeAt (L : StableSite → Prop) :
    ∀ Ψ, empty Ψ → stableLocations.UniverseAt selectStable V L Ψ :=
  fun _ e => e ▸ ⟨hV.empty, Locations.locatedAt_empty⟩

/-- **`A₁ = {∅}^⊥` at `K₁`.** -/
def A₁ : PreBehaviour signature := negAt V K₁ empty
/-- **`A₂ = {∅}^⊥` at `K₂`.** -/
def A₂ : PreBehaviour signature := negAt V K₂ empty
/-- **`A₃ = {∅}^⊥` at `K₃`.** -/
def A₃ : PreBehaviour signature := negAt V K₃ empty

theorem isBehaviourAt₁ : IsBehaviourAt V K₁ A₁ := isBehaviourAt_negAt (empty_universeAt _)
theorem isBehaviourAt₂ : IsBehaviourAt V K₂ A₂ := isBehaviourAt_negAt (empty_universeAt _)
theorem isBehaviourAt₃ : IsBehaviourAt V K₃ A₃ := isBehaviourAt_negAt (empty_universeAt _)

/-- `A₁` as an indexed behaviour. -/
def indexedA₁ : IndexedBehaviour V := ⟨K₁, A₁, isBehaviourAt₁⟩
/-- `A₂` as an indexed behaviour. -/
def indexedA₂ : IndexedBehaviour V := ⟨K₂, A₂, isBehaviourAt₂⟩
/-- `A₃` as an indexed behaviour. -/
def indexedA₃ : IndexedBehaviour V := ⟨K₃, A₃, isBehaviourAt₃⟩

/-! ## The member and the test -/

/-- `x = [−c₁(X), −c₂(X)]`. -/
def sx : List Spec := [some (false, c₁), some (false, c₂)]
/-- `[+c₁(X), +c₃(X)]`. -/
def st₁ : List Spec := [some (true, c₁), some (true, c₃)]
/-- `[−c₃(X)]`. -/
def st₂ : List Spec := [some (false, c₃)]
/-- `[+c₂(X)]`. -/
def st₃ : List Spec := [some (true, c₂)]

/-- **The member** `x = [−c₁(X), −c₂(X)]`. -/
abbrev x : RawConstellation signature := con [sx]

/-- **The test** `τ = [+c₁(X), +c₃(X)] + [−c₃(X)] + [+c₂(X)]`. -/
abbrev τ : RawConstellation signature := (con [st₁]).disjointUnion (con [st₂, st₃])

theorem x_located : stableLocations.LocatedAt (sitesUnion K₁ K₂) selectStable x :=
  locatedAt (by decide)

theorem τ_located : stableLocations.LocatedAt K selectStable τ :=
  Locations.LocatedAt.disjointUnion (locatedAt (by decide)) (locatedAt (by decide))

/-- **`τ` has no mixed star**: its first star is away from `c₂`, the other two from `c₁`. -/
theorem τ_not_mixed : ¬ Mixed τ := fun h =>
  (Mixed.side h).elim
    (not_mixed_of_located (L := fun ℓ => ℓ = c₁ ∨ ℓ = c₃) (locatedAt (by decide))
      (Or.inr (by decide)))
    (not_mixed_of_located (L := fun ℓ => ℓ = c₂ ∨ ℓ = c₃) (locatedAt (by decide))
      (Or.inl (by decide)))

/-- **`τ ⊎ Ψ` is bad when `Ψ`'s first star is `x`'s**: `x`'s star is linked at `c₁` to `τ`'s
first star, whose `c₃` ray is linked to `τ`'s second, and at `c₂` to `τ`'s third. -/
theorem bad_τ {Ψ : RawConstellation signature} (hΨ : Ψ 0 = x 0) : Bad (τ.disjointUnion Ψ) := by
  obtain ⟨rx₁, -, ex₁⟩ := exists_ray (ls := [sx]) (j := 0) (q := 0) rfl
  obtain ⟨rx₂, -, ex₂⟩ := exists_ray (ls := [sx]) (j := 0) (q := 1) rfl
  obtain ⟨r₁₁, -, e₁₁⟩ := exists_ray (ls := [st₁]) (j := 0) (q := 0) rfl
  obtain ⟨r₁₃, -, e₁₃⟩ := exists_ray (ls := [st₁]) (j := 0) (q := 1) rfl
  obtain ⟨r₂, -, e₂⟩ := exists_ray (ls := [st₂, st₃]) (j := 0) (q := 0) rfl
  obtain ⟨r₃, -, e₃⟩ := exists_ray (ls := [st₂, st₃]) (j := 1) (q := 0) rfl
  have i₁ : (τ.disjointUnion Ψ) 1 = x 0 :=
    (RawConstellation.disjointUnion_of_odd τ Ψ (by decide)).trans hΨ
  have i₀ : (τ.disjointUnion Ψ) 0 = con [st₁] 0 := rfl
  have i₂ : (τ.disjointUnion Ψ) 2 = con [st₂, st₃] 0 := rfl
  have i₆ : (τ.disjointUnion Ψ) 6 = con [st₂, st₃] 1 := rfl
  refine ⟨⟨1, 0, rx₁.relabel i₁, r₁₁.relabel i₀, ?_⟩, ⟨1, 6, rx₂.relabel i₁, r₃.relabel i₆, ?_⟩,
    ⟨0, 2, r₁₃.relabel i₀, r₂.relabel i₂, ?_⟩, rfl, rfl, ?_, ?_, ?_⟩
  · show Dual selectStable rx₁.value r₁₁.value
    rw [ex₁, e₁₁]
    exact dual_rayOf_iff.mpr (by decide)
  · show Dual selectStable rx₂.value r₃.value
    rw [ex₂, e₃]
    exact dual_rayOf_iff.mpr (by decide)
  · show Dual selectStable r₁₃.value r₂.value
    rw [e₁₃, e₂]
    exact dual_rayOf_iff.mpr (by decide)
  · show stableLocations.At c₁ rx₁.value
    rw [ex₁]
    exact stableRay_at _ _
  · show stableLocations.At c₂ rx₂.value
    rw [ex₂]
    exact stableRay_at _ _
  · show stableLocations.At c₃ r₁₃.value
    rw [e₁₃]
    exact stableRay_at _ _

/-! ## `hAB` fails -/

/-- **`x` lies in `A₁ ⊗ A₂`**, closed at `K₁ ∪ K₂`: nothing located there is bad. -/
theorem x_mem_tensor : tensorAt V K₁ K₂ A₁ A₂ x :=
  ⟨⟨not_bad_of_located x_located (by decide), x_located⟩, fun σ hσ =>
    have hl : stableLocations.LocatedAt (sitesUnion K₁ K₂) selectStable (σ.disjointUnion x) :=
      Locations.LocatedAt.disjointUnion hσ.1.2 x_located
    ⟨not_bad_of_located hl (by decide), hl⟩⟩

/-- **`τ` is a test, at `K`, of any pre-behaviour whose members have no mixed star and are
located at `K`.** -/
theorem τ_test {P : PreBehaviour signature} (hP : ∀ Φ, P Φ → ¬ Mixed Φ)
    (hK : ∀ Φ, P Φ → stableLocations.LocatedAt K selectStable Φ) : negAt V K P τ :=
  ⟨⟨fun hb => τ_not_mixed hb.mixed, τ_located⟩, fun Φ hΦ =>
    ⟨fun hb => (Mixed.side hb.mixed).elim (hP Φ hΦ) τ_not_mixed,
      Locations.LocatedAt.disjointUnion (hK Φ hΦ) τ_located⟩⟩

/-- **A pre-tensor of members located away from `c₂` and away from `c₁` has no mixed star.** -/
theorem pretensor_not_mixed {L₁ L₂ : StableSite → Prop} {P Q : PreBehaviour signature}
    (hP : ∀ Φ, P Φ → stableLocations.UniverseAt selectStable V L₁ Φ)
    (hQ : ∀ Φ, Q Φ → stableLocations.UniverseAt selectStable V L₂ Φ) (h₁ : ¬ L₁ c₂)
    (h₂ : ¬ L₂ c₁) : ∀ Φ, P.pretensor Q Φ → ¬ Mixed Φ := by
  rintro _ ⟨a, b, ha, hb, rfl⟩ hm
  exact (Mixed.side hm).elim (not_mixed_of_located (hP a ha).2 (Or.inr h₁))
    (not_mixed_of_located (hQ b hb).2 (Or.inl h₂))

/-- **`hAB` fails**: `x` is in `A₁ ⊗ A₂`, closed at `K₁ ∪ K₂`, and not in the closure of
`A₁ ⊙ A₂` at `K₁ ∪ K₂ ∪ K₃`, where `τ` is a test of `A₁ ⊙ A₂` that `x` fails. -/
theorem not_hAB :
    ¬ ∀ Φ, tensorAt V K₁ K₂ A₁ A₂ Φ → negAt V K (negAt V K (A₁.pretensor A₂)) Φ := fun h =>
  ((h x x_mem_tensor).2 τ (τ_test
    (pretensor_not_mixed isBehaviourAt₁.subset isBehaviourAt₂.subset (by decide) (by decide))
    fun _ hΦ => (Locations.pretensor_universeAt hV apart₁₂ (fun _ => Or.inl)
      (fun _ h => Or.inr (Or.inl h)) isBehaviourAt₁.subset isBehaviourAt₂.subset _ hΦ).2)).1
    (bad_τ rfl)

/-! ## Associativity fails -/

/-- **`x ⊎ ∅` lies in `(A₁ ⊗ A₂) ⊗ A₃`**: `x` in `A₁ ⊗ A₂`, `∅` in `A₃`. -/
theorem mem_right :
    tensorAt V (sitesUnion K₁ K₂) K₃ (tensorAt V K₁ K₂ A₁ A₂) A₃
      (x.disjointUnion (emptyConstellation signature)) :=
  Locations.pretensor_subset_tensorIn_universeAt hV
    (fun ℓ h h₃ => h.elim (fun h₁ => apart₁₃ ℓ h₁ h₃) fun h₂ => apart₂₃ ℓ h₂ h₃)
    (fun _ => Or.inl) (fun _ => Or.inr) (fun _ h => h.1) isBehaviourAt₃.subset _
    ⟨x, _, x_mem_tensor, PreBehaviour.empty_mem_of_isBehaviourIn
      (Locations.isPole_universeAt hV K₃).hasEmptyTest isBehaviourAt₃, rfl⟩

/-- **`x ⊎ ∅` is not in `A₁ ⊗ (A₂ ⊗ A₃)`**: `τ` is a test of `A₁ ⊙ (A₂ ⊗ A₃)`, as `A₂ ⊗ A₃` is
located at `K₂ ∪ K₃`, away from `c₁`. -/
theorem not_mem_left :
    ¬ tensorAt V K₁ (sitesUnion K₂ K₃) A₁ (tensorAt V K₂ K₃ A₂ A₃)
      (x.disjointUnion (emptyConstellation signature)) := fun h =>
  (h.2 τ (τ_test
    (pretensor_not_mixed isBehaviourAt₁.subset (fun _ h => h.1) (by decide) (by decide))
    fun _ hΦ => (Locations.pretensor_universeAt hV
      (fun ℓ h₁ h => h.elim (apart₁₂ ℓ h₁) (apart₁₃ ℓ h₁)) (fun _ => Or.inl) (fun _ => Or.inr)
      isBehaviourAt₁.subset (fun _ h => h.1) _ hΦ).2)).1
    (bad_τ (RawConstellation.disjointUnion_of_even x _ (by decide)))

/-- **The indexed tensor over `V` is not associative**, at pairwise apart sites. -/
theorem not_assoc :
    tensorAt V K₁ (sitesUnion K₂ K₃) A₁ (tensorAt V K₂ K₃ A₂ A₃) ≠
      tensorAt V (sitesUnion K₁ K₂) K₃ (tensorAt V K₁ K₂ A₁ A₂) A₃ := fun e =>
  not_mem_left (e ▸ mem_right)

/-- **As indexed behaviours.** -/
theorem indexed_not_assoc :
    indexedA₁.tensor (indexedA₂.tensor indexedA₃ apart₂₃)
        (fun ℓ h₁ h => h.elim (apart₁₂ ℓ h₁) (apart₁₃ ℓ h₁)) ≠
      (indexedA₁.tensor indexedA₂ apart₁₂).tensor indexedA₃
        (fun ℓ h h₃ => h.elim (fun h₁ => apart₁₃ ℓ h₁ h₃) fun h₂ => apart₂₃ ℓ h₂ h₃) :=
  fun e => not_assoc (congrArg IndexedBehaviour.carrier e)

/-- **`K₁ ∪ K₂` is not eliminable from `K` over `V`**: it would give `hAB`
(`tensorAt_subset_closure`). -/
theorem not_sitesEliminable : ¬ SitesEliminable V (sitesUnion K₁ K₂) K := fun hE =>
  not_hAB (tensorAt_subset_closure hV hE (fun _ => Or.inl) (fun _ h => Or.inr (Or.inl h))
    apart₁₂ isBehaviourAt₁.subset isBehaviourAt₂.subset)

/-- **So foreign sites are not eliminable over `V`.** -/
theorem not_foreignSitesEliminable : ¬ ForeignSitesEliminable V := fun hE =>
  not_sitesEliminable (hE _ _ fun _ h => h.elim Or.inl fun h => Or.inr (Or.inl h))

/-! ## The neutral object at no site, counting classes -/

/-- **`𝒰_∅` is not `{∅}`, counting classes**: the one star `[X]`, with an uncoloured ray, lies in
it and is not `∅`. -/
theorem unitAt_ne_one :
    unitAt (NormalisingClasses (σ := signature) selectStable) (con [[none]]) ∧
      con [[none]] ≠ emptyConstellation signature :=
  ⟨⟨single_finiteClasses (by decide) (by decide), locatedAt (by decide)⟩, fun h => by
    have := congrFun h 0
    simp [con, RawConstellation.ofList, emptyConstellation] at this⟩

end TranscendentalSyntax.MLL.IndexedAssociativityExamples
