import TranscendentalSyntax.LocatedOneClassConnectives

/-!
# One-class connectives on atoms: nonemptiness, no MIX, associativity

A calibration of `LocatedOneClassConnectives` (#58, C3, candidate (b) of the MLL-laws study).
Everything here is a reconstruction (#58's evidence label 6), counting classes, on the library's
ray-injective execution, which ES2022 Def 2.16 does not ask for, at the stable sites, in #292's
linear base. Sites are kept abstract: `ℓ`, `ℓ₁`, `ℓ₂`, `ℓ₃` are any stable sites, distinct where
said.

- **An axiom link is one class** (`oneAt_atom`): `[−ℓ(X)] ⊎ [+ℓ(X)]` lies in `𝒰_L` for any `L`
  containing `ℓ`, and has exactly one class. It is #301's merge of its two stars along their link
  (`atomMerge`), a one-star member with no link (`atomMerged_oneClass`), and merging keeps one class
  (#342's `MergeSetup.singleClass_iff`).
- **(N) on atoms** (`posAtom_mem`, `negAtom_mem_neg`). With `⟦X⟧¹ := {[+ℓ(X)]}^⊥⊥` at the one site
  `ℓ` (`atom`), `[+ℓ(X)] ∈ ⟦X⟧¹` and `[−ℓ(X)] ∈ ¬⟦X⟧¹`: both nonempty, the study's `PartialModel`
  `atoms` (`⟦X⟧ = {[+x]}`, `⟦X^⊥⟧ = {∅, [−x]}`) in this style. That `⟦X⟧¹` is exactly `{[+ℓ(X)]}`
  is not claimed: `𝒰_L` has stars with rays of no site colour, which the finite model has not.
- **MIX is rejected** (`mix_rejected`): for distinct sites `ℓ₁`, `ℓ₂`, the two atoms side by side,
  `[+ℓ₁(X)] ⊎ [+ℓ₂(X)]`, lie in `⟦X₁⟧¹ ⊗ ⟦X₂⟧¹` and not in `⟦X₁⟧¹ ⅋ ⟦X₂⟧¹`: against the test
  `[−ℓ₁(X)] ⊎ [−ℓ₂(X)]` of `¬⟦X₁⟧¹ ⊗ ¬⟦X₂⟧¹` they make two components, as #329's `mixAxioms` does.
- **while the `O_L` versions accept it** (`mix_accepted_linear`): the same vehicle lies in #299's
  `parAt` over the linear base of the `O_L`-closed atoms (`linearAtom`), by `tensorAt_subset_parAt`.
- **Associativity on atoms** (`atoms_assoc`): `⟦X₁⟧¹ ⊗ (⟦X₂⟧¹ ⊗ ⟦X₃⟧¹) =
  (⟦X₁⟧¹ ⊗ ⟦X₂⟧¹) ⊗ ⟦X₃⟧¹` at sites whose adjacent pairs are distinct, from `tensorOneAt_assoc` and (N).

**Not claimed.** Soundness or cut for a one-class `⟦⊢ Γ⟧¹`; units; the flip; any equality with
#337's `StrictOne`; ES2022 Lemma 5.2, Def 6.13 and Thm 6.14 as printed; the reading on sets of
entries; thesis Def 37.28 with roots. `OneAt` is not a pole (#334), and the located `⟦⊢ Γ⟧` stays
MLL+MIX.
-/

namespace TranscendentalSyntax.MLL.LocatedOneClassConnectivesExamples

open SourceStellar

/-! ## Atoms -/

section Atoms

variable (ℓ : StableSite)

/-- The one-ray constellation `[±ℓ(X)]`. -/
def atomStar (b : Bool) : RawConstellation signature :=
  RawConstellation.ofList [unaryStar (stableRay b ℓ)]

/-- `[+ℓ(X)]`. -/
abbrev posAtom : RawConstellation signature := atomStar ℓ true

/-- `[−ℓ(X)]`. -/
abbrev negAtom : RawConstellation signature := atomStar ℓ false

/-- The axiom link `[−ℓ(X)] ⊎ [+ℓ(X)]`. -/
abbrev atomPair : RawConstellation signature := (negAtom ℓ).disjointUnion (posAtom ℓ)

/-- The rays at the site are dual exactly when their signs are opposite. -/
theorem dual_same (b b' : Bool) :
    Dual selectStable (stableRay b ℓ) (stableRay b' ℓ) ↔ b = !b' := by
  rw [dual_stableRay_iff]
  exact ⟨fun h => h.2.2.1, fun h => ⟨⟨ℓ, rfl⟩, ⟨ℓ, rfl⟩, h, rfl⟩⟩

/-- **The one ray of `[±ℓ(X)]`.** -/
theorem atomStar_rayRef {b : Bool} {k t : Nat} {v : Term signature}
    (h : (atomStar ℓ b).rayRef k t = some v) : k = 0 ∧ t = 0 ∧ v = stableRay b ℓ := by
  unfold RawConstellation.rayRef atomStar RawConstellation.ofList at h
  rcases k with _ | k
  · by_cases ht : t < 1
    · simp [unaryStar, ht] at h
      exact ⟨rfl, by omega, h.symm⟩
    · simp [unaryStar, ht] at h
  · simp at h

/-- **The rays of the axiom link**: `−ℓ(X)` at `(0, 0)` and `+ℓ(X)` at `(1, 0)`. -/
theorem atomPair_rayRef {a : Nat × Nat} {v : Term signature}
    (h : (atomPair ℓ).rayRef a.1 a.2 = some v) :
    (a = (0, 0) ∧ v = stableRay false ℓ) ∨ (a = (1, 0) ∧ v = stableRay true ℓ) := by
  obtain ⟨k, t⟩ := a
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h₁, rfl, rfl⟩ := atomStar_rayRef ℓ h
    exact .inl ⟨Prod.ext (by show k = 0; omega) rfl, rfl⟩
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h₁, rfl, rfl⟩ := atomStar_rayRef ℓ h
    exact .inr ⟨Prod.ext (by show k = 1; omega) rfl, rfl⟩

/-- **Its links**: only `(0, 0)` with `(1, 0)`, either way. -/
theorem atomPair_dual {a b : Nat × Nat} {v w : Term signature}
    (ha : (atomPair ℓ).rayRef a.1 a.2 = some v) (hb : (atomPair ℓ).rayRef b.1 b.2 = some w)
    (hd : Dual selectStable v w) :
    (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0)) := by
  rcases atomPair_rayRef ℓ ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases atomPair_rayRef ℓ hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd ((dual_same ℓ false false).mp hd) (by decide)
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩
  · exact absurd ((dual_same ℓ true true).mp hd) (by decide)

/-- The merged star: `[−ℓ(X)]` and `[+ℓ(X)]` along their link, both rays erased to `X`. -/
def atomMergedStar : RawStar signature :=
  RawStar.mergeErasing X (unaryStar (stableRay false ℓ)) 0 (unaryStar (stableRay true ℓ)) 0

/-- **The merge of the axiom link**, the one star `[X, X]`. -/
def atomMerged : RawConstellation signature := (atomPair ℓ).replaceTwo 0 1 (atomMergedStar ℓ)

/-- **The axiom link is a merge setup** (#301's `MergeSetup`): its two rays are each other's only
partners. -/
theorem atomMerge :
    MergeSetup selectStable X (atomPair ℓ) 0 1 0 0 (unaryStar (stableRay false ℓ))
      (unaryStar (stableRay true ℓ)) (stableRay false ℓ) (stableRay true ℓ) where
  first := rfl
  second := rfl
  ne := by decide
  left := rfl
  right := rfl
  dual := (dual_same ℓ false true).mpr rfl
  erased := not_selected_var 0
  only_left b w hb hd := by
    rcases atomPair_dual ℓ (a := (0, 0)) rfl hb hd with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · cases h
  only_right b w hb hd := by
    rcases atomPair_dual ℓ (a := (1, 0)) rfl hb hd with ⟨h, -⟩ | ⟨-, h⟩
    · cases h
    · exact h

/-- The stars of the axiom link are at `0` and `1`. -/
theorem atomPair_isSome {j : Nat} (h : (atomPair ℓ j).isSome) : j < 2 := by
  change ((atomStar ℓ false).disjointUnion (atomStar ℓ true) j).isSome = true at h
  unfold RawConstellation.disjointUnion atomStar RawConstellation.ofList at h
  by_cases hj : j % 2 = 0
  · simp only [hj, ↓reduceIte] at h
    have : j / 2 < 1 := by simpa using h
    omega
  · simp only [hj, ↓reduceIte] at h
    have : j / 2 < 1 := by simpa using h
    omega

/-- **The merge has its star at `0` only.** -/
theorem atomMerged_isSome {j : Nat} (h : (atomMerged ℓ j).isSome) : j = 0 := by
  unfold atomMerged RawConstellation.replaceTwo at h
  by_cases h₁ : j = 1
  · simp [h₁] at h
  by_cases h₀ : j = 0
  · exact h₀
  · simp only [h₁, h₀, ↓reduceIte] at h
    have := atomPair_isSome ℓ h
    omega

/-- **The rays of the merge are `X`.** -/
theorem atomMerged_rays {a : Nat × Nat} {v : Term signature}
    (h : (atomMerged ℓ).rayRef a.1 a.2 = some v) : v = X := by
  obtain ⟨j, t⟩ := a
  have hj : j = 0 := atomMerged_isSome ℓ (by
    unfold RawConstellation.rayRef at h
    cases hj : atomMerged ℓ j with
    | none => rw [hj] at h; cases h
    | some _ => rfl)
  subst hj
  unfold atomMerged RawConstellation.rayRef RawConstellation.replaceTwo at h
  simp only [Nat.zero_ne_one, ↓reduceIte] at h
  by_cases ht : t < 2
  · simp only [atomMergedStar, RawStar.mergeErasing, unaryStar] at h
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp at h <;> exact h.symm
  · simp [atomMergedStar, RawStar.mergeErasing, unaryStar, ht] at h

/-- **The merge is a one-class member of `𝒰_L`**, for any `L`: one star, no selected ray. -/
theorem atomMerged_oneClass {L : StableSite → Prop} :
    stableLocations.LinearAt selectStable L (atomMerged ℓ) ∧
      (atomMerged ℓ).SingleClass selectStable := by
  have hN : (atomMerged ℓ).SupportBelow 1 := fun j hj => by
    rw [atomMerged_isSome ℓ hj]
    omega
  have hnd : ∀ {a b : Nat × Nat} {v w : Term signature}, (atomMerged ℓ).rayRef a.1 a.2 = some v →
      (atomMerged ℓ).rayRef b.1 b.2 = some w → ¬ Dual selectStable v w := fun ha _ hd => by
    rw [atomMerged_rays ℓ ha] at hd
    exact not_selected_var 0 hd.1
  have hone : (atomMerged ℓ).AtMostOnePartner selectStable :=
    RawConstellation.atMostOnePartner_iff_refs.mpr fun _ _ _ _ _ _ ha hb _ hd _ =>
      absurd hd (hnd ha hb)
  have hloc : stableLocations.LocatedAt L selectStable (atomMerged ℓ) := by
    intro i r hr
    rw [atomMerged_rays ℓ (a := (i, r.index.val)) r.rayRef_eq] at hr
    exact absurd hr (not_selected_var 0)
  have hac : DependencyAcyclic (atomMerged ℓ) selectStable := fun t _ _ _ => by
    obtain ⟨v, w, hv, hw, hd⟩ := t.linkedRefs
    exact hnd hv hw hd
  have hlink : (atomMerged ℓ).RenamingLinked selectStable :=
    Locations.LocatedAt.renamingLinked hloc
  have hf : (atomMerged ℓ).FiniteClasses selectStable :=
    (hone.finiteClasses_iff_dependencyAcyclic hN hlink).mpr hac
  refine ⟨⟨⟨⟨1, hN⟩, hone, hf⟩, hloc⟩, (hone.singleClass_iff hN hlink hac).mpr
    ⟨⟨⟨0, rfl⟩⟩, fun o o' => ?_⟩⟩
  rw [atomMerged_isSome ℓ o.property, atomMerged_isSome ℓ o'.property]
  exact .refl

/-- **The axiom link is a one-class member of `𝒰_L`** for any `L` containing `ℓ`:
`O¹_L [−ℓ(X)] [+ℓ(X)]`. Its merge is (`atomMerged_oneClass`), and the merge keeps the linear base
(#301's `MergeSetup.linearConstellations_iff`) and one class (#342's
`MergeSetup.singleClass_iff`). -/
theorem oneAt_atom {L : StableSite → Prop} (hL : L ℓ) : OneAt L (negAtom ℓ) (posAtom ℓ) := by
  have hloc : stableLocations.LocatedAt L selectStable (atomPair ℓ) := by
    intro i r _
    rcases atomPair_rayRef ℓ (a := (i, r.index.val)) r.rayRef_eq with ⟨-, h⟩ | ⟨-, h⟩ <;>
      exact ⟨ℓ, hL, h ▸ stableRay_at _ ℓ⟩
  have hN : (atomPair ℓ).SupportBelow 2 := fun _ h => atomPair_isSome ℓ h
  have hone : (atomPair ℓ).AtMostOnePartner selectStable :=
    RawConstellation.atMostOnePartner_iff_refs.mpr fun _ _ _ _ _ _ ha hb hc hd hd' => by
      rcases atomPair_dual ℓ ha hb hd with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ <;>
        rcases atomPair_dual ℓ ha hc hd' with ⟨h₂, rfl⟩ | ⟨h₂, rfl⟩
      · rfl
      · exact absurd (h₁.symm.trans h₂) (by decide)
      · exact absurd (h₁.symm.trans h₂) (by decide)
      · rfl
  obtain ⟨h₁, h₂⟩ := atomMerged_oneClass ℓ (L := L)
  exact ⟨⟨((atomMerge ℓ).linearConstellations_iff hloc).mpr h₁.1, hloc⟩,
    ((atomMerge ℓ).singleClass_iff hloc hN hone).mpr h₂⟩

/-- **`⟦X⟧¹` at the site `ℓ`**: `{[+ℓ(X)]}^⊥⊥`, the `O¹`-closure in `𝒰_{ℓ}`. -/
def atom : PreBehaviour signature :=
  negOneAt (· = ℓ) (negOneAt (· = ℓ) fun Φ => Φ = posAtom ℓ)

/-- `[−ℓ(X)]` and `[+ℓ(X)]` lie in `𝒰_{ℓ}`. -/
theorem atoms_mem_universe :
    stableLocations.UniverseAt selectStable linearBase (· = ℓ) (negAtom ℓ) ∧
      stableLocations.UniverseAt selectStable linearBase (· = ℓ) (posAtom ℓ) :=
  ⟨universeAt_left (oneAt_atom ℓ (L := (· = ℓ)) rfl).1,
    universeAt_left (oneAt_symm (oneAt_atom ℓ (L := (· = ℓ)) rfl)).1⟩

/-- **(N) on atoms, positive side**: `[+ℓ(X)] ∈ ⟦X⟧¹`. -/
theorem posAtom_mem : atom ℓ (posAtom ℓ) :=
  PreBehaviour.subset_biorthogonalIn (fun _ _ => oneAt_symm)
    (fun _ h => h ▸ (atoms_mem_universe ℓ).2) _ rfl

/-- **(N) on atoms, negative side**: `[−ℓ(X)] ∈ ¬⟦X⟧¹`. -/
theorem negAtom_mem_neg : negOneAt (· = ℓ) (atom ℓ) (negAtom ℓ) :=
  PreBehaviour.subset_biorthogonalIn (fun _ _ => oneAt_symm)
    PreBehaviour.orthogonalIn_subset_universe _
    ⟨(atoms_mem_universe ℓ).1, fun _ h => h ▸ oneAt_symm (oneAt_atom ℓ (L := (· = ℓ)) rfl)⟩

/-- `⟦X⟧¹` lies in `𝒰_{ℓ}`. -/
theorem atom_subset :
    ∀ Φ, atom ℓ Φ → stableLocations.UniverseAt selectStable linearBase (· = ℓ) Φ :=
  fun _ h => h.1

end Atoms

/-! ## MIX: rejected by `O¹`, accepted by `O_L` -/

section Mix

variable {ℓ₁ ℓ₂ ℓ₃ : StableSite}

/-- Distinct sites are apart. -/
theorem apart_of_ne {ℓ ℓ' : StableSite} (h : ℓ ≠ ℓ') : Apart (· = ℓ) (· = ℓ') :=
  fun _ h₁ h₂ => h (h₁.symm.trans h₂)

/-- **MIX is rejected by the one-class connectives**: for distinct sites, the two atoms side by
side lie in `⟦X₁⟧¹ ⊗ ⟦X₂⟧¹` and not in `⟦X₁⟧¹ ⅋ ⟦X₂⟧¹` (`pretensor_not_parOneAt`). -/
theorem mix_rejected (h : ℓ₁ ≠ ℓ₂) :
    tensorOneAt (· = ℓ₁) (· = ℓ₂) (atom ℓ₁) (atom ℓ₂)
        ((posAtom ℓ₁).disjointUnion (posAtom ℓ₂)) ∧
      ¬ parOneAt (· = ℓ₁) (· = ℓ₂) (atom ℓ₁) (atom ℓ₂)
        ((posAtom ℓ₁).disjointUnion (posAtom ℓ₂)) :=
  ⟨pretensor_subset_tensorOneAt (apart_of_ne h) (atom_subset ℓ₁) (atom_subset ℓ₂) _
      ⟨_, _, posAtom_mem ℓ₁, posAtom_mem ℓ₂, rfl⟩,
    pretensor_not_parOneAt (apart_of_ne h) (posAtom_mem ℓ₁) (negAtom_mem_neg ℓ₁) (posAtom_mem ℓ₂)
      (negAtom_mem_neg ℓ₂)⟩

/-- **`⟦X⟧` for `O_L`** at the site `ℓ`: `{[+ℓ(X)]}^⊥⊥` in #299's `negAt` over the linear base. -/
def linearAtom (ℓ : StableSite) : PreBehaviour signature :=
  negAt linearBase (· = ℓ) (negAt linearBase (· = ℓ) fun Φ => Φ = posAtom ℓ)

/-- **The `O_L` versions accept MIX**: the same vehicle lies in #299's `parAt` of the `O_L` atoms,
since their tensor holds it and lies in their par (`tensorAt_subset_parAt`). -/
theorem mix_accepted_linear (h : ℓ₁ ≠ ℓ₂) :
    parAt linearBase (· = ℓ₁) (· = ℓ₂) (linearAtom ℓ₁) (linearAtom ℓ₂)
      ((posAtom ℓ₁).disjointUnion (posAtom ℓ₂)) := by
  have hmem : ∀ ℓ, linearAtom ℓ (posAtom ℓ) := fun ℓ =>
    PreBehaviour.subset_biorthogonalIn
      (Locations.isPole_universeAt baseUniverse_linearBase (· = ℓ)).symm
      (fun _ h => h ▸ (atoms_mem_universe ℓ).2) _ rfl
  exact tensorAt_subset_parAt baseUniverse_linearBase (apart_of_ne h) _
    (Locations.pretensor_subset_tensorIn_universeAt baseUniverse_linearBase (apart_of_ne h)
      (fun _ => Or.inl) (fun _ => Or.inr) (fun _ h => h.1) (fun _ h => h.1) _
      ⟨_, _, hmem ℓ₁, hmem ℓ₂, rfl⟩)

/-! ## Associativity on atoms -/

/-- **The one-class tensor of three atoms is associative**, at sites whose adjacent pairs are distinct (`ℓ₁ ≠ ℓ₂`, `ℓ₂ ≠ ℓ₃`; `ℓ₁ = ℓ₃` is allowed, matching
`tensorOneAt_assoc`'s apartness of neighbours only, unlike ES2022 Prop 5.17's pairwise
disjointness): (N) holds
(`posAtom_mem`), so `tensorOneAt_assoc` applies. -/
theorem atoms_assoc (h₁₂ : ℓ₁ ≠ ℓ₂) (h₂₃ : ℓ₂ ≠ ℓ₃) :
    tensorOneAt (· = ℓ₁) (sitesUnion (· = ℓ₂) (· = ℓ₃)) (atom ℓ₁)
        (tensorOneAt (· = ℓ₂) (· = ℓ₃) (atom ℓ₂) (atom ℓ₃)) =
      tensorOneAt (sitesUnion (· = ℓ₁) (· = ℓ₂)) (· = ℓ₃)
        (tensorOneAt (· = ℓ₁) (· = ℓ₂) (atom ℓ₁) (atom ℓ₂)) (atom ℓ₃) :=
  tensorOneAt_assoc (apart_of_ne h₁₂) (apart_of_ne h₂₃) (atom_subset ℓ₁) (atom_subset ℓ₂)
    (atom_subset ℓ₃) ⟨_, posAtom_mem ℓ₁⟩ ⟨_, posAtom_mem ℓ₂⟩ ⟨_, posAtom_mem ℓ₃⟩

end Mix

end TranscendentalSyntax.MLL.LocatedOneClassConnectivesExamples
