import Probe.LinearPairings

/-!
# Research probe (#58, C3): M2.9, `~E` is complete on the sign-tested sector

**Never merged into main.** Part of the probe of review 20 on the linear sector of the localised
stellar model, branch `research/c3-linear-sector`.

**M2.9** (as fixed in review 19, with the proof record of review 20). For a nonempty apart
placement `Θ` with leaves `L`, two sign-tested members of `Θ` are `~E`-equivalent exactly when every
test in `𝒰ᵒ_L` is orthogonal to both or to neither. `(⇒)` is main's
`orthogonal_erasedEquivalent_iff`.

**Lemma 2.1** (`erasedEquivalent_iff_partitions`). Two G-nets are equal up to `~E` exactly when
they have the same star partition (`starPartition`) and the same class partition (`pairPart`: two
leaves in one block when one star carries one variable at both).
- `(⇒)`: an equivalence of presentations keeps both (main's `starPartition_presentationEquivalent`
  and `pairPart_presentationEquivalent`), and on G-nets `~E` is presentation equivalence (main's
  `GNet.presentationEquivalent_iff_erasedEquivalent`).
- `(⇐)`: an equivalence of presentations is built (`presentationEquivalent_of_partitions`): the
  stars matched by their leaves (`occBijection`), the rays of matched stars matched by their leaves
  (`rayBijection`), and the variables of each star by a permutation extending the matching of its
  classes (`exists_varPermutation`, by main's `VariablePermutation.exists_extending`).

The labels of the statements are those of the research notes: [Lean research] for every
declaration here.
-/

namespace TranscendentalSyntax.MLL.ProbeLinear

open SourceStellar
open LocalisedStellar

open Classical

/-! ## The class partition does not depend on the presentation -/

section Invariance

variable {Ψ Ψ' : RawConstellation signature}

/-- **The class partition does not depend on the presentation**: a star carrying one variable at
two leaves moves to a star carrying one variable at them, and back. -/
theorem pairPart_presentationEquivalent (h : Ψ.PresentationEquivalent Ψ') :
    pairPart Ψ' = pairPart Ψ := by
  obtain ⟨e⟩ := h
  obtain ⟨κ, β, π, hf, hinj, hb, -⟩ := presentationEquiv_refMap e
  funext x y
  apply propext
  constructor
  · rintro ⟨k', p₁, p₂, b, b', z, h₁, h₂⟩
    obtain ⟨k₁, q₁, e₁, -, r₁⟩ := hb h₁
    obtain ⟨k₂, q₂, e₂, -, r₂⟩ := hb h₂
    obtain rfl := hinj (RawConstellation.isSome_of_rayRef r₁)
      (RawConstellation.isSome_of_rayRef r₂) (e₁.trans e₂.symm)
    exact ⟨k₁, q₁, q₂, b, b', (π k₁).backward z, r₁, r₂⟩
  · rintro ⟨k, p, p', b, b', z, h₁, h₂⟩
    exact ⟨κ k, β k p, β k p', b, b', (π k).forward z, hf h₁, hf h₂⟩

end Invariance

/-! ## Equal partitions give an equivalence of presentations -/

section Construction

variable {Θ : Placement} {Ψ Ψ' : RawConstellation signature}

/-- **The leaf of the ray at a position of a star**, chosen. -/
noncomputable def leafOfPos (Ψ : RawConstellation signature) (o : Ψ.Occurrence)
    (i : Fin (Ψ.starAt o).1) : StableSite :=
  Classical.epsilon fun ℓ => ∃ b z, (Ψ.starAt o).2 i = siteRay b ℓ (.var z)

/-- **The variable of the ray at a position of a star**, chosen. -/
noncomputable def varOfPos (Ψ : RawConstellation signature) (o : Ψ.Occurrence)
    (i : Fin (Ψ.starAt o).1) : Nat :=
  Classical.epsilon fun z => ∃ b, (Ψ.starAt o).2 i = siteRay b (leafOfPos Ψ o i) (.var z)

/-- **The position of the ray at a leaf in a star**, chosen. -/
noncomputable def posOfLeaf (Ψ : RawConstellation signature) (s : StableSite → Bool) (k : Nat)
    (ℓ : StableSite) : Nat :=
  Classical.epsilon fun p => ∃ t, Ψ.rayRef k p = some (siteRay (s ℓ) ℓ t)

theorem starAt_eq_siteRay (hv : VariableSide Θ Ψ) (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    (Ψ.starAt o).2 i = siteRay (placedSign Θ (leafOfPos Ψ o i)) (leafOfPos Ψ o i) (.var (varOfPos Ψ o i)) := by
  have hr := rayRef_starAt o i
  obtain ⟨b, ℓ, z, e⟩ := variableSide_varRays hv hr
  have h₁ : ∃ b z, (Ψ.starAt o).2 i = siteRay b (leafOfPos Ψ o i) (.var z) :=
    Classical.epsilon_spec (p := fun ℓ => ∃ b z, (Ψ.starAt o).2 i = siteRay b ℓ (.var z))
      ⟨ℓ, b, z, e⟩
  obtain ⟨b₁, z₁, e₁⟩ := h₁
  have h₂ : ∃ b, (Ψ.starAt o).2 i = siteRay b (leafOfPos Ψ o i) (.var (varOfPos Ψ o i)) :=
    Classical.epsilon_spec (p := fun z => ∃ b, (Ψ.starAt o).2 i = siteRay b (leafOfPos Ψ o i) (.var z))
      ⟨z₁, b₁, e₁⟩
  obtain ⟨b₂, e₂⟩ := h₂
  have hs := (hv.side.rayRef_siteRay (hr.trans (congrArg some e₂))).2.2
  rw [e₂, hs]

theorem holds_leafOfPos (hv : VariableSide Θ Ψ) (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    HoldsSite Ψ (placedSign Θ) o.val (leafOfPos Ψ o i) :=
  ⟨i.val, _, (rayRef_starAt o i).trans (congrArg some (starAt_eq_siteRay hv o i))⟩

theorem posOfLeaf_spec {s : StableSite → Bool} {k : Nat} {ℓ : StableSite} (h : HoldsSite Ψ s k ℓ) :
    ∃ t, Ψ.rayRef k (posOfLeaf Ψ s k ℓ) = some (siteRay (s ℓ) ℓ t) :=
  Classical.epsilon_spec (p := fun p => ∃ t, Ψ.rayRef k p = some (siteRay (s ℓ) ℓ t)) h

theorem posOfLeaf_lt {s : StableSite → Bool} {o : Ψ.Occurrence} {ℓ : StableSite}
    (h : HoldsSite Ψ s o.val ℓ) : posOfLeaf Ψ s o.val ℓ < (Ψ.starAt o).1 := by
  obtain ⟨t, ht⟩ := posOfLeaf_spec h
  obtain ⟨hp, -⟩ := (rayRef_starAt_iff o).mp ht
  exact hp

/-- **The leaf of the ray at the position of a leaf is that leaf.** -/
theorem leafOfPos_posOfLeaf (hv : VariableSide Θ Ψ) {o : Ψ.Occurrence} {ℓ : StableSite}
    (h : HoldsSite Ψ (placedSign Θ) o.val ℓ) :
    leafOfPos Ψ o ⟨posOfLeaf Ψ (placedSign Θ) o.val ℓ, posOfLeaf_lt h⟩ = ℓ := by
  obtain ⟨t, ht⟩ := posOfLeaf_spec h
  have e := (rayRef_starAt o ⟨_, posOfLeaf_lt h⟩).symm.trans ht
  rw [starAt_eq_siteRay hv] at e
  exact (siteRay_inj (Option.some.inj e)).2.1

/-- **The position of the leaf of a position is that position.** -/
theorem posOfLeaf_leafOfPos (hv : VariableSide Θ Ψ) (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    posOfLeaf Ψ (placedSign Θ) o.val (leafOfPos Ψ o i) = i.val := by
  obtain ⟨t, ht⟩ := posOfLeaf_spec (holds_leafOfPos hv o i)
  have e := hv.side.uniq ht ((rayRef_starAt o i).trans (congrArg some (starAt_eq_siteRay hv o i)))
  simp only [Prod.mk.injEq] at e
  exact e.2

theorem holds_isSome {s : StableSite → Bool} {k : Nat} {ℓ : StableSite}
    (h : HoldsSite Ψ s k ℓ) : (Ψ k).isSome :=
  let ⟨_, _, hp⟩ := h
  RawConstellation.isSome_of_rayRef hp

theorem holds_site (hv : VariableSide Θ Ψ) {k : Nat} {ℓ : StableSite}
    (h : HoldsSite Ψ (placedSign Θ) k ℓ) : placedSites Θ ℓ :=
  let ⟨_, _, hp⟩ := h
  (hv.side.rayRef_siteRay hp).2.1

/-- **The star of `Ψ'` holding the chosen leaf of a star of `Ψ`.** -/
noncomputable def transferOcc (hv : VariableSide Θ Ψ) (hv' : VariableSide Θ Ψ')
    (o : Ψ.Occurrence) : Ψ'.Occurrence :=
  ⟨Classical.choose (hv'.cover _ (holds_site hv (Classical.choose_spec (hv.holds o.val o.property)))),
    holds_isSome (Classical.choose_spec
      (hv'.cover _ (holds_site hv (Classical.choose_spec (hv.holds o.val o.property)))))⟩

variable (hv : VariableSide Θ Ψ) (hv' : VariableSide Θ Ψ')
  (hP : starPartition Ψ (placedSign Θ) = starPartition Ψ' (placedSign Θ))

include hP in
/-- **The transferred star holds every leaf of the star**: with equal star partitions. -/
theorem holds_transferOcc {o : Ψ.Occurrence} {ℓ : StableSite}
    (h : HoldsSite Ψ (placedSign Θ) o.val ℓ) :
    HoldsSite Ψ' (placedSign Θ) (transferOcc hv hv' o).val ℓ := by
  have hℓ := Classical.choose_spec (hv.holds o.val o.property)
  have hc := Classical.choose_spec (hv'.cover _ (holds_site hv hℓ))
  have hpart : starPartition Ψ' (placedSign Θ) ℓ (Classical.choose (hv.holds o.val o.property)) := by
    rw [← hP]
    exact ⟨o.val, h, hℓ⟩
  obtain ⟨k, h₁, h₂⟩ := hpart
  have e := AtMostOneRayPerSite.star_eq ⟨hv'.side.uniq⟩ h₂ hc
  have e' : (transferOcc hv hv' o).val = Classical.choose (hv'.cover _ (holds_site hv hℓ)) := rfl
  rw [e', ← e]
  exact h₁

include hP in
theorem transferOcc_transferOcc (o : Ψ.Occurrence) :
    transferOcc hv' hv (transferOcc hv hv' o) = o := by
  obtain ⟨ℓ, hℓ⟩ := hv.holds o.val o.property
  have h₁ := holds_transferOcc hv hv' hP hℓ
  have h₂ := holds_transferOcc hv' hv hP.symm h₁
  exact Subtype.ext (AtMostOneRayPerSite.star_eq ⟨hv.side.uniq⟩ h₂ hℓ)

include hP in
/-- **Back again**: a leaf of the transferred star is a leaf of the star. -/
theorem holds_of_transferOcc {o : Ψ.Occurrence} {ℓ : StableSite}
    (h : HoldsSite Ψ' (placedSign Θ) (transferOcc hv hv' o).val ℓ) :
    HoldsSite Ψ (placedSign Θ) o.val ℓ := by
  have h' := holds_transferOcc hv' hv hP.symm h
  rwa [transferOcc_transferOcc hv hv' hP] at h'

/-- **The stars, matched by their leaves.** -/
noncomputable def occBijection : IndexBijection Ψ.Occurrence Ψ'.Occurrence where
  forward := transferOcc hv hv'
  backward := transferOcc hv' hv
  leftInv := transferOcc_transferOcc hv hv' hP
  rightInv := transferOcc_transferOcc hv' hv hP.symm

/-- **The rays of matched stars, matched by their leaves.** -/
noncomputable def rayBijection (o : Ψ.Occurrence) :
    IndexBijection (Fin (Ψ.starAt o).1) (Fin (Ψ'.starAt (transferOcc hv hv' o)).1) where
  forward i := ⟨posOfLeaf Ψ' (placedSign Θ) (transferOcc hv hv' o).val (leafOfPos Ψ o i),
    posOfLeaf_lt (holds_transferOcc hv hv' hP (holds_leafOfPos hv o i))⟩
  backward j := ⟨posOfLeaf Ψ (placedSign Θ) o.val (leafOfPos Ψ' (transferOcc hv hv' o) j),
    posOfLeaf_lt (holds_of_transferOcc hv hv' hP (holds_leafOfPos hv' _ j))⟩
  leftInv i := by
    apply Fin.ext
    simp only
    rw [leafOfPos_posOfLeaf hv' (holds_transferOcc hv hv' hP (holds_leafOfPos hv o i))]
    exact posOfLeaf_leafOfPos hv o i
  rightInv j := by
    apply Fin.ext
    simp only
    rw [leafOfPos_posOfLeaf hv (holds_of_transferOcc hv hv' hP (holds_leafOfPos hv' _ j))]
    exact posOfLeaf_leafOfPos hv' _ j

theorem leafOfPos_rayBijection (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    leafOfPos Ψ' (transferOcc hv hv' o) ((rayBijection hv hv' hP o).forward i) = leafOfPos Ψ o i :=
  leafOfPos_posOfLeaf hv' (holds_transferOcc hv hv' hP (holds_leafOfPos hv o i))

include hv in
/-- **Two leaves of one star share a variable exactly when they are in one class.** -/
theorem pairPart_leafOfPos_iff (o : Ψ.Occurrence) (i j : Fin (Ψ.starAt o).1) :
    pairPart Ψ (leafOfPos Ψ o i) (leafOfPos Ψ o j) ↔ varOfPos Ψ o i = varOfPos Ψ o j := by
  have ri := (rayRef_starAt o i).trans (congrArg some (starAt_eq_siteRay hv o i))
  have rj := (rayRef_starAt o j).trans (congrArg some (starAt_eq_siteRay hv o j))
  constructor
  · rintro ⟨k, p, p', b, b', z, h₁, h₂⟩
    have s₁ := (hv.side.rayRef_siteRay h₁).2.2
    have s₂ := (hv.side.rayRef_siteRay h₂).2.2
    subst s₁ s₂
    have e₁ := hv.side.uniq h₁ ri
    have e₂ := hv.side.uniq h₂ rj
    simp only [Prod.mk.injEq] at e₁ e₂
    obtain ⟨rfl, rfl⟩ := e₁
    obtain ⟨-, rfl⟩ := e₂
    rw [ri] at h₁
    rw [rj] at h₂
    have z₁ := (siteRay_inj (Option.some.inj h₁)).2.2
    have z₂ := (siteRay_inj (Option.some.inj h₂)).2.2
    exact (Term.var.inj z₁).trans (Term.var.inj z₂).symm
  · intro e
    refine ⟨o.val, i.val, j.val, placedSign Θ (leafOfPos Ψ o i), placedSign Θ (leafOfPos Ψ o j),
      varOfPos Ψ o i, ri, ?_⟩
    rw [e]
    exact rj

include hP in
theorem exists_varPermutation (hC : pairPart Ψ = pairPart Ψ') (o : Ψ.Occurrence) :
    ∃ ν : VariablePermutation, ∀ i, ν.forward (varOfPos Ψ o i) =
      varOfPos Ψ' (transferOcc hv hv' o) ((rayBijection hv hv' hP o).forward i) := by
  let L : List (Nat × Nat) := (List.finRange (Ψ.starAt o).1).map fun i =>
    (varOfPos Ψ o i, varOfPos Ψ' (transferOcc hv hv' o) ((rayBijection hv hv' hP o).forward i))
  have key : ∀ i j : Fin (Ψ.starAt o).1, varOfPos Ψ o i = varOfPos Ψ o j ↔
      varOfPos Ψ' (transferOcc hv hv' o) ((rayBijection hv hv' hP o).forward i) =
        varOfPos Ψ' (transferOcc hv hv' o) ((rayBijection hv hv' hP o).forward j) := by
    intro i j
    rw [← pairPart_leafOfPos_iff hv o, ← pairPart_leafOfPos_iff hv' (transferOcc hv hv' o),
      leafOfPos_rayBijection, leafOfPos_rayBijection, hC]
  obtain ⟨ν, hν⟩ := VariablePermutation.exists_extending L (by
    intro p hp q hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
    exact key i j)
  exact ⟨ν, fun i => hν _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)⟩

/-- **Matched stars are variants**: the rays matched by their leaves, the variables by a
permutation extending the matching of the classes. -/
noncomputable def starVariant (hC : pairPart Ψ = pairPart Ψ') (o : Ψ.Occurrence) :
    (Ψ.starAt o).VariantMap (Ψ'.starAt (transferOcc hv hv' o)) where
  rays := rayBijection hv hv' hP o
  permutation := Classical.choose (exists_varPermutation hv hv' hP hC o)
  maps i := by
    rw [starAt_eq_siteRay hv o i, starAt_eq_siteRay hv' _ ((rayBijection hv hv' hP o).forward i),
      leafOfPos_rayBijection, ← Classical.choose_spec (exists_varPermutation hv hv' hP hC o) i]
    rfl

include hv hv' hP in
/-- **Lemma 2.1 (⇐), on constellations**: two constellations satisfying (a), (b) and (d) with the
same star partition and the same class partition are equivalent presentations. -/
theorem presentationEquivalent_of_partitions (hC : pairPart Ψ = pairPart Ψ') :
    Ψ.PresentationEquivalent Ψ' :=
  ⟨⟨occBijection hv hv' hP, starVariant hv hv' hP hC⟩⟩

end Construction

/-! ## Lemma 2.1: `~E` on G-nets is the star partition and the class partition -/

section Lemma21

variable {Θ : Placement}

/-- **Lemma 2.1**: two G-nets are equal up to `~E` exactly when they have the same star partition
and the same class partition. -/
theorem erasedEquivalent_iff_partitions (N N' : GNet Θ) :
    ErasedEquivalent N.stars N'.stars ↔
      starPartition N.stars (placedSign Θ) = starPartition N'.stars (placedSign Θ) ∧
        pairPart N.stars = pairPart N'.stars := by
  rw [← GNet.presentationEquivalent_iff_erasedEquivalent]
  constructor
  · intro h
    exact ⟨(starPartition_presentationEquivalent h _).symm, (pairPart_presentationEquivalent h).symm⟩
  · rintro ⟨hP, hC⟩
    exact presentationEquivalent_of_partitions N.side N'.side hP hC

end Lemma21

end TranscendentalSyntax.MLL.ProbeLinear
