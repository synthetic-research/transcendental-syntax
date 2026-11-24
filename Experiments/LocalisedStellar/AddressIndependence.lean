import Experiments.LocalisedStellar.CutRelocation

/-!
# The localised stellar model: independence of the addresses of a cut

The frozen cut and the wired cut of two members do not depend on the addresses of the cut formula,
up to the sites of plain rays, in the localised stellar model ((V0) in #58, C3), under the library's
assumption on unification (`hMGU`). Like the rest of the model, this is an experimental alternative
in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction
in the main library.

**What it proves.** Let `Φ` and `Ψ` be members of sequents, with `A` at `w₀` in the one and `A^⊥` at
`v₀` in the other. Relocate each of them in two ways that differ in the address of its cut formula,
and put its context at one placement.
- *The frozen cut* (`cut_independent`): with both formulas at `w` one way and at `w'` the other, and
  the contexts apart from `w` and `w'`, the two frozen cuts are equivalent up to the sites of plain
  rays.
- *The wired cut* (`wiredCut_independent`): with the formulas at `w` and `v` one way and at `w'` and
  `v'` the other, each pair apart, and the contexts apart from the four, so are the two wired cuts,
  and the two executed ones (`exWiredCut_independent`). So membership of the result does not depend
  on the addresses (`wiredCut_mem_independent`).
  ```lean
  theorem wiredCut_independent
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      (hΦ : placed ((A, w₀) :: Γ₀) Φ) (hΨ : placed ((A.dual, v₀) :: Δ₀) Ψ)
      (h₁ : MovesPlacement ρ₁ ((A, w₀) :: Γ₀) ((A, w) :: Γ))
      (h₂ : MovesPlacement ρ₂ ((A.dual, v₀) :: Δ₀) ((A.dual, v) :: Δ))
      (h₁' : MovesPlacement ρ₁' ((A, w₀) :: Γ₀) ((A, w') :: Γ))
      (h₂' : MovesPlacement ρ₂' ((A.dual, v₀) :: Δ₀) ((A.dual, v') :: Δ))
      (hwv : Apart (Below w) (Below v)) (hwv' : Apart (Below w') (Below v'))
      (hw : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below w))
      (hv : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below v))
      (hw' : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below w'))
      (hv' : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below v')) :
      PlainSiteEquivalent (wiredCut hMGU A w v (ρ₁.relocate Φ) (ρ₂.relocate Ψ))
        (wiredCut hMGU A w' v' (ρ₁'.relocate Φ) (ρ₂'.relocate Ψ))
  ```
The contexts may be empty, and need not be apart from each other. The old and the new addresses may
overlap in any way.

**The proof** (#58 issuecomment-7130762144). Some relocation moves the one choice of addresses onto
the other and keeps the contexts, through fresh conclusions (`exists_movesPlacement`,
`exists_movesBelow_one`, `exists_movesBelow_two`). The cut commutes with it, up to the sites of
plain rays (`LocalisedStellar.CutRelocation`). It takes the one relocation of each member to the
other (`relocate_member_eq`), and keeps the cut, which is located at the conclusion. The common
argument is `independent_of_relocate`.

**What it does not say.** Up to presentation alone the cuts do depend on the addresses:
`cut_address_dependent` and `wiredCut_address_dependent` show it, in
`LocalisedStellar.AddressDependence`. The contexts are kept: what a relocation of the conclusion
does is in `LocalisedStellar.CutRelocation`. No canonical addresses are chosen.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`.
- Item 2 [H4]: located rays.
- Items 4–8 [H1–H4] and item 9: the members of placements, relocated.
- Item 10: the polarised cut wiring.
Item 3 (the selection) is the colours of the cut formula's sites, or every stable site.

**Changes from the research proofs.** The statements on cuts are those of the probe, with the wired
cut the staged one of `LocalisedStellar.WiredCut`; `exWiredCut_independent` is new. The relocations
come from `exists_movesPlacement` (`LocalisedStellar.PlacementRelocation`), for any apart
placements, where the probe has one lemma for one address and one for two
(`exists_reloc_moving_one`, `exists_reloc_moving`). `relocate_member_eq` is its
`relocate_relocate_eq`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** Two-formula members, in `LocalisedStellar.SemicategoryLaws`. The probe's form with
nothing frozen, where the two are equivalent presentations. Statements of the research probe
`Probe/FrozenCutRelocation.lean` (its choice of the interface addresses), of branch
`research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Moving the addresses of a cut, and keeping the contexts -/

section Moving

variable {w w' v v' : SequentVertex} {Ξ : Placement}

/-- **An address is moved onto another by a relocation that keeps a placement apart from both.** -/
theorem exists_movesBelow_one (hw : ∀ c ∈ Ξ, Apart (Below c.2) (Below w))
    (hw' : ∀ c ∈ Ξ, Apart (Below c.2) (Below w')) :
    ∃ σ : SiteRelocation, σ.MovesBelow w w' ∧ ∀ c ∈ Ξ, σ.MovesBelow c.2 c.2 := by
  obtain ⟨σ, hσ, hk⟩ := exists_movesPlacement (Θ := [(.atom 0, w)]) (Θ' := [(.atom 0, w')]) rfl
    (List.pairwise_singleton _ _) (List.pairwise_singleton _ _) Ξ
    (List.forall_mem_cons.mpr ⟨hw, List.forall_mem_singleton.mpr hw'⟩)
  cases hσ with
  | cons _ h _ => exact ⟨σ, h, hk⟩

/-- **Two apart addresses are moved onto two others by a relocation that keeps a placement apart
from all four**, whatever the overlap of the two pairs. -/
theorem exists_movesBelow_two (hwv : Apart (Below w) (Below v)) (hwv' : Apart (Below w') (Below v'))
    (hw : ∀ c ∈ Ξ, Apart (Below c.2) (Below w)) (hv : ∀ c ∈ Ξ, Apart (Below c.2) (Below v))
    (hw' : ∀ c ∈ Ξ, Apart (Below c.2) (Below w')) (hv' : ∀ c ∈ Ξ, Apart (Below c.2) (Below v')) :
    ∃ σ : SiteRelocation, σ.MovesBelow w w' ∧ σ.MovesBelow v v' ∧
      ∀ c ∈ Ξ, σ.MovesBelow c.2 c.2 := by
  obtain ⟨σ, hσ, hk⟩ := exists_movesPlacement (Θ := [(.atom 0, w), (.atom 0, v)])
    (Θ' := [(.atom 0, w'), (.atom 0, v')]) rfl (List.pairwise_pair.mpr hwv)
    (List.pairwise_pair.mpr hwv') Ξ (List.forall_mem_cons.mpr ⟨hw, List.forall_mem_cons.mpr ⟨hv,
      List.forall_mem_cons.mpr ⟨hw', List.forall_mem_singleton.mpr hv'⟩⟩⟩)
  cases hσ with
  | cons _ h t =>
    cases t with
    | cons _ h' _ => exact ⟨σ, h, h', hk⟩

end Moving

/-! ## The cuts of members at two choices of addresses -/

section Independence

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w w' v v' w₀ v₀ : SequentVertex} {Γ Δ Γ₀ Δ₀ : Placement}
  {Φ Ψ : RawConstellation signature} {ρ₁ ρ₂ ρ₁' ρ₂' : SiteRelocation}

/-- **Two relocations of a member that put its formula at two addresses and its context at one
placement** differ by any relocation that moves the one address onto the other and keeps the
context. -/
theorem relocate_member_eq {C : Formula} {ρ ρ' σ : SiteRelocation}
    (hΦ : placed ((C, w₀) :: Γ₀) Φ) (h : MovesPlacement ρ ((C, w₀) :: Γ₀) ((C, w) :: Γ))
    (h' : MovesPlacement ρ' ((C, w₀) :: Γ₀) ((C, w') :: Γ)) (hσ : σ.MovesBelow w w')
    (hΓ : ∀ c ∈ Γ, σ.MovesBelow c.2 c.2) : σ.relocate (ρ.relocate Φ) = ρ'.relocate Φ := by
  rw [SiteRelocation.relocate_comp]
  exact (h.comp (.cons C hσ (.of_fixed hΓ))).relocate_eq h' hΦ.1.2

/-- **The argument.** A cut `F` at two addresses, of constellations with `A` at the first and `A^⊥`
at the second, does not depend on them, up to the sites of plain rays, when it commutes with
relocation up to these and is located at the conclusion, and some relocation moves the addresses and
keeps the contexts. -/
theorem independent_of_relocate
    {F : SequentVertex → SequentVertex → RawConstellation signature → RawConstellation signature →
      RawConstellation signature}
    (hσ : ∃ σ : SiteRelocation, σ.MovesBelow w w' ∧ σ.MovesBelow v v' ∧
      ∀ c ∈ Γ ++ Δ, σ.MovesBelow c.2 c.2)
    (hF : ∀ (σ : SiteRelocation) (X Y : RawConstellation signature), placed ((A, w) :: Γ) X →
      placed ((A.dual, v) :: Δ) Y → σ.MovesBelow w w' → σ.MovesBelow v v' →
        PlainSiteEquivalent (F w' v' (σ.relocate X) (σ.relocate Y)) (σ.relocate (F w v X Y)))
    (hl : ∀ X Y : RawConstellation signature, placed ((A, w) :: Γ) X →
      placed ((A.dual, v) :: Δ) Y → Located (placedSites (Γ ++ Δ)) (F w v X Y))
    (hΦ : placed ((A, w₀) :: Γ₀) Φ) (hΨ : placed ((A.dual, v₀) :: Δ₀) Ψ)
    (h₁ : MovesPlacement ρ₁ ((A, w₀) :: Γ₀) ((A, w) :: Γ))
    (h₂ : MovesPlacement ρ₂ ((A.dual, v₀) :: Δ₀) ((A.dual, v) :: Δ))
    (h₁' : MovesPlacement ρ₁' ((A, w₀) :: Γ₀) ((A, w') :: Γ))
    (h₂' : MovesPlacement ρ₂' ((A.dual, v₀) :: Δ₀) ((A.dual, v') :: Δ)) :
    PlainSiteEquivalent (F w v (ρ₁.relocate Φ) (ρ₂.relocate Ψ))
      (F w' v' (ρ₁'.relocate Φ) (ρ₂'.relocate Ψ)) := by
  obtain ⟨σ, hw, hv, hk⟩ := hσ
  have p₁ : placed ((A, w) :: Γ) (ρ₁.relocate Φ) := h₁.placed_iff.mpr hΦ
  have p₂ : placed ((A.dual, v) :: Δ) (ρ₂.relocate Ψ) := h₂.placed_iff.mpr hΨ
  have r := hF σ _ _ p₁ p₂ hw hv
  rw [relocate_member_eq hΦ h₁ h₁' hw fun c hc => hk c (List.mem_append_left _ hc),
    relocate_member_eq hΨ h₂ h₂' hv fun c hc => hk c (List.mem_append_right _ hc),
    (MovesPlacement.of_fixed hk).relocate_self (hl _ _ p₁ p₂)] at r
  exact r.symm

/-- **The frozen cut does not depend on the address of the cut formula**, up to the sites of plain
rays. Let `Φ` and `Ψ` be members with `A` at `w₀` and `A^⊥` at `v₀`. Relocate them in two ways: `ρ₁`
and `ρ₂` put both formulas at `w`, `ρ₁'` and `ρ₂'` at `w'`, and the contexts go to the same
placements `Γ` and `Δ`, apart from `w` and `w'`. Then the two frozen cuts are equivalent up to the
sites of plain rays. -/
theorem cut_independent (hΦ : placed ((A, w₀) :: Γ₀) Φ) (hΨ : placed ((A.dual, v₀) :: Δ₀) Ψ)
    (h₁ : MovesPlacement ρ₁ ((A, w₀) :: Γ₀) ((A, w) :: Γ))
    (h₂ : MovesPlacement ρ₂ ((A.dual, v₀) :: Δ₀) ((A.dual, w) :: Δ))
    (h₁' : MovesPlacement ρ₁' ((A, w₀) :: Γ₀) ((A, w') :: Γ))
    (h₂' : MovesPlacement ρ₂' ((A.dual, v₀) :: Δ₀) ((A.dual, w') :: Δ))
    (hw : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below w))
    (hw' : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below w')) :
    PlainSiteEquivalent
      (frozenCut hMGU (formulaSites A w) (ρ₁.relocate Φ) (ρ₂.relocate Ψ))
      (frozenCut hMGU (formulaSites A w') (ρ₁'.relocate Φ) (ρ₂'.relocate Ψ)) := by
  obtain ⟨σ, hσ, hk⟩ := exists_movesBelow_one hw hw'
  refine independent_of_relocate (F := fun w _ X Y => frozenCut hMGU (formulaSites A w) X Y)
    ⟨σ, hσ, hσ, hk⟩ (fun τ X Y hX hY hτ _ => ?_)
    (fun _ _ hX hY => located_frozenCut_members hMGU hX hY) hΦ hΨ h₁ h₂ h₁' h₂'
  have h := frozenCut_relocate_sites hMGU (ρ := τ) (L := formulaSites A w) hX.1.2 hY.1.2
  rwa [SiteRelocation.imageSites_formulaSites A hτ] at h

/-- **The wired cut does not depend on its two addresses**, up to the sites of plain rays. Let `Φ`
and `Ψ` be members with `A` at `w₀` and `A^⊥` at `v₀`. Relocate them in two ways: `ρ₁` and `ρ₂` put
the formulas at `w` and `v`, `ρ₁'` and `ρ₂'` at `w'` and `v'`, and the contexts go to the same
placements `Γ` and `Δ`, each pair of addresses apart, and apart from the contexts. Then the two
wired cuts are equivalent up to the sites of plain rays. -/
theorem wiredCut_independent (hΦ : placed ((A, w₀) :: Γ₀) Φ) (hΨ : placed ((A.dual, v₀) :: Δ₀) Ψ)
    (h₁ : MovesPlacement ρ₁ ((A, w₀) :: Γ₀) ((A, w) :: Γ))
    (h₂ : MovesPlacement ρ₂ ((A.dual, v₀) :: Δ₀) ((A.dual, v) :: Δ))
    (h₁' : MovesPlacement ρ₁' ((A, w₀) :: Γ₀) ((A, w') :: Γ))
    (h₂' : MovesPlacement ρ₂' ((A.dual, v₀) :: Δ₀) ((A.dual, v') :: Δ))
    (hwv : Apart (Below w) (Below v)) (hwv' : Apart (Below w') (Below v'))
    (hw : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below w))
    (hv : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below v))
    (hw' : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below w'))
    (hv' : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below v')) :
    PlainSiteEquivalent (wiredCut hMGU A w v (ρ₁.relocate Φ) (ρ₂.relocate Ψ))
      (wiredCut hMGU A w' v' (ρ₁'.relocate Φ) (ρ₂'.relocate Ψ)) :=
  independent_of_relocate (F := wiredCut hMGU A)
    (exists_movesBelow_two hwv hwv' hw hv hw' hv')
    (fun _ _ _ hX hY hσ hσ' => wiredCut_relocate_sites hMGU hX.1.2 hY.1.2 hσ hσ')
    (fun _ _ hX hY => located_wiredCut_members hMGU hwv hX hY) hΦ hΨ h₁ h₂ h₁' h₂'

/-- **Nor does the executed wired cut.** -/
theorem exWiredCut_independent (hΦ : placed ((A, w₀) :: Γ₀) Φ)
    (hΨ : placed ((A.dual, v₀) :: Δ₀) Ψ)
    (h₁ : MovesPlacement ρ₁ ((A, w₀) :: Γ₀) ((A, w) :: Γ))
    (h₂ : MovesPlacement ρ₂ ((A.dual, v₀) :: Δ₀) ((A.dual, v) :: Δ))
    (h₁' : MovesPlacement ρ₁' ((A, w₀) :: Γ₀) ((A, w') :: Γ))
    (h₂' : MovesPlacement ρ₂' ((A.dual, v₀) :: Δ₀) ((A.dual, v') :: Δ))
    (hwv : Apart (Below w) (Below v)) (hwv' : Apart (Below w') (Below v'))
    (hw : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below w))
    (hv : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below v))
    (hw' : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below w'))
    (hv' : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below v')) :
    PlainSiteEquivalent (exWiredCut hMGU A w v (ρ₁.relocate Φ) (ρ₂.relocate Ψ))
      (exWiredCut hMGU A w' v' (ρ₁'.relocate Φ) (ρ₂'.relocate Ψ)) :=
  independent_of_relocate (F := exWiredCut hMGU A)
    (exists_movesBelow_two hwv hwv' hw hv hw' hv')
    (fun _ _ _ hX hY hσ hσ' => exWiredCut_relocate_sites hMGU hX.1.2 hY.1.2 hσ hσ')
    (fun _ _ hX hY => located_exWiredCut_members hMGU hwv hX hY) hΦ hΨ h₁ h₂ h₁' h₂'

/-- **In particular, membership does not depend on the addresses.** -/
theorem wiredCut_mem_independent (hΦ : placed ((A, w₀) :: Γ₀) Φ)
    (hΨ : placed ((A.dual, v₀) :: Δ₀) Ψ)
    (h₁ : MovesPlacement ρ₁ ((A, w₀) :: Γ₀) ((A, w) :: Γ))
    (h₂ : MovesPlacement ρ₂ ((A.dual, v₀) :: Δ₀) ((A.dual, v) :: Δ))
    (h₁' : MovesPlacement ρ₁' ((A, w₀) :: Γ₀) ((A, w') :: Γ))
    (h₂' : MovesPlacement ρ₂' ((A.dual, v₀) :: Δ₀) ((A.dual, v') :: Δ))
    (hwv : Apart (Below w) (Below v)) (hwv' : Apart (Below w') (Below v'))
    (hw : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below w))
    (hv : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below v))
    (hw' : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below w'))
    (hv' : ∀ c ∈ Γ ++ Δ, Apart (Below c.2) (Below v')) {Θ : Placement} :
    placed Θ (wiredCut hMGU A w v (ρ₁.relocate Φ) (ρ₂.relocate Ψ)) ↔
      placed Θ (wiredCut hMGU A w' v' (ρ₁'.relocate Φ) (ρ₂'.relocate Ψ)) :=
  (wiredCut_independent hMGU hΦ hΨ h₁ h₂ h₁' h₂' hwv hwv' hw hv hw' hv').placed_iff

end Independence

end TranscendentalSyntax.MLL.LocalisedStellar
