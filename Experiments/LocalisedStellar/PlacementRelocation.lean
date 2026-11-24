import Experiments.LocalisedStellar.Representation
import Experiments.LocalisedStellar.SubtreeExchange
import Experiments.LocalisedStellar.Soundness

/-!
# The localised stellar model: relocating a placement

A relocation that moves the subtree below each address of a placement sends its interpretation onto
that of the placement at the new addresses, in the localised stellar model ((V0) in #58, C3). Like
the rest of the model, this is an experimental alternative in the blueprint's sense (role X), not
ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it proves.**
- *Placements moved* (`MovesPlacement`): the same formulas in the same order, with the subtree below
  each address moved onto that below its new one. Then the sites, the tests and the interpretation
  of the first go onto those of the second (`MovesPlacement.imageSites`,
  `MovesPlacement.image_placedTests`, `MovesPlacement.image_placed`), and a relocated constellation
  is a member at the second exactly when the constellation is one at the first
  (`MovesPlacement.placed_iff`).
- *Two apart addresses are the images of the roots* `(0, [])` and `(1, [])`
  (`exists_movesBelow_pair`), by a shift to two fresh conclusions and two exchanges of subtrees,
  each of which keeps the subtree of the other (`swapReloc_movesBelow_self`, `movesBelow_comp`).

The equalities are of pre-behaviours, with the relocation acting by `SiteRelocation.relocate`.

**The proof.** The naturality of the interpretation of formulas (`interp_reloc`), of relative
negation (`image_neg`) and of the pre-tensor, formula by formula.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Items 6–8 [H1, H2]: relative negation and the interpretation of formulas, relocated.
- Item 9: the tests and the interpretation of placements.
The other items are used only through these.

**Changes from the research proofs.** `MovesPlacement` is the `Moves` of the second probe below. The
first has the images for a map of the addresses, where this module has them for `MovesPlacement`;
`exists_movesBelow_pair` is its `exists_reloc_pair`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. No most general unifiers (`hMGU`) are used.

**Not here.** What a relocation does to a frozen cut. Up to presentation alone the two do not
commute, since the frozen rays keep the old sites as plain terms (`not_frozenContraction_relocate`,
not promoted here). Statements of the research probes `Probe/CutWiringMembership.lean` and
`Probe/FrozenCutRelocation.lean` (its `Moves`), of branch `research/c3-v0-formula-associativity`,
unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Placements moved by a relocation -/

section Moves

variable {ρ : SiteRelocation} {Θ Θ' : Placement}

/-- **`ρ` moves the placement `Θ` onto `Θ'`**: the same formulas in the same order, with the subtree
below each address moved onto that below its new one. -/
inductive MovesPlacement (ρ : SiteRelocation) : Placement → Placement → Prop where
  /-- The empty placement. -/
  | nil : MovesPlacement ρ [] []
  /-- One formula more. -/
  | cons (C : Formula) {w w' : SequentVertex} (h : ρ.MovesBelow w w') {Θ Θ' : Placement}
      (t : MovesPlacement ρ Θ Θ') : MovesPlacement ρ ((C, w) :: Θ) ((C, w') :: Θ')

/-- **The tests of a formula, relocated**, when its subtree is moved. -/
theorem image_tests_movesBelow (C : Formula) {w w' : SequentVertex} (h : ρ.MovesBelow w w') :
    PreBehaviour.image ρ.relocate (tests C w) = tests C w' := by
  unfold tests
  rw [← image_neg (formulaSites C w) (fun Φ hΦ => (interp_sub C w Φ hΦ).sitePrefixed),
    SiteRelocation.imageSites_formulaSites C h, ← interp_reloc C h]

/-- **The sites of a placement, relocated.** -/
theorem MovesPlacement.imageSites (h : MovesPlacement ρ Θ Θ') :
    ρ.imageSites (placedSites Θ) = placedSites Θ' := by
  induction h with
  | nil =>
      funext ℓ
      exact propext ⟨fun ⟨_, ⟨c, hc, _⟩, _⟩ => absurd hc List.not_mem_nil,
        fun ⟨c, hc, _⟩ => absurd hc List.not_mem_nil⟩
  | cons C hw _ ih =>
      rw [placedSites_cons, placedSites_cons, SiteRelocation.imageSites_sitesUnion,
        SiteRelocation.imageSites_formulaSites C hw, ih]

/-- **The tests of a placement, relocated.** -/
theorem MovesPlacement.image_placedTests (h : MovesPlacement ρ Θ Θ') :
    PreBehaviour.image ρ.relocate (placedTests Θ) = placedTests Θ' := by
  induction h with
  | nil =>
      funext Φ
      refine propext ⟨?_, ?_⟩
      · rintro ⟨Ψ, rfl, rfl⟩
        rfl
      · rintro rfl
        exact ⟨_, rfl, rfl⟩
  | cons C hw _ ih =>
      show PreBehaviour.image ρ.relocate ((tests C _).pretensor (placedTests _)) =
        (tests C _).pretensor (placedTests _)
      rw [PreBehaviour.image_pretensor (SiteRelocation.relocate_disjointUnion ρ),
        image_tests_movesBelow C hw, ih]

/-- **The interpretation of a placement, relocated**: if `ρ` moves `Θ` onto `Θ'`, it sends the
interpretation of `Θ` onto that of `Θ'`. -/
theorem MovesPlacement.image_placed (h : MovesPlacement ρ Θ Θ') :
    PreBehaviour.image ρ.relocate (placed Θ) = placed Θ' := by
  unfold placed
  rw [← image_neg (placedSites Θ) (fun Φ hΦ =>
      SitePrefixed.of_objective (placedTests_located Θ hΦ).objective), h.imageSites,
    h.image_placedTests]

/-- **A relocated member is a member**, at the moved placement, and conversely. -/
theorem MovesPlacement.placed_iff (h : MovesPlacement ρ Θ Θ') {Φ : RawConstellation signature} :
    placed Θ' (ρ.relocate Φ) ↔ placed Θ Φ := by
  rw [← h.image_placed]
  exact ⟨fun ⟨Ψ, hΨ, e⟩ => ρ.relocate_injective e ▸ hΨ, fun hΦ => ⟨Φ, hΦ, rfl⟩⟩

end Moves

/-! ## Two apart addresses as the images of the roots -/

section Pair

/-- **Relocations that move subtrees, in turn.** -/
theorem movesBelow_comp {ρ ρ' : SiteRelocation} {w w' w'' : SequentVertex}
    (h : ρ.MovesBelow w w') (h' : ρ'.MovesBelow w' w'') : (ρ'.comp ρ).MovesBelow w w'' :=
  fun π => by
    show ρ'.map (ρ.map _) = _
    rw [h π, h' π]

/-- **The exchange of two subtrees keeps a subtree apart from both.** -/
theorem swapReloc_movesBelow_self {p q u : SequentVertex} (hp : Apart (Below u) (Below p))
    (hq : Apart (Below u) (Below q)) : (swapReloc p q).MovesBelow u u := fun π => by
  by_cases h : Apart (Below p) (Below q)
  · exact swapReloc_fix h (hp _ (below_address π)) (hq _ (below_address π))
  · exact ite_eq_right h

/-- **Two apart addresses are the images of the roots** `(0, [])` and `(1, [])` under a relocation
that moves their subtrees: a shift to two fresh conclusions, then the exchange of each with its
target. -/
theorem exists_movesBelow_pair {v v' : SequentVertex} (hap : Apart (Below v) (Below v')) :
    ∃ ρ : SiteRelocation, ρ.MovesBelow (0, []) v ∧ ρ.MovesBelow (1, []) v' := by
  have ne : ∀ {u u' : SequentVertex}, u.1 ≠ u'.1 → Apart (Below u) (Below u') :=
    fun hne _ h₁ h₂ => hne ((index_of_below h₁).symm.trans (index_of_below h₂))
  let s : SequentVertex := (max v.1 v'.1 + 1, [])
  let s' : SequentVertex := (max v.1 v'.1 + 2, [])
  have hv : Apart (Below s) (Below v) := ne (show max v.1 v'.1 + 1 ≠ v.1 by omega)
  have hv' : Apart (Below s') (Below v') := ne (show max v.1 v'.1 + 2 ≠ v'.1 by omega)
  -- the shift moves the roots to the fresh conclusions, and each exchange keeps the other pair
  have m₀ : (SiteRelocation.shift s.1).MovesBelow (0, []) s := fun π => by
    show StableSite.address (0 + s.1, [] ++ π) = StableSite.address (s.1, [] ++ π)
    rw [Nat.zero_add]
  have m₁ : (SiteRelocation.shift s.1).MovesBelow (1, []) s' := fun π => by
    show StableSite.address (1 + s.1, [] ++ π) = StableSite.address (s'.1, [] ++ π)
    rw [show 1 + s.1 = s'.1 from Nat.add_comm 1 _]
  exact ⟨(swapReloc s' v').comp ((swapReloc s v).comp (SiteRelocation.shift s.1)),
    movesBelow_comp (movesBelow_comp m₀ (swapReloc_movesBelow hv))
      (swapReloc_movesBelow_self (ne (show v.1 ≠ max v.1 v'.1 + 2 by omega)) hap),
    movesBelow_comp (movesBelow_comp m₁ (swapReloc_movesBelow_self
      (ne (show max v.1 v'.1 + 2 ≠ max v.1 v'.1 + 1 by omega))
      (ne (show max v.1 v'.1 + 2 ≠ v.1 by omega)))) (swapReloc_movesBelow hv')⟩

end Pair

end TranscendentalSyntax.MLL.LocalisedStellar
