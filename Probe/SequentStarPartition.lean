import Experiments.LocalisedStellar.Soundness
import Probe.SequentHoldsSite

/-!
# Probe (research only, #58 C3): the star partition of a sequent member

Stage 7 of the formula-associativity probes (branch `research/c3-v0-formula-associativity`). The
star partition of a member `Φ` of `placed Θ` (`Θ` apart and nonempty), for the member signs, is
orthogonal (`Tree N`) to every union of witness partitions of the duals of the placement's
formulas. This is #378's `tests_starPartition_orth`, and the second component of #379's
`member_facts`, at placement generality.

- The family (`DualWitFamily Θ`): the unions `⋃ᵢ Wᵢ` of one witness partition `Wᵢ ∈ W(Cᵢ^⊥)` at
  `wᵢ` for each `(Cᵢ, wᵢ) ∈ Θ`, ending with the empty partition, as the library's `TestFamily`
  ends. The library has no placement family of witness partitions (its `TestFamily` is the family
  of test partitions, orthogonals of witness partitions), so it is defined here. It is inhabited
  for every placement (`exists_dualWitFamily`), so the orthogonality below is not vacuous.
- Realisation (`exists_placedTests_genericSide_of_dualWitFamily`). Each `Wᵢ` is the star partition
  of a generic member of `Cᵢ^⊥` (`exists_formulaWitness_starPartition`), which is a test of `Cᵢ`
  (`interp_dual`); their union with `∅` is a generic test `G` of the placement, whose star
  partition for the test signs is `⋃ᵢ Wᵢ`.
- The orthogonality (`placed_starPartition_orth`, `sequent_starPartition_orth`). `Φ` is a test side
  for the test signs (stage 1) orthogonal to `G`, so `G ⊎ Φ` is a tree (`GenericSide.frame_tree`),
  and site-matched (`GenericSide.siteMatched`); the tree goes up to the partitions
  (`SiteMatched.forest`, `SiteMatched.connected`), and `G`'s ray at a site of the placement gives
  the vertex. `N` bounds the keys of the placement's sites (`SitePartition.placed_keys_bounded`
  gives one); below the keys the incidence constellation loses links
  (`PartitionOrthogonalityExamples.double_tree_below_keys`, in `Calibration`).
- `Θ ≠ []` is needed (`not_orth_dualWitFamily_nil`): on the empty placement the family is the
  empty partition, and the empty star of the empty sequent (stage 6) has the empty star
  partition, so their incidence multigraph has no vertex.

Nothing here composes partitions or proves a partition tree for placements.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. No `hMGU` is used.
-/

namespace TranscendentalSyntax.MLL.ProbeFormulaAssociativity

open SourceStellar LocalisedStellar
open SitePartition (Part Tree Orth Wit)

/-! ## The witness partitions of the duals of a placement's formulas -/

section Family

/-- **The unions of witness partitions of the duals of a placement's formulas**: one partition
`Wᵢ ∈ W(Cᵢ^⊥)` at `wᵢ` for each formula `(Cᵢ, wᵢ)`, ending with the empty partition. -/
def DualWitFamily : Placement → Part → Prop
  | [] => fun W => W = SitePartition.empty
  | (C, w) :: Θ => fun W =>
      ∃ W₁ W₂, Wit C.dual w W₁ ∧ DualWitFamily Θ W₂ ∧ W = SitePartition.union W₁ W₂

/-- **The family is inhabited**, for every placement: every formula has a witness partition
(`SitePartition.wit_nonempty`). So stage 7 is not vacuous. -/
theorem exists_dualWitFamily : ∀ Θ : Placement, ∃ W, DualWitFamily Θ W
  | [] => ⟨SitePartition.empty, rfl⟩
  | (C, w) :: Θ => by
      obtain ⟨W₁, h₁⟩ := SitePartition.wit_nonempty C.dual w
      obtain ⟨W₂, h₂⟩ := exists_dualWitFamily Θ
      exact ⟨_, W₁, W₂, h₁, h₂, rfl⟩

/-- **Every such union is the star partition of a generic test of the placement**, for the test
signs. -/
theorem exists_placedTests_genericSide_of_dualWitFamily : ∀ (Θ : Placement), PlacedApart Θ →
    ∀ {W : Part}, DualWitFamily Θ W →
      ∃ G : RawConstellation signature, placedTests Θ G ∧
        GenericSide G (placedSites Θ) (fun ℓ => !placedSign Θ ℓ) ∧
        starPartition G (fun ℓ => !placedSign Θ ℓ) = W
  | [], h, _, hW => by
      change _ = SitePartition.empty at hW
      subst hW
      exact ⟨emptyConstellation signature, rfl,
        (placedAdaptedTest_sides (fun _ => false) [] h).1, starPartition_empty _⟩
  | (C, w) :: Θ, h, _, ⟨W₁, W₂, h₁, h₂, e⟩ => by
      subst e
      obtain ⟨G₂, m₂, g₂, e₂⟩ := exists_placedTests_genericSide_of_dualWitFamily Θ h.tail h₂
      obtain ⟨G₁, hw₁, e₁⟩ :=
        exists_formulaWitness_starPartition C.dual w (hasLeafSigns_dual C w) h₁
      obtain ⟨m₁, g₁⟩ :=
        (interface_interp_of_hasLeafSigns C.dual w (hasLeafSigns_dual C w)).generic hw₁
      rw [interp_dual] at m₁
      rw [formulaSites_dual] at g₁
      have apart : ∀ ℓ, formulaSites C w ℓ → placedSites Θ ℓ → False :=
        fun ℓ h₁ h₂ => formulaSites_apart_placed h.head ℓ h₁ h₂
      have s₁ : ∀ ℓ, formulaSites C w ℓ → (!leafSign C w ℓ) = !placedSign ((C, w) :: Θ) ℓ :=
        fun ℓ hℓ => by rw [placedSign_eq_leafSign h List.mem_cons_self hℓ]
      have s' : ∀ ℓ, placedSites Θ ℓ → (!placedSign Θ ℓ) = !placedSign ((C, w) :: Θ) ℓ :=
        fun ℓ hℓ => by rw [placedSign_cons_of_placedSites h hℓ]
      refine ⟨G₁.disjointUnion G₂, ⟨G₁, G₂, m₁, m₂, rfl⟩, ?_, ?_⟩
      · rw [placedSites_cons]
        exact (g₁.congr s₁).union (g₂.congr s') apart
      · rw [starPartition_disjointUnion,
          starPartition_congr m₁.1.2 (s := fun ℓ => !placedSign ((C, w) :: Θ) ℓ)
            (s' := fun ℓ => !leafSign C w ℓ) (fun ℓ hℓ => (s₁ ℓ hℓ).symm),
          starPartition_congr (placedTests_located Θ m₂)
            (s := fun ℓ => !placedSign ((C, w) :: Θ) ℓ) (s' := fun ℓ => !placedSign Θ ℓ)
            (fun ℓ hℓ => (s' ℓ hℓ).symm), e₁, e₂]

end Family

/-! ## Stage 7: the member's star partition is orthogonal to the family -/

section Orthogonal

/-- **Stage 7, for an apart nonempty placement.** For every `N` bounding the keys of the
placement's sites, the star partition of a member of `placed Θ`, for the member signs, is
orthogonal to every union of witness partitions of the duals of the placement's formulas. -/
theorem placed_starPartition_orth {Θ : Placement} (hΘ : PlacedApart Θ) (hne : Θ ≠ []) {N : Nat}
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {Φ : RawConstellation signature}
    (h : placed Θ Φ) : Orth N (DualWitFamily Θ) (starPartition Φ (placedSign Θ)) := by
  intro W hW
  obtain ⟨G, mG, gG, e⟩ := exists_placedTests_genericSide_of_dualWitFamily Θ hΘ hW
  have hpre := placed_testSide hΘ h
  obtain ⟨hac, hreach⟩ := gG.frame_tree hpre (h.2 G mG)
  have H := gG.siteMatched hpre hN
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_placedSites_of_ne_nil hne
  obtain ⟨g, q, v, hgq⟩ := gG.cover ℓ₀ hℓ₀
  have hP : starPartition Φ (fun ℓ => !(fun ℓ => !placedSign Θ ℓ) ℓ) =
      starPartition Φ (placedSign Θ) := by
    simp only [Bool.not_not]
  rw [← e, ← hP]
  exact ⟨H.forest hac, H.connected hreach, ⟨ℓ₀, .inl (starPartition_self ⟨q, .var v, hgq⟩)⟩⟩

/-- **Stage 7, for a nonempty sequent**, at its root placement. -/
theorem sequent_starPartition_orth {Γ : List Formula} (hne : Γ ≠ []) {N : Nat}
    (hN : ∀ ℓ, placedSites (rootPlacement Γ 0) ℓ → ℓ.key < N) {Φ : RawConstellation signature}
    (h : sequent Γ Φ) :
    Orth N (DualWitFamily (rootPlacement Γ 0)) (starPartition Φ (placedSign (rootPlacement Γ 0))) :=
  placed_starPartition_orth (rootPlacement_apart Γ 0) (rootPlacement_ne_nil hne 0) hN h

/-- **`Θ ≠ []` is needed**: the empty star, a member of the empty sequent, has a star partition
orthogonal to no member of the empty placement's family, for any `N`. -/
theorem not_orth_dualWitFamily_nil (N : Nat) :
    ¬ Orth N (DualWitFamily (rootPlacement [] 0))
      (starPartition (emptyStar : RawConstellation signature) (placedSign (rootPlacement [] 0))) :=
  fun ho => by
    obtain ⟨x, hx⟩ := (ho SitePartition.empty rfl).nonempty
    rcases hx with hx | ⟨_, ⟨_, _, h⟩, -⟩
    · exact hx
    · rw [emptyStar_rayRef] at h; cases h

end Orthogonal

end TranscendentalSyntax.MLL.ProbeFormulaAssociativity
