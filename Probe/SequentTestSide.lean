import Experiments.LocalisedStellar.Completeness

/-!
# Probe (research only, #58 C3): every member of a sequent is a test side

Stage 1 of the formula-associativity probes (branch `research/c3-v0-formula-associativity`): step
(A1, A2) of the study (#58 issuecomment-7124715434, §5), for every member of the interpretation of
an apart placement, so for every member of `⟦⊢ Γ⟧ᵒ`, not only for linking vehicles.

- `placed_testSide`, `sequent_testSide`. A member `Φ` of `placed Θ` is a test side at
  `placedSites Θ` for the test signs `fun ℓ => !placedSign Θ ℓ`. That is `TestSide`'s exact
  strength: at each site `ℓ`, at most one ray of `Φ` of the member sign `placedSign Θ ℓ`
  (`placed_memberSign_unique`), and that ray unifies with none of `Φ`'s rays of the opposite sign at
  `ℓ` (`placed_memberSign_free`). Rays of `Φ` of the test sign are neither excluded nor bounded in
  number by it.
- The proof. The generic adapted test of the placement (`placedAdaptedTest`, a test of it by
  `placedAdaptedTest_mem_placedTests`) is a generic side, with a ray of variable payload, of the
  test sign, at every site (`GenericSide.cover`). Two member-sign rays of `Φ` at one site, or one
  such ray unifying with an opposite-sign ray of `Φ` there, would give a ray two partners in
  `G ⊎ Φ` (`testSide_of_atMostOnePartner`), against the linear base that `Orthogonal` asks of
  `G ⊎ Φ`.
- No hypothesis `Γ ≠ []` is needed: on the empty placement the sites are empty, `Φ` is located at
  no site, and the conditions are vacuous.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. No `hMGU` is used.
-/

namespace TranscendentalSyntax.MLL.ProbeFormulaAssociativity

open SourceStellar LocalisedStellar

/-- **Stage 1, (A1, A2), for an apart placement.** Every member of `placed Θ` is a test side at the
placement's sites, for the test signs: at each site at most one ray of the member sign, unifying
with none of its own opposite-sign rays there. -/
theorem placed_testSide {Θ : Placement} (hΘ : PlacedApart Θ) {Φ : RawConstellation signature}
    (h : placed Θ Φ) : TestSide Φ (placedSites Θ) (fun ℓ => !placedSign Θ ℓ) := by
  obtain ⟨gG, -, -⟩ := placedAdaptedTest_sides (fun _ => false) Θ hΘ
  have hO := h.2 _ (placedAdaptedTest_mem_placedTests (fun _ => false) Θ)
  exact testSide_of_atMostOnePartner gG.vehicleSide
    (fun ℓ hℓ => by
      obtain ⟨k, p, v, hv⟩ := gG.cover ℓ hℓ
      exact ⟨k, p, _, hv, unifiable_var v⟩)
    h.1.2 hO.1.1.2.1

/-- **Stage 1, (A1, A2), for a sequent.** Every member of `⟦⊢ Γ⟧ᵒ` is a test side at the sites of
`⊢ Γ`, for the test signs of its root placement. -/
theorem sequent_testSide {Γ : List Formula} {Φ : RawConstellation signature} (h : sequent Γ Φ) :
    TestSide Φ (placedSites (rootPlacement Γ 0)) (fun ℓ => !placedSign (rootPlacement Γ 0) ℓ) :=
  placed_testSide (rootPlacement_apart Γ 0) h

/-- **(A1), unfolded**: two rays of a member of `placed Θ` of the member sign at one site are one
ray. -/
theorem placed_memberSign_unique {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ : RawConstellation signature} (h : placed Θ Φ) {ℓ : StableSite} {k p k' p' : Nat}
    {t t' : Term signature} (ht : Φ.rayRef k p = some (siteRay (placedSign Θ ℓ) ℓ t))
    (ht' : Φ.rayRef k' p' = some (siteRay (placedSign Θ ℓ) ℓ t')) : (k, p) = (k', p') :=
  (placed_testSide hΘ h).uniq (ℓ := ℓ) (by rw [Bool.not_not]; exact ht)
    (by rw [Bool.not_not]; exact ht')

/-- **(A2), unfolded**: a ray of a member of `placed Θ` of the member sign at a site unifies with
none of the member's rays of the opposite sign there. -/
theorem placed_memberSign_free {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ : RawConstellation signature} (h : placed Θ Φ) {ℓ : StableSite} {k p k' p' : Nat}
    {t s : Term signature} (ht : Φ.rayRef k p = some (siteRay (placedSign Θ ℓ) ℓ t))
    (hs : Φ.rayRef k' p' = some (siteRay (!placedSign Θ ℓ) ℓ s)) : ¬ Unifiable t s :=
  (placed_testSide hΘ h).free (ℓ := ℓ) (by rw [Bool.not_not]; exact ht) hs

end TranscendentalSyntax.MLL.ProbeFormulaAssociativity
