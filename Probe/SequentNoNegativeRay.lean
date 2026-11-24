import Experiments.LocalisedStellar.BalancedCompleteness
import Probe.SequentTestSide

/-!
# Probe (research only, #58 C3): no negative ray at a positive leaf, for every sequent member

Stage 2 of the formula-associativity probes (branch `research/c3-v0-formula-associativity`): step
(A3) of the study (#58 issuecomment-7124715434, §5), `LocalisedStellar.no_negativeRay_at_atom` for
every member of the interpretation of an apart placement, so of `⟦⊢ Γ⟧ᵒ`.

- `placed_no_negativeRay_at_atom`, `sequent_no_negativeRay_at_atom`. A member of `placed Θ`
  carries no negative ray at a leaf of a positive literal `Xᵢ` of a formula of `Θ`.
- The proof is that of `no_negativeRay_at_atom`, with stage 1 (`placed_testSide`) in place of its
  only vehicle-specific input, `oneLinkingVehicle_testSide`: `no_wrongSign_ray`, with the one-off
  tests of `exists_payloadChange_placedTests` (a generic sequent test, its payload changes with two
  distinct ground payloads `i·r`, `i·(l·r)` at the leaf, and their extensions) as the family, all
  tests of the placement.
- So the linking hypothesis of `no_negativeRay_at_atom` is not needed
  (`no_negativeRay_at_atom_of_sequent`).
- At a leaf of a negative literal nothing is claimed: a member may carry a positive ray there,
  which no test sees (`LocalisedStellar.negLeavesLinking_mem_sequent`, whose member carries
  `+u(X)` at the negative leaf `u`).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. No `hMGU` is used.
-/

namespace TranscendentalSyntax.MLL.ProbeFormulaAssociativity

open SourceStellar LocalisedStellar

/-- **Stage 2, (A3), for an apart placement.** A member of `placed Θ` carries no negative ray at a
leaf `v` of a positive literal `Xᵢ` of a formula `C` of `Θ` (so `v` is a leaf of `Xᵢ^⊥` in `C^⊥`).
The proof of `no_negativeRay_at_atom`, with `placed_testSide` for `oneLinkingVehicle_testSide`. -/
theorem placed_no_negativeRay_at_atom {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ : RawConstellation signature} (h : placed Θ Φ) {C : Formula} {w : SequentVertex}
    (hc : (C, w) ∈ Θ) {v : StableSite} {i : Nat} (hi : NegAtomAt C.dual w v i) {k p : Nat}
    {q : Term signature} (hq : Φ.rayRef k p = some (siteRay false v q)) : False := by
  have hv : formulaSites C w v := by
    rw [← formulaSites_dual]; exact formulaSites_of_negAtomAt hi
  have hσ : (!placedSign Θ v) = false := by
    rw [placedSign_eq_leafSign hΘ hc hv]
    exact eq_false_of_negAtomAt C.dual w (hasLeafSigns_dual C w) v i hi
  refine no_wrongSign_ray (S := placedSites Θ) (σ := fun ℓ => !placedSign Θ ℓ)
    (placed_testSide hΘ h)
    (ground_dot_indexTerm i (ground_indexTerm 0)) (ground_dot_indexTerm i (ground_indexTerm 1))
    (plainTerm_dot_indexTerm i (plainTerm_indexTerm 0))
    (plainTerm_dot_indexTerm i (plainTerm_indexTerm 1)) (dot_indexTerm_zero_ne_one i)
    (fun m hm => ?_) (show _ = some (siteRay ((fun ℓ => !placedSign Θ ℓ) v) v q) by
        show _ = some (siteRay (!placedSign Θ v) v q)
        rw [hσ]; exact hq)
  obtain ⟨c, gc, pc, rfl⟩ := exists_ground_eq_dot_indexTerm hm
  obtain ⟨G, W, k₀, p₀, mG, gG, mW, vW, oW, ext⟩ :=
    exists_payloadChange_placedTests Θ hΘ hc hi gc pc
  have hsign : (!(fun ℓ => !placedSign Θ ℓ) v) = true := by
    simp only [hσ, Bool.not_false]
  refine ⟨G, W, k₀, p₀, gG, h.2 _ mG, vW, oW, h.2 _ mW, fun q' pq' gq' hne' => ?_⟩
  rw [hsign]
  exact h.2 _ (ext q' pq' gq' hne')

/-- **Stage 2, (A3), for a sequent.** A member of `⟦⊢ Γ⟧ᵒ` carries no negative ray at a leaf of a
positive literal. -/
theorem sequent_no_negativeRay_at_atom {Γ : List Formula} {Φ : RawConstellation signature}
    (h : sequent Γ Φ) {x : SequentVertex} {i : Nat} (hx : IsVertex Γ x (.atom i)) {k p : Nat}
    {q : Term signature} (hq : Φ.rayRef k p = some (siteRay false (.address x) q)) : False := by
  obtain ⟨B, hB, hat⟩ := hx
  have hc := mem_rootPlacement_of (Γ := Γ) 0 x.1 hB
  rw [Nat.zero_add] at hc
  have hi : NegAtomAt B.dual (x.1, []) (.address x) i := by
    have := negAtomAt_dual_of_at B (x.1, []) x.2 hat
    simpa using this
  exact placed_no_negativeRay_at_atom (rootPlacement_apart Γ 0) h hc hi hq

/-- **`no_negativeRay_at_atom` without its linking hypothesis**: the polarised vehicle of any list
of links, if it is a member of `⟦⊢ Γ⟧ᵒ`, carries no negative ray at a leaf of a positive literal. -/
theorem no_negativeRay_at_atom_of_sequent {Γ : List Formula} {L : Links}
    (h : sequent Γ (oneLinkingVehicle L)) {x : SequentVertex} {i : Nat}
    (hx : IsVertex Γ x (.atom i)) {k p : Nat} {q : Term signature}
    (hq : (oneLinkingVehicle L).rayRef k p = some (siteRay false (.address x) q)) : False :=
  sequent_no_negativeRay_at_atom h hx hq

end TranscendentalSyntax.MLL.ProbeFormulaAssociativity
