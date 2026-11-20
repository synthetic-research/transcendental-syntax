import Calibration.AxiomRealisationExamples
import TranscendentalSyntax.LocatedCut

/-!
# A free ray outlives the cut: #303's `posBasis`

A calibration of `LocatedCut` (#58, C3, gate 3), in #292's linear base at the stable sites
(counting classes), on the library's ray-injective execution, which ES2022 Def 2.16 does not ask
for, under `hMGU`. A reconstruction (#58's evidence label 6), with the readings of `LocatedCut`
and `LocatedBasis`. `s₀` and `s₁` are the address sites of `(0, ε)` and `(1, ε)`, and
`Φ = [+s₀(X)]`, a member of #303's adequate atomic behaviour `P_{s₀}` (`positive_single`).

- **The cut of `⊢ X₀` against `⊢ X₀^⊥` is not in `⟦⊢⟧`** (`cut_fails`): `Φ ∈ ⟦⊢ X₀⟧`,
  `∅ ∈ ⟦⊢ X₀^⊥⟧`, and `Ex(Φ ⊎ ∅)` is not in `⟦⊢⟧`, the empty-site neutral object. The two
  sequents put their one conclusion at `(0, ε)`, so they meet at `s₀` with no cut constellation;
  `+s₀(X)` has no partner and stays.
- **The located Prop 5.23 fails** (`limp_fails`): `∅ ∈ P_{s₀} ⊸ P_{s₁}`, `Φ ∈ P_{s₀}`, and
  `Ex(∅ ⊎ Φ)` is not in `P_{s₁}`, being at `s₀`. Every test sees `∅ ⊎ Φ` and its execution alike
  (`limp_seesExecution`), for the relation of any located universe of the linear base: #288's
  hypothesis `(L)` holds for the pair, and the failure is locality.

`posBasis` is the basis that realises the axiom and every η-expansion (#303, #306), so the
failure is not an artefact of a bad basis. Not treated: a repair, cut constellations between
distinct sites (by hand in `LocatedCut`), and the normalising bases.
-/

namespace TranscendentalSyntax.MLL.LocatedCutExamples

open SourceStellar AxiomRealisationExamples ContextualFresheningExamples
  RelocationNaturalityExamples

/-- The address site `s₀` of `(0, ε)`. -/
abbrev s₀ : StableSite := .address (0, [])

/-- **`[±ℓ(X)]` is at no site outside `L`**: its ray is at `ℓ` alone. -/
theorem single_not_locatedAt {L : StableSite → Prop} {b : Bool} {ℓ : StableSite} (h : ¬ L ℓ) :
    ¬ stableLocations.LocatedAt L selectStable (single b ℓ) := fun hloc => by
  let r : IndexedRay (single b ℓ) 0 :=
    { count := 1, star := fun _ => stableRay b ℓ, found := rfl, index := ⟨0, Nat.one_pos⟩ }
  obtain ⟨ℓ', hℓ', hat⟩ := hloc r (Or.inl ⟨ℓ, rfl⟩)
  have e : ℓ' = ℓ :=
    stableLocations_colourSeparated hat (stableRay_at b ℓ) (f := ℓ.colour) rfl rfl
  exact h (e ▸ hℓ')

/-- **`[+s₀(X)]` is in `P_{s₀}`**: it is linear, located at `s₀`, and has no negative ray. -/
theorem positive_single : (positive (0, [])).carrier (single true s₀) :=
  positive_iff.mpr ⟨⟨single_linear, single_locatedAt (L' := addressSite (0, [])) rfl⟩,
    signed_single _⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The cut of `⊢ X₀` against `⊢ X₀^⊥` over `posBasis` is not in `⟦⊢⟧`**: `[+s₀(X)]` is in
`⟦⊢ X₀⟧`, `∅` in `⟦⊢ X₀^⊥⟧`, and their execution keeps the free ray `+s₀(X)`. -/
theorem cut_fails :
    (posBasis.sequent [.atom 0]).carrier (single true s₀) ∧
      (posBasis.sequent [.negAtom 0]).carrier (emptyConstellation signature) ∧
      ¬ (posBasis.sequent []).carrier (rayInjectiveExecutionRaw hMGU
        ((single true s₀).disjointUnion (emptyConstellation signature)) selectStable) := by
  rw [posBasis.sequent_singleton, posBasis.sequent_singleton]
  exact IndexedBehaviour.not_cut_of_unlinked hMGU baseUniverse_linearBase (positive (0, []))
    positive_single single_unlinked (single_not_locatedAt id)

/-- **The located Prop 5.23 fails over `posBasis`**: `∅ ∈ P_{s₀} ⊸ P_{s₁}` and `[+s₀(X)] ∈ P_{s₀}`,
but `Ex(∅ ⊎ [+s₀(X)])` is not in `P_{s₁}`. -/
theorem limp_fails :
    ((positive (0, [])).neg.par (positive (1, [])) (posBasis.apart (by decide) 0 0)).carrier
        (emptyConstellation signature) ∧
      (positive (0, [])).carrier (single true s₀) ∧
      ¬ (positive (1, [])).carrier (rayInjectiveExecutionRaw hMGU
        ((emptyConstellation signature).disjointUnion (single true s₀)) selectStable) :=
  IndexedBehaviour.not_limp_of_unlinked hMGU baseUniverse_linearBase _ _ _ positive_single
    single_unlinked (single_not_locatedAt (by simp [positive, addressSite]))

/-- **`(L)` holds for the pair**: in any located universe of the linear base, every test sees
`∅ ⊎ [+s₀(X)]` and its execution alike, since the pair has no link. -/
theorem limp_seesExecution (L : StableSite → Prop) (Ψ : RawConstellation signature) :
    SeesExecution (stableLocations.OrthogonalAt selectStable linearBase L)
      (fun Φ => rayInjectiveExecutionRaw hMGU Φ selectStable)
      ((emptyConstellation signature).disjointUnion (single true s₀)) Ψ :=
  seesExecution_of_unlinked hMGU
    (Locations.isPole_universeAt baseUniverse_linearBase L).presentationInvariant
    (unlinked_disjointUnion_empty_left single_unlinked) Ψ

end TranscendentalSyntax.MLL.LocatedCutExamples
