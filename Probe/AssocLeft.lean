import Probe.AssocRight
import Probe.ReflectionAcyclicLeft

/-!
# Probe (research only, #58 C3): the left bracketing is the sequent

The final assembly for the left bracketing (stage F6 of the formula-associativity probes, branch
`research/c3-v0-formula-associativity`): `⟦⊢ C₁, C₂, C₃⟧ᵒ = (⟦C₁⟧ ⅋ ⟦C₂⟧) ⅋ ⟦C₃⟧` at the root
placement (`sequent_eq_rootLeft`), under `hMGU`. The core (`Probe.AssocCore`) is instantiated with
`L₁` the sites of `C₃` at `(2, [])` (the contracted sites), `L₂₃` those of `P₁₂`
(`rootLeftParSites C₁ C₂`), `R = Φ ⊎ t₃`, `P = P₁₂` (`rootLeftPar C₁ C₂`) and `Tens` the pre-tensor
of the tests of `C₁` at `(0, [])` and `C₂` at `(1, [])` (`rootLeftParTens`).

- The closures (`rootLeftPar_eq_neg`, `rootLeft_eq_neg`): `P₁₂` is the orthogonal of `Tens` at its
  sites, and the left bracketing the orthogonal of the pre-tensor of the tests of `P₁₂` and of
  `C₃`, in that order (`u ⊎ t₃`).
- Location and the one-class trees (`located_left`, `rootLeftParTens_located`, `oneClassTree_left`,
  `solvableForest_left`): `Φ ⊎ t₃` is located at the sequent's sites; `(Φ ⊎ t₃) ⊎ (t₁ ⊎ t₂)` is a
  one-class tree (`Φ` against the placed test `t₁ ⊎ (t₂ ⊎ (t₃ ⊎ ∅))`, regrouped), so `Φ ⊎ t₃` is a
  solvable forest for the sites of `C₃`.
- Preservation (`frozen_mem_rootLeftPar`): the frozen contraction of `Φ ⊎ t₃` at the sites of `C₃`
  is a member of `P₁₂`.
- Reflection (`orthogonal_left`): for every test `u` of `P₁₂` and every test `t₃` of `C₃`, `u ⊎ t₃`
  and `Φ` are orthogonal at the sequent's sites, with track B's `member_test_tree_rootLeftPar` and
  stage G3-left's acyclicity in the order `t₃ ⊎ u`.
- F6 (`sequent_subset_rootLeft`, `sequent_eq_rootLeft`): with `left_subset_sequent`, the sequent is
  the left bracketing.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged, with tracks B's and
C's probes. `hMGU` is the only hypothesis beyond the formulas.
-/

namespace TranscendentalSyntax.MLL.ProbeFormulaAssociativity

open SourceStellar LocalisedStellar
open LocalisedStellar.RelocPar (rootLeftSites rootLeftPar rootLeftParSites rootLeftParSites_apart
  rootLeft member_test_tree_rootLeftPar)
open LocalisedStellar.TreeExecution (SolvableForest siteColours contracted freeze)

/-! ## The closures -/

section Closures

/-- **The pre-tensor of the tests of `C₁` at `(0, [])` and `C₂` at `(1, [])`.** -/
abbrev rootLeftParTens (C₁ C₂ : Formula) : PreBehaviour signature :=
  (tests C₁ (0, [])).pretensor (tests C₂ (1, []))

/-- **`P₁₂` is the orthogonal of the pre-tensor of the tests of `C₁` and `C₂`**, at its sites. -/
theorem rootLeftPar_eq_neg (C₁ C₂ : Formula) :
    rootLeftPar C₁ C₂ = neg (rootLeftParSites C₁ C₂) (rootLeftParTens C₁ C₂) :=
  PreBehaviour.triorthogonalIn (fun _ _ => Orthogonal.symm) fun _ ⟨_, _, h₁, h₂, e⟩ =>
    e ▸ Universe.union (roots_apart C₁ C₂ (by decide)) h₁.1 h₂.1

/-- **The left bracketing is the orthogonal of the pre-tensor of the tests of `P₁₂` and of `C₃`**,
at the sequent's sites. -/
theorem rootLeft_eq_neg (C₁ C₂ C₃ : Formula) :
    rootLeft C₁ C₂ C₃ = neg (rootLeftSites C₁ C₂ C₃)
      ((neg (rootLeftParSites C₁ C₂) (rootLeftPar C₁ C₂)).pretensor (tests C₃ (2, []))) :=
  PreBehaviour.triorthogonalIn (fun _ _ => Orthogonal.symm) fun _ ⟨_, _, hu, h₃, e⟩ =>
    e ▸ Universe.union (rootLeftParSites_apart C₁ C₂ C₃) hu.1 h₃.1

end Closures

/-! ## Location, and the solvable forest -/

section Located

variable {C₁ C₂ C₃ : Formula}

/-- **The sites of `C₃` and of `P₁₂` are apart.** -/
theorem third_apart_rootLeftParSites (C₁ C₂ C₃ : Formula) :
    Apart (formulaSites C₃ (2, [])) (rootLeftParSites C₁ C₂) := fun ℓ h₃ h₁₂ =>
  rootLeftParSites_apart C₁ C₂ C₃ ℓ h₁₂ h₃

/-- **`Φ ⊎ t₃` is located at the sequent's sites**, as the sites of `C₃` and of `P₁₂`. -/
theorem located_left {Φ t₃ : RawConstellation signature} (h : sequent [C₁, C₂, C₃] Φ)
    (ht₃ : tests C₃ (2, []) t₃) :
    Located (sitesUnion (formulaSites C₃ (2, [])) (rootLeftParSites C₁ C₂)) (Φ.disjointUnion t₃) :=
  fun k p x hx => by
    rw [RawConstellation.rayRef_disjointUnion] at hx
    split at hx
    · have := h.1.2 _ _ _ hx
      rw [placedSites_rootPlacement_three_left] at this
      exact this.mono fun _ h => h.symm
    · exact (ht₃.1.2 _ _ _ hx).mono fun _ h => .inl h

/-- **A member of the pre-tensor of the tests of `C₁` and `C₂` is located at the sites of
`P₁₂`.** -/
theorem rootLeftParTens_located {u : RawConstellation signature} (hu : rootLeftParTens C₁ C₂ u) :
    Located (rootLeftParSites C₁ C₂) u := by
  obtain ⟨t₁, t₂, h₁, h₂, rfl⟩ := hu
  exact (Universe.union (roots_apart C₁ C₂ (by decide)) h₁.1 h₂.1).2

/-- **`(Φ ⊎ t₃) ⊎ (t₁ ⊎ t₂)` is a one-class tree**, for all tests `t₁` of `C₁` and `t₂` of `C₂`:
`Φ` against the placed test `t₁ ⊎ (t₂ ⊎ (t₃ ⊎ ∅))`, regrouped. -/
theorem oneClassTree_left {Φ t₃ u : RawConstellation signature} (h : sequent [C₁, C₂, C₃] Φ)
    (ht₃ : tests C₃ (2, []) t₃) (hu : rootLeftParTens C₁ C₂ u) :
    OneClassTree ((Φ.disjointUnion t₃).disjointUnion u) := by
  obtain ⟨t₁, t₂, ht₁, ht₂, rfl⟩ := hu
  have hT : placedTests (rootPlacement [C₁, C₂, C₃] 0)
      (t₁.disjointUnion (t₂.disjointUnion (t₃.disjointUnion (emptyConstellation signature)))) :=
    ⟨t₁, _, ht₁, ⟨t₂, _, ht₂, ⟨t₃, _, ht₃, rfl, rfl⟩, rfl⟩, rfl⟩
  exact (oneClassTree_member_placedTest h hT).of_presentationEquiv
    (((RawConstellation.PresentationEquiv.refl Φ).disjointUnion
      ((RawConstellation.PresentationEquiv.refl t₁).disjointUnion
        ((RawConstellation.PresentationEquiv.refl t₂).disjointUnion
          (RawConstellation.disjointUnion_empty_right t₃)))).trans
      (((RawConstellation.PresentationEquiv.refl Φ).disjointUnion
        (RawConstellation.disjointUnion_assoc t₁ t₂ t₃).symm).trans
      (((RawConstellation.PresentationEquiv.refl Φ).disjointUnion
        (RawConstellation.disjointUnion_comm (t₁.disjointUnion t₂) t₃)).trans
      (RawConstellation.disjointUnion_assoc Φ t₃ (t₁.disjointUnion t₂)).symm)))

/-- **The pre-tensor of the tests of `C₁` and `C₂` is inhabited**: by their generic adapted
tests. -/
theorem rootLeftParTens_nonempty (C₁ C₂ : Formula) : ∃ u, rootLeftParTens C₁ C₂ u :=
  ⟨_, _, _, adaptedTest_mem_tests (fun _ => false) C₁ (0, []),
    adaptedTest_mem_tests (fun _ => false) C₂ (1, []), rfl⟩

/-- **`Φ ⊎ t₃` is a solvable forest for the colours of the sites of `C₃`.** -/
theorem solvableForest_left {Φ t₃ : RawConstellation signature} (h : sequent [C₁, C₂, C₃] Φ)
    (ht₃ : tests C₃ (2, []) t₃) :
    ∃ N, SolvableForest (Φ.disjointUnion t₃) (siteColours (formulaSites C₃ (2, []))) N :=
  let ⟨_, hu⟩ := rootLeftParTens_nonempty C₁ C₂
  solvableForest_of_oneClassTree (oneClassTree_left h ht₃ hu)

end Located

/-! ## Preservation, reflection, and F6 -/

section Assembly

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {C₁ C₂ C₃ : Formula}

/-- **The frozen contraction of `Φ ⊎ t₃` at the sites of `C₃` is a member of `P₁₂`.** -/
theorem frozen_mem_rootLeftPar {Φ t₃ : RawConstellation signature} (h : sequent [C₁, C₂, C₃] Φ)
    (ht₃ : tests C₃ (2, []) t₃) :
    rootLeftPar C₁ C₂ (freeze (formulaSites C₃ (2, []))
      (contracted hMGU (Φ.disjointUnion t₃) (siteColours (formulaSites C₃ (2, []))))) :=
  frozen_mem hMGU (third_apart_rootLeftParSites C₁ C₂ C₃) (located_left h ht₃)
    (fun _ hu => rootLeftParTens_located hu)
    (fun Ψ' hU hO => by rw [rootLeftPar_eq_neg]; exact ⟨hU, hO⟩)
    (fun _ hu => oneClassTree_left h ht₃ hu) (rootLeftParTens_nonempty C₁ C₂)

include hMGU in
/-- **For every test `u` of `P₁₂` and every test `t₃` of `C₃`, `u ⊎ t₃` and `Φ` are orthogonal at
the sequent's sites.** -/
theorem orthogonal_left {Φ u t₃ : RawConstellation signature} (h : sequent [C₁, C₂, C₃] Φ)
    (hu : neg (rootLeftParSites C₁ C₂) (rootLeftPar C₁ C₂) u) (ht₃ : tests C₃ (2, []) t₃) :
    Orthogonal (rootLeftSites C₁ C₂ C₃) (u.disjointUnion t₃) Φ := by
  obtain ⟨N, H⟩ := solvableForest_left h ht₃
  have hacyc : DependencyAcyclic ((Φ.disjointUnion t₃).disjointUnion u) selectStable :=
    (DependencyAcyclic.presentationEquiv_iff
      (RawConstellation.disjointUnion_assoc Φ t₃ u).symm).mp
      (reflection_dependencyAcyclic_left_swap h hu ht₃)
  have hO := orthogonal_of_frozen hMGU (third_apart_rootLeftParSites C₁ C₂ C₃) (located_left h ht₃)
    H (frozen_mem_rootLeftPar hMGU h ht₃)
    (fun _ hΨ _ hu => member_test_tree_rootLeftPar C₁ C₂ hΨ hu) hu hacyc
  exact hO.of_equiv ((RawConstellation.disjointUnion_assoc Φ t₃ u).trans
    (((RawConstellation.PresentationEquiv.refl Φ).disjointUnion
      (RawConstellation.disjointUnion_comm t₃ u)).trans
      (RawConstellation.disjointUnion_comm Φ (u.disjointUnion t₃)))) fun _ h => h.symm

include hMGU in
/-- **Every member of `⟦⊢ C₁, C₂, C₃⟧ᵒ` is a member of `(⟦C₁⟧ ⅋ ⟦C₂⟧) ⅋ ⟦C₃⟧`.** -/
theorem sequent_subset_rootLeft {Φ : RawConstellation signature}
    (h : sequent [C₁, C₂, C₃] Φ) : rootLeft C₁ C₂ C₃ Φ := by
  rw [rootLeft_eq_neg]
  refine ⟨?_, ?_⟩
  · have hU := h.1
    rwa [placedSites_rootPlacement_three_left] at hU
  · rintro _ ⟨u, t₃, hu, ht₃, rfl⟩
    exact orthogonal_left hMGU h hu ht₃

include hMGU in
/-- **F6: `⟦⊢ C₁, C₂, C₃⟧ᵒ = (⟦C₁⟧ ⅋ ⟦C₂⟧) ⅋ ⟦C₃⟧`** at the root placement, an equality of
pre-behaviours, under `hMGU`: with `left_subset_sequent`. -/
theorem sequent_eq_rootLeft (C₁ C₂ C₃ : Formula) :
    sequent [C₁, C₂, C₃] = rootLeft C₁ C₂ C₃ :=
  funext fun Φ => propext ⟨sequent_subset_rootLeft hMGU, left_subset_sequent C₁ C₂ C₃ Φ⟩

end Assembly

end TranscendentalSyntax.MLL.ProbeFormulaAssociativity
