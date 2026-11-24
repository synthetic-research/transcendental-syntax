import Probe.AssocCore
import Probe.AssocBridges
import Probe.ReflectionAcyclic
import Probe.PreservationTree

/-!
# Probe (research only, #58 C3): the right bracketing is the sequent

The final assembly for the right bracketing (stages F1–F5 of the formula-associativity probes,
branch `research/c3-v0-formula-associativity`):
`⟦⊢ C₁, C₂, C₃⟧ᵒ = ⟦C₁⟧ ⅋ (⟦C₂⟧ ⅋ ⟦C₃⟧)` at the root placement (`sequent_eq_rootRight`), under
`hMGU`. The core (`Probe.AssocCore`) is instantiated with `L₁` the sites of `C₁` at `(0, [])`, `L₂₃`
those of `P₂₃` (`rootParSites C₂ C₃`), `R = Φ ⊎ t₁`, `P = P₂₃` (`rootPar C₂ C₃`) and `Tens` the
pre-tensor of the tests of `C₂` at `(1, [])` and `C₃` at `(2, [])` (`rootParTens`).

- The closures (`rootPar_eq_neg`, `rootRight_eq_neg`): `P₂₃` is the orthogonal of `Tens` at its
  sites, and the right bracketing the orthogonal of the pre-tensor of the tests of `C₁` and of
  `P₂₃`, by `A^⊥⊥⊥ = A^⊥` (`PreBehaviour.triorthogonalIn`).
- F1 (`located_right`, `rootParTens_located`, `noSelectedRay_right`, `oneClassTree_right`,
  `solvableForest_right`): `Φ ⊎ t₁` is located at the sequent's sites; the members of `Tens` and the
  tests of `P₂₃` are located at `L₂₃`, with no ray of `L₁`; `(Φ ⊎ t₁) ⊎ (t₂ ⊎ t₃)` is a one-class
  tree (`Φ ∈ ⟦⊢ C₁, C₂, C₃⟧ᵒ` against the placed test `t₁ ⊎ (t₂ ⊎ (t₃ ⊎ ∅))`, stage G4, moved along
  presentations); so `Φ ⊎ t₁` is a solvable forest for `L₁`, from generic tests of `C₂` and `C₃`.
- F2 (`frozen_mem_rootPar`): the frozen contraction of `Φ ⊎ t₁` at `L₁` is a member of `P₂₃`.
- F3 (`orthogonal_right`): for every test `u` of `P₂₃`, `t₁ ⊎ u` and `Φ` are orthogonal at the
  sequent's sites: the core's reflection, with track B's `member_test_tree_rootPar` and stage G3's
  acyclicity.
- F4 (`sequent_subset_rootRight`) and F5 (`sequent_eq_rootRight`): every member of the sequent is
  in the right bracketing, so, with `right_subset_sequent`, they are equal.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged, with tracks B's and
C's probes; formulas of MLL without units at the root placement of a three-formula sequent.
`hMGU` is the only hypothesis beyond the formulas.
-/

namespace TranscendentalSyntax.MLL.ProbeFormulaAssociativity

open SourceStellar LocalisedStellar
open SitePartition.RelocPar (rootParSites rootRightSites rootParSites_apart)
open LocalisedStellar.RelocPar (rootPar rootRight member_test_tree_rootPar)
open LocalisedStellar.TreeExecution (SolvableForest siteColours contracted freeze
  noSelectedRay_of_apart)

/-! ## A member against a placed test -/

section Member

/-- **A member of the sequent and a test of its root placement make a one-class tree**: one class
and at most one partner by membership, acyclic and connected by stage G4. -/
theorem oneClassTree_member_placedTest {C₁ C₂ C₃ : Formula} {Φ T : RawConstellation signature}
    (h : sequent [C₁, C₂, C₃] Φ) (hT : placedTests (rootPlacement [C₁, C₂, C₃] 0) T) :
    OneClassTree (Φ.disjointUnion T) := by
  have hO := h.2 T hT
  obtain ⟨hac, hconn⟩ := preservation_tree h hT
  have hp : (T.disjointUnion Φ).AtMostOnePartner selectStable := hO.1.1.2.1
  exact ⟨RawConstellation.AtMostOnePartner.of_presentationEquiv
      (RawConstellation.disjointUnion_comm T Φ) hp, hac, hconn,
    hO.2.of_presentationEquiv (RawConstellation.disjointUnion_comm T Φ)⟩

end Member

/-! ## The closures -/

section Closures

/-- **The pre-tensor of the tests of `C₂` at `(1, [])` and `C₃` at `(2, [])`.** -/
abbrev rootParTens (C₂ C₃ : Formula) : PreBehaviour signature :=
  (tests C₂ (1, [])).pretensor (tests C₃ (2, []))

/-- **`P₂₃` is the orthogonal of the pre-tensor of the tests of `C₂` and `C₃`**, at its sites. -/
theorem rootPar_eq_neg (C₂ C₃ : Formula) :
    rootPar C₂ C₃ = neg (rootParSites C₂ C₃) (rootParTens C₂ C₃) :=
  PreBehaviour.triorthogonalIn (fun _ _ => Orthogonal.symm) fun _ ⟨_, _, h₂, h₃, e⟩ =>
    e ▸ Universe.union (roots_apart C₂ C₃ (by decide)) h₂.1 h₃.1

/-- **The right bracketing is the orthogonal of the pre-tensor of the tests of `C₁` and of `P₂₃`**,
at the sequent's sites. -/
theorem rootRight_eq_neg (C₁ C₂ C₃ : Formula) :
    rootRight C₁ C₂ C₃ = neg (rootRightSites C₁ C₂ C₃)
      ((tests C₁ (0, [])).pretensor (neg (rootParSites C₂ C₃) (rootPar C₂ C₃))) :=
  PreBehaviour.triorthogonalIn (fun _ _ => Orthogonal.symm) fun _ ⟨_, _, h₁, hu, e⟩ =>
    e ▸ Universe.union (rootParSites_apart C₁ C₂ C₃) h₁.1 hu.1

end Closures

/-! ## F1: location, and the solvable forest -/

section Located

variable {C₁ C₂ C₃ : Formula}

/-- **F1: `Φ ⊎ t₁` is located at the sequent's sites.** -/
theorem located_right {Φ t₁ : RawConstellation signature} (h : sequent [C₁, C₂, C₃] Φ)
    (ht₁ : tests C₁ (0, []) t₁) : Located (rootRightSites C₁ C₂ C₃) (Φ.disjointUnion t₁) :=
  fun k p x hx => by
    rw [RawConstellation.rayRef_disjointUnion] at hx
    split at hx
    · have := h.1.2 _ _ _ hx
      rwa [placedSites_rootPlacement_three] at this
    · exact (ht₁.1.2 _ _ _ hx).mono fun _ h => .inl h

/-- **F1: a member of the pre-tensor of the tests of `C₂` and `C₃` is located at `L₂₃`.** -/
theorem rootParTens_located {u : RawConstellation signature} (hu : rootParTens C₂ C₃ u) :
    Located (rootParSites C₂ C₃) u := by
  obtain ⟨t₂, t₃, h₂, h₃, rfl⟩ := hu
  exact (Universe.union (roots_apart C₂ C₃ (by decide)) h₂.1 h₃.1).2

/-- **F1: a constellation located at `L₂₃` has no ray of `L₁`**, in particular a test of `P₂₃`
(located at `L₂₃` as a member of its universe) and every `t₂ ⊎ t₃`. -/
theorem noSelectedRay_right {u : RawConstellation signature} (hu : Located (rootParSites C₂ C₃) u) :
    u.NoSelectedRay (siteColours (formulaSites C₁ (0, []))) :=
  noSelectedRay_of_apart (rootParSites_apart C₁ C₂ C₃) hu

/-- **F1: `(Φ ⊎ t₁) ⊎ (t₂ ⊎ t₃)` is a one-class tree**, for all tests `t₂` of `C₂` and `t₃` of
`C₃`: `Φ` against the placed test `t₁ ⊎ (t₂ ⊎ (t₃ ⊎ ∅))`, regrouped. -/
theorem oneClassTree_right {Φ t₁ u : RawConstellation signature} (h : sequent [C₁, C₂, C₃] Φ)
    (ht₁ : tests C₁ (0, []) t₁) (hu : rootParTens C₂ C₃ u) :
    OneClassTree ((Φ.disjointUnion t₁).disjointUnion u) := by
  obtain ⟨t₂, t₃, ht₂, ht₃, rfl⟩ := hu
  have hT : placedTests (rootPlacement [C₁, C₂, C₃] 0)
      (t₁.disjointUnion (t₂.disjointUnion (t₃.disjointUnion (emptyConstellation signature)))) :=
    ⟨t₁, _, ht₁, ⟨t₂, _, ht₂, ⟨t₃, _, ht₃, rfl, rfl⟩, rfl⟩, rfl⟩
  exact (oneClassTree_member_placedTest h hT).of_presentationEquiv
    (((RawConstellation.PresentationEquiv.refl Φ).disjointUnion
      ((RawConstellation.PresentationEquiv.refl t₁).disjointUnion
        ((RawConstellation.PresentationEquiv.refl t₂).disjointUnion
          (RawConstellation.disjointUnion_empty_right t₃)))).trans
      (RawConstellation.disjointUnion_assoc Φ t₁ (t₂.disjointUnion t₃)).symm)

/-- **The pre-tensor of the tests of `C₂` and `C₃` is inhabited**: by their generic adapted
tests. -/
theorem rootParTens_nonempty (C₂ C₃ : Formula) : ∃ u, rootParTens C₂ C₃ u :=
  ⟨_, _, _, adaptedTest_mem_tests (fun _ => false) C₂ (1, []),
    adaptedTest_mem_tests (fun _ => false) C₃ (2, []), rfl⟩

/-- **F1: `Φ ⊎ t₁` is a solvable forest for the colours of `L₁`**, from the one-class tree with
generic tests of `C₂` and `C₃`. -/
theorem solvableForest_right {Φ t₁ : RawConstellation signature} (h : sequent [C₁, C₂, C₃] Φ)
    (ht₁ : tests C₁ (0, []) t₁) :
    ∃ N, SolvableForest (Φ.disjointUnion t₁) (siteColours (formulaSites C₁ (0, []))) N :=
  let ⟨_, hu⟩ := rootParTens_nonempty C₂ C₃
  solvableForest_of_oneClassTree (oneClassTree_right h ht₁ hu)

end Located

/-! ## F2–F5 -/

section Assembly

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {C₁ C₂ C₃ : Formula}

/-- **F2: the frozen contraction of `Φ ⊎ t₁` at the sites of `C₁` is a member of `P₂₃`.** -/
theorem frozen_mem_rootPar {Φ t₁ : RawConstellation signature} (h : sequent [C₁, C₂, C₃] Φ)
    (ht₁ : tests C₁ (0, []) t₁) :
    rootPar C₂ C₃ (freeze (formulaSites C₁ (0, []))
      (contracted hMGU (Φ.disjointUnion t₁) (siteColours (formulaSites C₁ (0, []))))) :=
  frozen_mem hMGU (rootParSites_apart C₁ C₂ C₃) (located_right h ht₁)
    (fun _ hu => rootParTens_located hu)
    (fun Ψ' hU hO => by rw [rootPar_eq_neg]; exact ⟨hU, hO⟩)
    (fun _ hu => oneClassTree_right h ht₁ hu) (rootParTens_nonempty C₂ C₃)

include hMGU in
/-- **F3: for every test `u` of `P₂₃`, `t₁ ⊎ u` and `Φ` are orthogonal at the sequent's sites.** -/
theorem orthogonal_right {Φ t₁ u : RawConstellation signature} (h : sequent [C₁, C₂, C₃] Φ)
    (ht₁ : tests C₁ (0, []) t₁) (hu : neg (rootParSites C₂ C₃) (rootPar C₂ C₃) u) :
    Orthogonal (rootRightSites C₁ C₂ C₃) (t₁.disjointUnion u) Φ := by
  obtain ⟨N, H⟩ := solvableForest_right h ht₁
  have hacyc : DependencyAcyclic ((Φ.disjointUnion t₁).disjointUnion u) selectStable :=
    (DependencyAcyclic.presentationEquiv_iff
      (RawConstellation.disjointUnion_assoc Φ t₁ u).symm).mp (reflection_dependencyAcyclic h ht₁ hu)
  have hO := orthogonal_of_frozen hMGU (rootParSites_apart C₁ C₂ C₃) (located_right h ht₁) H
    (frozen_mem_rootPar hMGU h ht₁) (fun _ hΨ _ hu => member_test_tree_rootPar C₂ C₃ hΨ hu) hu
    hacyc
  exact hO.of_equiv ((RawConstellation.disjointUnion_assoc Φ t₁ u).trans
    (RawConstellation.disjointUnion_comm Φ (t₁.disjointUnion u))) fun _ h => h

include hMGU in
/-- **F4: every member of `⟦⊢ C₁, C₂, C₃⟧ᵒ` is a member of `⟦C₁⟧ ⅋ (⟦C₂⟧ ⅋ ⟦C₃⟧)`.** -/
theorem sequent_subset_rootRight {Φ : RawConstellation signature}
    (h : sequent [C₁, C₂, C₃] Φ) : rootRight C₁ C₂ C₃ Φ := by
  rw [rootRight_eq_neg]
  refine ⟨?_, ?_⟩
  · have hU := h.1
    rwa [placedSites_rootPlacement_three] at hU
  · rintro _ ⟨t₁, u, ht₁, hu, rfl⟩
    exact orthogonal_right hMGU h ht₁ hu

include hMGU in
/-- **F5: `⟦⊢ C₁, C₂, C₃⟧ᵒ = ⟦C₁⟧ ⅋ (⟦C₂⟧ ⅋ ⟦C₃⟧)`** at the root placement, an equality of
pre-behaviours, under `hMGU`: F4 and `right_subset_sequent`. -/
theorem sequent_eq_rootRight (C₁ C₂ C₃ : Formula) :
    sequent [C₁, C₂, C₃] = rootRight C₁ C₂ C₃ :=
  funext fun Φ => propext ⟨sequent_subset_rootRight hMGU, right_subset_sequent C₁ C₂ C₃ Φ⟩

end Assembly

end TranscendentalSyntax.MLL.ProbeFormulaAssociativity
