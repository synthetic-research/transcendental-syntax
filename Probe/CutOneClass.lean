import Probe.CutAcyclic
import Probe.BlockDecomposition
import Probe.BlockFactsBridge

/-!
# Probe (research only, #58 C3): the cut union is a one-class tree

Stages FC2 and FC3 of the frozen-cut probes (branch `research/c3-v0-formula-associativity`). For a
member `Φ` of `⊢ A, Γ` (`placed ((A, w) :: Γ)`), a member `Ψ` of `⊢ A^⊥, Δ`
(`placed ((A.dual, w) :: Δ)`), `A` and `A^⊥` at one address, and tests `tΓ` of `Γ` and `tΔ` of `Δ`,
under `hMGU`, the union `(Ψ ⊎ tΔ) ⊎ (Φ ⊎ tΓ)` is a one-class tree: at most one partner, one class,
acyclic and connected (`cut_oneClassTree`).

- **The residual is a test** (`cut_frozen_test`, `cut_test_dual`): the frozen contraction `Ψ'` at
  the sites of `Δ` of `Ψ ⊎ tΔ` is a member of `placed [(A^⊥, w)]`, that is, a test of `A`, by the
  core's `frozen_mem` for the one formula `A^⊥` (A1's one-class trees, no block facts).
- **The contracted form** (`cut_contracted_oneClassTree`): `Ψ' ⊎ tΓ` is a test of `⊢ A, Γ`, so
  `Φ ⊎ (Ψ' ⊎ tΓ)` is a one-class tree by membership and A1; regrouped and unfrozen
  (`freeze_contracted`), `contracted(Ψ ⊎ tΔ) ⊎ (Φ ⊎ tΓ)` is one.
- **FC2**: one class and at most one partner by `reflection_contracted`, with the acyclicity of the
  cut union (FC1, regrouped) and the solvable forest of `Ψ ⊎ tΔ` (A1).
- **FC3**: connectivity by A2's `connected_of_contracted`, from the contracted form's.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units,
`hMGU` the only hypothesis beyond the placements; `Γ` and `Δ` may be empty.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.TreeExecution (SolvableForest siteColours contracted freeze
  noSelectedRay_of_apart freeze_contracted reflection_contracted)
open ProbeFormulaAssociativity (OneClassTree frozen_mem solvableForest_of_oneClassTree
  located_disjointUnion)
open ProbeBlockDecomposition (oneClassTree_placed connected_of_contracted placedTests_append_split
  placedTests_inhabited placedSites_append_apart)

/-! ## Rearranging four constellations -/

section Interchange

open RawConstellation

/-- **The four-fold interchange of disjoint unions** `(a ⊎ b) ⊎ (c ⊎ d) ≅ (a ⊎ c) ⊎ (b ⊎ d)`. -/
noncomputable def disjointUnion_interchange (a b c d : RawConstellation signature) :
    ((a.disjointUnion b).disjointUnion (c.disjointUnion d)).PresentationEquiv
      ((a.disjointUnion c).disjointUnion (b.disjointUnion d)) :=
  (disjointUnion_assoc a b (c.disjointUnion d)).trans
    (((PresentationEquiv.refl a).disjointUnion ((disjointUnion_assoc b c d).symm)).trans
      (((PresentationEquiv.refl a).disjointUnion
          ((disjointUnion_comm b c).disjointUnion (PresentationEquiv.refl d))).trans
        (((PresentationEquiv.refl a).disjointUnion (disjointUnion_assoc c b d)).trans
          (disjointUnion_assoc a c (b.disjointUnion d)).symm)))

end Interchange

/-! ## The residual of the cut is a test -/

section Residual

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w : SequentVertex} {Δ : Placement}

/-- **A member of `⊢ A^⊥, Δ` with a test of `Δ` and a test of `A^⊥` is a one-class tree**: the
placed test of `⊢ A^⊥, Δ`, regrouped. -/
theorem oneClassTree_left (hapΨ : PlacedApart ((A.dual, w) :: Δ))
    {Ψ tΔ s : RawConstellation signature} (hΨ : placed ((A.dual, w) :: Δ) Ψ)
    (htΔ : placedTests Δ tΔ) (hs : placedTests [(A.dual, w)] s) :
    OneClassTree ((Ψ.disjointUnion tΔ).disjointUnion s) := by
  obtain ⟨v, _, hv, rfl, rfl⟩ := hs
  have hT : placedTests ((A.dual, w) :: Δ) (v.disjointUnion tΔ) := ⟨v, tΔ, hv, htΔ, rfl⟩
  exact (oneClassTree_placed hapΨ (List.cons_ne_nil _ _) hΨ hT).of_presentationEquiv
    (((RawConstellation.PresentationEquiv.refl Ψ).disjointUnion
      (RawConstellation.disjointUnion_comm v tΔ)).trans
      ((RawConstellation.disjointUnion_assoc Ψ tΔ v).symm.trans
        ((RawConstellation.PresentationEquiv.refl _).disjointUnion
          (RawConstellation.disjointUnion_empty_right v).symm)))

/-- **The residual of the cut, frozen, is a test of `A`.** The frozen contraction at the sites of
`Δ` of `Ψ ⊎ tΔ` is in `placed [(A^⊥, w)]`, for a member `Ψ` of `⊢ A^⊥, Δ` and a test `tΔ` of `Δ`:
the core's `frozen_mem` for the one formula `A^⊥`. -/
theorem cut_frozen_test (hapΨ : PlacedApart ((A.dual, w) :: Δ)) {Ψ tΔ : RawConstellation signature}
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) (htΔ : placedTests Δ tΔ) :
    placed [(A.dual, w)] (freeze (placedSites Δ) (contracted hMGU (Ψ.disjointUnion tΔ)
      (siteColours (placedSites Δ)))) := by
  have hAΔ : Apart (formulaSites A.dual w) (placedSites Δ) :=
    formulaSites_apart_placed hapΨ.head
  have hap : Apart (placedSites Δ) (placedSites [(A.dual, w)]) := fun ℓ h h' => hAΔ ℓ
    (by rw [LocalisedStellar.BlockFacts.placedSites_singleton] at h'; exact h') h
  have hR : Located (sitesUnion (placedSites Δ) (placedSites [(A.dual, w)]))
      (Ψ.disjointUnion tΔ) := located_disjointUnion
    ((hΨ.1.2).mono fun ℓ h => by
      rw [placedSites_cons] at h
      rw [LocalisedStellar.BlockFacts.placedSites_singleton]
      exact h.symm)
    ((placedTests_located Δ htΔ).mono fun _ => .inl)
  exact frozen_mem hMGU hap hR (Tens := placedTests [(A.dual, w)]) (P := placed [(A.dual, w)])
    (fun _ hs => placedTests_located _ hs) (fun _ hU hO => ⟨hU, hO⟩)
    (fun _ hs => oneClassTree_left hapΨ hΨ htΔ hs) (placedTests_inhabited [(A.dual, w)])

/-- **The residual is a test of `A`**, in its universe (`tests A w`). -/
theorem cut_test_dual (hapΨ : PlacedApart ((A.dual, w) :: Δ)) {Ψ tΔ : RawConstellation signature}
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) (htΔ : placedTests Δ tΔ) :
    tests A w (freeze (placedSites Δ) (contracted hMGU (Ψ.disjointUnion tΔ)
      (siteColours (placedSites Δ)))) := by
  have h := cut_frozen_test hMGU hapΨ hΨ htΔ
  rw [LocalisedStellar.BlockFacts.placed_singleton, interp_dual] at h
  exact h

end Residual

/-! ## The cut union is a one-class tree -/

section OneClass

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w : SequentVertex} {Γ Δ : Placement}

/-- **The contracted form of the cut is a one-class tree** (from membership of `Φ`, for the test
`Ψ' ⊎ tΓ` with the residual `Ψ'`): `contracted(Ψ ⊎ tΔ) ⊎ (Φ ⊎ tΓ)`, for tests `tΓ` of `Γ` and `tΔ`
of `Δ`. -/
theorem cut_contracted_oneClassTree (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hap : PlacedApart (Γ ++ Δ))
    {Φ Ψ tΓ tΔ : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) (htΓ : placedTests Γ tΓ) (htΔ : placedTests Δ tΔ) :
    OneClassTree ((contracted hMGU (Ψ.disjointUnion tΔ) (siteColours (placedSites Δ))).disjointUnion
      (Φ.disjointUnion tΓ)) := by
  have hAΔ : Apart (formulaSites A w) (placedSites Δ) := by
    have := formulaSites_apart_placed (C := A.dual) (w := w) hapΨ.head
    rwa [formulaSites_dual] at this
  have hΓΔ : Apart (placedSites Γ) (placedSites Δ) := placedSites_append_apart hap
  have hap' : Apart (placedSites Δ) (fun ℓ => formulaSites A w ℓ ∨ placedSites Γ ℓ) :=
    fun ℓ h h' => h'.elim (fun h' => hAΔ ℓ h' h) (fun h' => hΓΔ ℓ h' h)
  have hR : Located (sitesUnion (placedSites Δ) (fun ℓ => formulaSites A w ℓ ∨ placedSites Γ ℓ))
      (Ψ.disjointUnion tΔ) := located_disjointUnion
    ((hΨ.1.2).mono fun ℓ h => by
      rw [placedSites_cons, formulaSites_dual] at h
      exact h.elim (fun h => .inr (.inl h)) (fun h => .inl h))
    ((placedTests_located Δ htΔ).mono fun _ => .inl)
  have hu : Located (fun ℓ => formulaSites A w ℓ ∨ placedSites Γ ℓ) (Φ.disjointUnion tΓ) :=
    located_disjointUnion ((hΦ.1.2).mono fun ℓ h => by
        rw [placedSites_cons] at h
        exact h.elim .inl .inr)
      ((placedTests_located Γ htΓ).mono fun _ => .inr)
  -- `Φ` against the test `Ψ' ⊎ tΓ`
  have hO : OneClassTree ((freeze (placedSites Δ) (contracted hMGU (Ψ.disjointUnion tΔ)
      (siteColours (placedSites Δ)))).disjointUnion (Φ.disjointUnion tΓ)) := by
    have hT : placedTests ((A, w) :: Γ)
        ((freeze (placedSites Δ) (contracted hMGU (Ψ.disjointUnion tΔ)
          (siteColours (placedSites Δ)))).disjointUnion tΓ) :=
      ⟨_, tΓ, cut_test_dual hMGU hapΨ hΨ htΔ, htΓ, rfl⟩
    exact (oneClassTree_placed hapΦ (List.cons_ne_nil _ _) hΦ hT).of_presentationEquiv
      ((RawConstellation.disjointUnion_comm Φ _).trans
        ((RawConstellation.disjointUnion_assoc _ tΓ Φ).trans
          ((RawConstellation.PresentationEquiv.refl _).disjointUnion
            (RawConstellation.disjointUnion_comm tΓ Φ))))
  obtain ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, -⟩ := freeze_contracted hMGU hap' hR hu
  exact ⟨i₁.mp hO.partner, i₄.mp hO.acyclic, i₅.mp hO.connected, i₃.mp hO.single⟩

include hMGU in
/-- **FC2 and FC3: the cut union is a one-class tree.** For a member `Φ` of `⊢ A, Γ`, a member `Ψ`
of `⊢ A^⊥, Δ` and tests `tΓ` of `Γ` and `tΔ` of `Δ`, the union `(Ψ ⊎ tΔ) ⊎ (Φ ⊎ tΓ)` is a one-class
tree: its one class and one partner from the reflection of the contracted form along `Δ`'s sites
(FC2, with FC1's acyclicity), its connectivity lifted from it (FC3, A2). -/
theorem cut_oneClassTree (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hap : PlacedApart (Γ ++ Δ))
    {Φ Ψ tΓ tΔ : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) (htΓ : placedTests Γ tΓ) (htΔ : placedTests Δ tΔ) :
    OneClassTree ((Ψ.disjointUnion tΔ).disjointUnion (Φ.disjointUnion tΓ)) := by
  have hAΔ : Apart (formulaSites A w) (placedSites Δ) := by
    have := formulaSites_apart_placed (C := A.dual) (w := w) hapΨ.head
    rwa [formulaSites_dual] at this
  have hΓΔ : Apart (placedSites Γ) (placedSites Δ) := placedSites_append_apart hap
  have hap' : Apart (placedSites Δ) (fun ℓ => formulaSites A w ℓ ∨ placedSites Γ ℓ) :=
    fun ℓ h h' => h'.elim (fun h' => hAΔ ℓ h' h) (fun h' => hΓΔ ℓ h' h)
  have hRΨ : Located (sitesUnion (placedSites Δ) (fun ℓ => formulaSites A w ℓ ∨ placedSites Γ ℓ))
      (Ψ.disjointUnion tΔ) := located_disjointUnion
    ((hΨ.1.2).mono fun ℓ h => by
      rw [placedSites_cons, formulaSites_dual] at h
      exact h.elim (fun h => .inr (.inl h)) (fun h => .inl h))
    ((placedTests_located Δ htΔ).mono fun _ => .inl)
  have hu : Located (fun ℓ => formulaSites A w ℓ ∨ placedSites Γ ℓ) (Φ.disjointUnion tΓ) :=
    located_disjointUnion ((hΦ.1.2).mono fun ℓ h => by
        rw [placedSites_cons] at h
        exact h.elim .inl .inr)
      ((placedTests_located Γ htΓ).mono fun _ => .inr)
  have hu₁ : (Φ.disjointUnion tΓ).NoSelectedRay (siteColours (placedSites Δ)) :=
    noSelectedRay_of_apart hap' hu
  have hK := cut_contracted_oneClassTree hMGU hapΦ hapΨ hap hΦ hΨ htΓ htΔ
  -- the solvable forest of `Ψ ⊎ tΔ`
  obtain ⟨s, hs⟩ := placedTests_inhabited [(A.dual, w)]
  obtain ⟨N, H⟩ : ∃ N, SolvableForest (Ψ.disjointUnion tΔ) (siteColours (placedSites Δ)) N :=
    solvableForest_of_oneClassTree (oneClassTree_left hapΨ hΨ htΔ hs)
  -- FC1, regrouped
  have hacyc : DependencyAcyclic ((Ψ.disjointUnion tΔ).disjointUnion (Φ.disjointUnion tΓ))
      selectStable :=
    (DependencyAcyclic.presentationEquiv_iff
      ((disjointUnion_interchange Φ tΔ Ψ tΓ).trans
        (((RawConstellation.disjointUnion_comm Φ Ψ).disjointUnion
          (RawConstellation.PresentationEquiv.refl _)).trans
          (disjointUnion_interchange Ψ tΔ Φ tΓ).symm))).mp
      (cut_dependencyAcyclic hapΦ hapΨ hap hΦ hΨ htΓ htΔ)
  obtain ⟨hone, -, hsc, -⟩ := reflection_contracted hMGU hRΨ hu hu₁ H hacyc hK.partner hK.connected
    hK.single
  exact ⟨hone, hacyc, connected_of_contracted hMGU hRΨ hu hu₁ H hK.connected, hsc⟩

end OneClass


end TranscendentalSyntax.MLL.ProbeFrozenCut
