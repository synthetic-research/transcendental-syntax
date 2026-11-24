import Probe.CutOneClass

/-!
# Probe (research only, #58 C3): the closure of the frozen cut, the same-address form

Stage FC of the frozen-cut probes (branch `research/c3-v0-formula-associativity`). For a member
`Φ` of `⊢ A, Γ` (`placed ((A, w) :: Γ)`) and a member `Ψ` of `⊢ A^⊥, Δ`
(`placed ((A.dual, w) :: Δ)`), `A` and `A^⊥` at one address, the three placements apart
(`PlacedApart` of both and of `Γ ++ Δ`), under `hMGU`:

`placed (Γ ++ Δ) (freeze (formulaSites A w) (contracted hMGU (Φ ⊎ Ψ)
  (siteColours (formulaSites A w))))` (`cut_closure`).

So the frozen contraction of the cut at the sites of `A` is a member of the conclusion of the cut.
`Γ` and `Δ` may be empty: with both empty the conclusion is `placed []` (`cut_closure_nil`), and
with one empty it is the other context's placement (`cut_closure_left`, `cut_closure_right`).

**The proof.** By the core's `frozen_mem` (contracting `A`'s sites in `Φ ⊎ Ψ`), for every test `T`
of `Γ ++ Δ`, it suffices that `(Φ ⊎ Ψ) ⊎ T` is a one-class tree. Up to presentation `T` is
`tΓ ⊎ tΔ` (`placedTests_append_split`), and `(Φ ⊎ Ψ) ⊎ (tΓ ⊎ tΔ)` is the cut union
`(Ψ ⊎ tΔ) ⊎ (Φ ⊎ tΓ)` regrouped, a one-class tree by `cut_oneClassTree` (FC1–FC3).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units;
`hMGU` the only hypothesis beyond the placements.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.TreeExecution (siteColours contracted freeze)
open ProbeFormulaAssociativity (frozen_mem located_disjointUnion)
open ProbeBlockDecomposition (placedTests_append_split placedTests_inhabited)

/-! ## The closure of the frozen cut -/

section Closure

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w : SequentVertex} {Γ Δ : Placement}

/-- **FC, the closure of the frozen cut, in the same-address form**: for a member `Φ` of `⊢ A, Γ`
and a member `Ψ` of `⊢ A^⊥, Δ` (one address for `A` and `A^⊥`), the three placements apart, under
`hMGU`, the contraction of `Φ ⊎ Ψ` at the sites of `A`, frozen there, is a member of
`⊢ Γ, Δ`. -/
theorem cut_closure (hapΦ : PlacedApart ((A, w) :: Γ))
    (hapΨ : PlacedApart ((A.dual, w) :: Δ)) (hap : PlacedApart (Γ ++ Δ))
    {Φ Ψ : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) :
    placed (Γ ++ Δ) (freeze (formulaSites A w) (contracted hMGU (Φ.disjointUnion Ψ)
      (siteColours (formulaSites A w)))) := by
  have hAΓ : Apart (formulaSites A w) (placedSites Γ) := formulaSites_apart_placed hapΦ.head
  have hAΔ : Apart (formulaSites A w) (placedSites Δ) := by
    have := formulaSites_apart_placed (C := A.dual) (w := w) hapΨ.head
    rwa [formulaSites_dual] at this
  have hapA : Apart (formulaSites A w) (placedSites (Γ ++ Δ)) := fun ℓ h h' => by
    rw [placedSites_append] at h'
    exact h'.elim (fun h' => hAΓ ℓ h h') (fun h' => hAΔ ℓ h h')
  have hR : Located (sitesUnion (formulaSites A w) (placedSites (Γ ++ Δ))) (Φ.disjointUnion Ψ) :=
    located_disjointUnion
      ((hΦ.1.2).mono fun ℓ h => by
        rw [placedSites_cons] at h
        rw [placedSites_append]
        exact h.elim .inl fun h => .inr (.inl h))
      ((hΨ.1.2).mono fun ℓ h => by
        rw [placedSites_cons, formulaSites_dual] at h
        rw [placedSites_append]
        exact h.elim .inl fun h => .inr (.inr h))
  refine frozen_mem hMGU hapA hR (Tens := placedTests (Γ ++ Δ)) (P := placed (Γ ++ Δ))
    (fun _ hT => placedTests_located (Γ ++ Δ) hT) (fun _ hU hO => ⟨hU, hO⟩)
    (fun T hT => ?_) (placedTests_inhabited (Γ ++ Δ))
  obtain ⟨tΓ, tΔ, htΓ, htΔ, ⟨e⟩⟩ := placedTests_append_split Γ Δ hT
  -- `(Φ ⊎ Ψ) ⊎ T` is `(Ψ ⊎ tΔ) ⊎ (Φ ⊎ tΓ)`, regrouped
  exact (cut_oneClassTree hMGU hapΦ hapΨ hap hΦ hΨ htΓ htΔ).of_presentationEquiv
    ((disjointUnion_interchange Ψ tΔ Φ tΓ).trans
      (((RawConstellation.disjointUnion_comm Ψ Φ).disjointUnion
        (RawConstellation.disjointUnion_comm tΔ tΓ)).trans
        ((RawConstellation.PresentationEquiv.refl _).disjointUnion e)))

end Closure

/-! ## Empty contexts -/

section Empty

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w : SequentVertex}

/-- **The closure with both contexts empty**: `⊢ A` against `⊢ A^⊥`, the conclusion `⊢` (the empty
sequent). -/
theorem cut_closure_nil {Φ Ψ : RawConstellation signature} (hΦ : placed [(A, w)] Φ)
    (hΨ : placed [(A.dual, w)] Ψ) :
    placed [] (freeze (formulaSites A w) (contracted hMGU (Φ.disjointUnion Ψ)
      (siteColours (formulaSites A w)))) :=
  cut_closure hMGU (Γ := []) (Δ := []) (List.pairwise_singleton _ _)
    (List.pairwise_singleton _ _) List.Pairwise.nil hΦ hΨ

/-- **The closure with the right context empty**: `⊢ A, Γ` against `⊢ A^⊥`, the conclusion `⊢ Γ`. -/
theorem cut_closure_left {Γ : Placement} (hapΦ : PlacedApart ((A, w) :: Γ))
    {Φ Ψ : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed [(A.dual, w)] Ψ) :
    placed Γ (freeze (formulaSites A w) (contracted hMGU (Φ.disjointUnion Ψ)
      (siteColours (formulaSites A w)))) := by
  have h := cut_closure hMGU (Δ := []) hapΦ (List.pairwise_singleton _ _)
    (by simpa using hapΦ.tail) hΦ hΨ
  rwa [List.append_nil] at h

/-- **The closure with the left context empty**: `⊢ A` against `⊢ A^⊥, Δ`, the conclusion `⊢ Δ`. -/
theorem cut_closure_right {Δ : Placement} (hapΨ : PlacedApart ((A.dual, w) :: Δ))
    {Φ Ψ : RawConstellation signature} (hΦ : placed [(A, w)] Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) :
    placed Δ (freeze (formulaSites A w) (contracted hMGU (Φ.disjointUnion Ψ)
      (siteColours (formulaSites A w)))) :=
  cut_closure hMGU (Γ := []) (List.pairwise_singleton _ _) hapΨ hapΨ.tail hΦ hΨ

end Empty

end TranscendentalSyntax.MLL.ProbeFrozenCut
