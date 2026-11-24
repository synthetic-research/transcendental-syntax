import Probe.ThreeMembersAcyclic
import Probe.CutClosure

/-!
# Probe (research only, #58 C3): the tree of three members with two cuts

Stage T3 of the block-decomposition probes (branch `research/c3-v0-formula-associativity`). For a
member `Φ` of `⊢ A, Γ`, a member `Ψ` of `⊢ A^⊥, B, Δ'` and a member `Ω` of `⊢ B^⊥, Δ`, with the two
cuts' addresses and the contexts all apart, under `hMGU`: for every test `T` of `Γ ++ Δ' ++ Δ`, the
union `((Φ ⊎ Ψ) ⊎ Ω) ⊎ T` is a one-class tree (`three_members_oneClassTree`). `Φ ⊎ Ψ ⊎ Ω` itself
need not be connected.

**The proof.**
- **The residual at `B`** (`residual_mem`): `Ψ' = freeze L_B (contracted (Ψ ⊎ Ω))` is a member of
  `⊢ A^⊥, Δ', Δ`, the closure of the cut at `B` (`cut_closure`), with `B` at the head of `Ψ`'s
  placement by exchange (`placed_perm`).
- **The cut at `A`** (`cut_oneClassTree`) makes `(Ψ' ⊎ t) ⊎ (Φ ⊎ tΓ)` a one-class tree, for a test
  `t` of `Δ' ++ Δ`.
- **Lifting at `B`** (`three_members_lift`): freezing moves it to the contracted form
  (`freeze_contracted`), and `reflection_contracted` along the contraction of `Ψ ⊎ Ω` at the sites
  of `B` (a solvable forest by the cut at `B`), with the acyclicity of the three members
  (`three_members_acyclic`, the partition step), gives one class and at most one partner of
  `(Ψ ⊎ Ω) ⊎ (t ⊎ (Φ ⊎ tΓ))`, with connectivity lifted (A2).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units;
`hMGU` the only hypothesis beyond the placements.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.TreeExecution (SolvableForest siteColours contracted freeze
  noSelectedRay_of_apart freeze_contracted reflection_contracted)
open ProbeFormulaAssociativity (OneClassTree solvableForest_of_oneClassTree located_disjointUnion)
open ProbeBlockDecomposition (connected_of_contracted placedTests_append_split
  placedTests_inhabited exists_placedTests_append placedTests_universe)

section Three

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {w v : SequentVertex} {Γ Δ' Δ : Placement}

/-- **The residual of the cut at `B` is a member of `⊢ A^⊥, Δ', Δ`**: the closure of the cut of
`Ψ` (in its placement with `B` at the head) and `Ω`. -/
theorem residual_mem (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    {Ψ Ω : RawConstellation signature}
    (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ) (hΩ : placed ((B.dual, v) :: Δ) Ω) :
    placed ((A.dual, w) :: (Δ' ++ Δ)) (freeze (formulaSites B v)
      (contracted hMGU (Ψ.disjointUnion Ω) (siteColours (formulaSites B v)))) := by
  have I := cutInterface hap
  have hΨB : placed ((B, v) :: (A.dual, w) :: Δ') Ψ := placed_perm (List.Perm.swap _ _ _) hΨ
  exact cut_closure hMGU (Γ := (A.dual, w) :: Δ') (Δ := Δ) I.hΨB I.hΩ I.hA hΨB hΩ

include hMGU in
/-- **The solvable forest of the members at `B`.** `Ψ ⊎ Ω` is a solvable forest for the colours of
`B`, from the one-class tree of the cut at `B` with tests. -/
theorem solvableForest_at (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    {Ψ Ω : RawConstellation signature}
    (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ) (hΩ : placed ((B.dual, v) :: Δ) Ω) :
    ∃ N, SolvableForest (Ψ.disjointUnion Ω) (siteColours (formulaSites B v)) N := by
  have I := cutInterface hap
  have hΨB : placed ((B, v) :: (A.dual, w) :: Δ') Ψ := placed_perm (List.Perm.swap _ _ _) hΨ
  obtain ⟨tΓ, htΓ⟩ := placedTests_inhabited ((A.dual, w) :: Δ')
  obtain ⟨tΔ, htΔ⟩ := placedTests_inhabited Δ
  have h := cut_oneClassTree hMGU (Γ := (A.dual, w) :: Δ') (Δ := Δ) I.hΨB I.hΩ I.hA hΨB hΩ htΓ htΔ
  -- `(Ω ⊎ tΔ) ⊎ (Ψ ⊎ tΓ)`, regrouped with `Ψ ⊎ Ω` first
  exact solvableForest_of_oneClassTree (h.of_presentationEquiv
    ((disjointUnion_interchange Ω tΔ Ψ tΓ).trans
      ((RawConstellation.disjointUnion_comm Ω Ψ).disjointUnion
        (RawConstellation.disjointUnion_comm tΔ tΓ))))

end Three

section Lift

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {w v : SequentVertex} {Γ Δ' Δ : Placement}

include hMGU in
/-- **The union `(Ψ ⊎ Ω) ⊎ (t ⊎ (Φ ⊎ tΓ))` is a one-class tree**, for tests `t` of `Δ' ++ Δ` and
`tΓ` of `Γ`: the cut at `A` of the residual, lifted along the contraction at `B`. -/
theorem three_members_lift (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    {Φ Ψ Ω t tΓ : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ) (hΩ : placed ((B.dual, v) :: Δ) Ω)
    (htΓ : placedTests Γ tΓ) (ht : placedTests (Δ' ++ Δ) t) :
    OneClassTree ((Ψ.disjointUnion Ω).disjointUnion (t.disjointUnion (Φ.disjointUnion tΓ))) := by
  have I := cutInterface hap
  obtain ⟨tΔ', tΔ, htΔ', htΔ, ⟨e⟩⟩ := placedTests_append_split Δ' Δ ht
  -- the sites
  have hapL : Apart (formulaSites B v)
      (fun ℓ => formulaSites A w ℓ ∨ placedSites Γ ℓ ∨ placedSites Δ' ℓ ∨ placedSites Δ ℓ) :=
    fun ℓ h h' => h'.elim (fun h' => I.ab ℓ h' h) fun h' => h'.elim (fun h' => I.bΓ ℓ h h')
      fun h' => h'.elim (fun h' => I.bΔ' ℓ h h') (fun h' => I.bΔ ℓ h h')
  have hR : Located (sitesUnion (formulaSites B v)
      (fun ℓ => formulaSites A w ℓ ∨ placedSites Γ ℓ ∨ placedSites Δ' ℓ ∨ placedSites Δ ℓ))
      (Ψ.disjointUnion Ω) := located_disjointUnion
    ((hΨ.1.2).mono fun ℓ h => by
      rw [placedSites_cons, placedSites_cons, formulaSites_dual] at h
      rcases h with h | h | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr (.inr (.inl h))))
    ((hΩ.1.2).mono fun ℓ h => by
      rw [placedSites_cons, formulaSites_dual] at h
      exact h.elim .inl fun h => .inr (.inr (.inr (.inr h))))
  have hu : Located (fun ℓ => formulaSites A w ℓ ∨ placedSites Γ ℓ ∨ placedSites Δ' ℓ ∨
      placedSites Δ ℓ) (t.disjointUnion (Φ.disjointUnion tΓ)) :=
    located_disjointUnion ((placedTests_located (Δ' ++ Δ) ht).mono fun ℓ h => by
        rw [placedSites_append] at h
        exact h.elim (fun h => .inr (.inr (.inl h))) (fun h => .inr (.inr (.inr h))))
      (located_disjointUnion ((hΦ.1.2).mono fun ℓ h => by
          rw [placedSites_cons] at h
          exact h.elim .inl fun h => .inr (.inl h))
        ((placedTests_located Γ htΓ).mono fun _ h => .inr (.inl h)))
  have hu₁ : (t.disjointUnion (Φ.disjointUnion tΓ)).NoSelectedRay
      (siteColours (formulaSites B v)) := noSelectedRay_of_apart hapL hu
  -- the contracted form is a one-class tree
  have hO : OneClassTree ((freeze (formulaSites B v) (contracted hMGU (Ψ.disjointUnion Ω)
      (siteColours (formulaSites B v)))).disjointUnion (t.disjointUnion (Φ.disjointUnion tΓ))) := by
    have hm := residual_mem hMGU hap hΨ hΩ
    have hT := cut_oneClassTree hMGU (Γ := Γ) (Δ := Δ' ++ Δ) I.hΦ I.hA I.hΓΔ hΦ hm htΓ ht
    exact hT.of_presentationEquiv (RawConstellation.disjointUnion_assoc _ t _)
  obtain ⟨⟨i₁, -, i₃, i₄, i₅⟩, -⟩ := freeze_contracted hMGU hapL hR hu
  have hK : OneClassTree ((contracted hMGU (Ψ.disjointUnion Ω) (siteColours
      (formulaSites B v))).disjointUnion (t.disjointUnion (Φ.disjointUnion tΓ))) :=
    ⟨i₁.mp hO.partner, i₄.mp hO.acyclic, i₅.mp hO.connected, i₃.mp hO.single⟩
  -- the acyclicity of the three members, regrouped
  have hacyc₀ := three_members_acyclic hap hΦ hΨ hΩ htΓ htΔ' htΔ
  have hacyc : DependencyAcyclic ((Ψ.disjointUnion Ω).disjointUnion
      (t.disjointUnion (Φ.disjointUnion tΓ))) selectStable := by
    refine (DependencyAcyclic.presentationEquiv_iff ?_).mp hacyc₀
    exact ((unionLeftComm Φ Ω tΔ').disjointUnion
      (RawConstellation.disjointUnion_assoc Ψ tΔ tΓ)).trans
      (((disjointUnion_interchange Ω (Φ.disjointUnion tΔ') Ψ (tΔ.disjointUnion tΓ)).trans
        (((RawConstellation.disjointUnion_comm Ω Ψ).disjointUnion
          ((RawConstellation.disjointUnion_comm Φ tΔ').disjointUnion
            (RawConstellation.PresentationEquiv.refl _))).trans
        ((RawConstellation.PresentationEquiv.refl _).disjointUnion
          ((disjointUnion_interchange tΔ' Φ tΔ tΓ).trans
            (e.disjointUnion (RawConstellation.PresentationEquiv.refl _)))))))
  obtain ⟨N, H⟩ := solvableForest_at hMGU hap hΨ hΩ
  obtain ⟨hone, -, hsc, -⟩ := reflection_contracted hMGU hR hu hu₁ H hacyc hK.partner hK.connected
    hK.single
  exact ⟨hone, hacyc, connected_of_contracted hMGU hR hu hu₁ H hK.connected, hsc⟩

include hMGU in
/-- **T3, the tree of three members with two cuts**: for every test `T` of `Γ ++ (Δ' ++ Δ)`, the
union `((Φ ⊎ Ψ) ⊎ Ω) ⊎ T` is a one-class tree. -/
theorem three_members_oneClassTree (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    {Φ Ψ Ω T : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ) (hΩ : placed ((B.dual, v) :: Δ) Ω)
    (hT : placedTests (Γ ++ (Δ' ++ Δ)) T) :
    OneClassTree (((Φ.disjointUnion Ψ).disjointUnion Ω).disjointUnion T) := by
  obtain ⟨tΓ, t, htΓ, ht, ⟨e⟩⟩ := placedTests_append_split Γ (Δ' ++ Δ) hT
  -- `(Ψ ⊎ Ω) ⊎ (t ⊎ (Φ ⊎ tΓ))`, regrouped
  exact (three_members_lift hMGU hap hΦ hΨ hΩ htΓ ht).of_presentationEquiv
    (((RawConstellation.PresentationEquiv.refl _).disjointUnion (unionLeftComm t Φ tΓ)).trans
      ((unionLeftComm (Ψ.disjointUnion Ω) Φ (t.disjointUnion tΓ)).trans
        ((RawConstellation.disjointUnion_assoc Φ (Ψ.disjointUnion Ω)
          (t.disjointUnion tΓ)).symm.trans
          (((RawConstellation.disjointUnion_assoc Φ Ψ Ω).symm.disjointUnion
            (RawConstellation.disjointUnion_comm t tΓ)).trans
            ((RawConstellation.PresentationEquiv.refl _).disjointUnion e)))))

include hMGU in
/-- **T3, with the contexts' concatenation left-nested.** -/
theorem three_members_oneClassTree' (hap : PlacedApart ((A, w) :: (B, v) :: (Γ ++ (Δ' ++ Δ))))
    {Φ Ψ Ω T : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: (B, v) :: Δ') Ψ) (hΩ : placed ((B.dual, v) :: Δ) Ω)
    (hT : placedTests (Γ ++ Δ' ++ Δ) T) :
    OneClassTree (((Φ.disjointUnion Ψ).disjointUnion Ω).disjointUnion T) := by
  rw [List.append_assoc] at hT
  exact three_members_oneClassTree hMGU hap hΦ hΨ hΩ hT

end Lift

end TranscendentalSyntax.MLL.ProbeFrozenCut
