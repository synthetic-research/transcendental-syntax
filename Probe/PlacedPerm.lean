import Experiments.LocalisedStellar.Interpretation
import TranscendentalSyntax.DerivationPartitions

/-!
# Probe (research only, #58 C3): placements up to permutation

Support for the three-member tree (stage T3, branch `research/c3-v0-formula-associativity`). The
interpretation of a placement does not depend on the order of its formulas: its tests are permuted
up to presentation (`placedTests_perm`, the localised model's form of the library's
`OneClassBasis.placedTests_perm`), and its members are the same (`placed_perm`). So a member of
`⊢ A^⊥, B, Δ'` is one of `⊢ B, A^⊥, Δ'`, as the cut at `B` needs.

- Apartness depends on the addresses only, and on them up to sublist (`placedApart_of_snd_sublist`),
  so the apart placements of a cut configuration follow from the apartness of the combined
  interface.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar

/-! ## Apartness of sub-placements -/

/-- **A placement whose addresses form a sublist of an apart placement's is apart.** Formulas do
not matter. -/
theorem placedApart_of_snd_sublist {Θ Θ' : Placement}
    (s : (Θ'.map Prod.snd).Sublist (Θ.map Prod.snd)) (h : PlacedApart Θ) : PlacedApart Θ' := by
  have h' := (List.pairwise_map (f := Prod.snd)
    (R := fun w v => MLL.Apart (Below w) (Below v)) (l := Θ)).mpr h
  exact (List.pairwise_map (f := Prod.snd)
    (R := fun w v => MLL.Apart (Below w) (Below v)) (l := Θ')).mp (h'.sublist s)

/-- **Apartness does not depend on the order of the placement.** -/
theorem placedApart_perm {Θ Θ' : Placement} (p : Θ.Perm Θ') (h : PlacedApart Θ) :
    PlacedApart Θ' :=
  (List.Perm.pairwise_iff (R := fun c d : Formula × SequentVertex =>
    MLL.Apart (Below c.2) (Below d.2)) (fun {_ _} hxy ℓ h h' => hxy ℓ h' h) p).mp h

/-! ## Permutation of placements -/

/-- **Tests of a permuted placement are the tests of the placement, up to presentation.** -/
theorem placedTests_perm {Θ Θ' : Placement} (p : Θ.Perm Θ') :
    ∀ {T : RawConstellation signature}, placedTests Θ T →
      ∃ T', placedTests Θ' T' ∧ Nonempty (T.PresentationEquiv T') := by
  induction p with
  | nil => exact fun hT => ⟨_, hT, ⟨.refl _⟩⟩
  | cons x _ ih =>
      obtain ⟨C, w⟩ := x
      rintro _ ⟨a, t, ha, ht, rfl⟩
      obtain ⟨t', ht', ⟨e⟩⟩ := ih ht
      exact ⟨_, ⟨a, t', ha, ht', rfl⟩,
        ⟨(RawConstellation.PresentationEquiv.refl a).disjointUnion e⟩⟩
  | swap x y l =>
      obtain ⟨C, w⟩ := x
      obtain ⟨D, v⟩ := y
      rintro _ ⟨b, _, hb, ⟨a, t, ha, ht, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, _, ha, ⟨b, t, hb, ht, rfl⟩, rfl⟩, ⟨unionLeftComm b a t⟩⟩
  | trans _ _ ih₁ ih₂ =>
      intro T hT
      obtain ⟨T₁, h₁, ⟨e₁⟩⟩ := ih₁ hT
      obtain ⟨T₂, h₂, ⟨e₂⟩⟩ := ih₂ h₁
      exact ⟨T₂, h₂, ⟨e₁.trans e₂⟩⟩

/-- **The members of a placement do not depend on the order of its formulas.** -/
theorem placed_perm {Θ Θ' : Placement} (p : Θ.Perm Θ') {Φ : RawConstellation signature}
    (h : placed Θ Φ) : placed Θ' Φ := by
  have hs : placedSites Θ = placedSites Θ' := funext fun ℓ =>
    propext (SitePartition.placedSites_perm p ℓ)
  refine ⟨by rw [← hs]; exact h.1, fun T' hT' => ?_⟩
  obtain ⟨T, hT, ⟨e⟩⟩ := placedTests_perm p.symm hT'
  exact (h.2 T hT).of_equiv (e.symm.disjointUnion (RawConstellation.PresentationEquiv.refl Φ))
    fun ℓ hl => by rw [← hs]; exact hl

end TranscendentalSyntax.MLL.ProbeFrozenCut
