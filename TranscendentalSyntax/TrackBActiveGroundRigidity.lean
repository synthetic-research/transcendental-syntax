import TranscendentalSyntax.TrackBActivePairFixture
import TranscendentalSyntax.TrackBGroundSourceNormalization

/-!
## Active two-colour ground source: rigidity under every α-presentation

The selected nullary colours c₀,c₁ and neutral head a have no
variables. Every bijective independent source-star renaming is
therefore literally the identity on the complete four-indexed source.

This is a necessary universal-source normalization lemma for
2022 template-level dependency-edge classification.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

private theorem active_rename_nullary (ρ : Nat → Nat)
    (h : Head activeSignature) :
    Term.rename ρ (.app h Fin.elim0) = .app h Fin.elim0 := by
  change Term.app h (fun i => Term.rename ρ (Fin.elim0 i)) =
    Term.app h Fin.elim0
  congr 1
  funext i
  exact Fin.elim0 i

private theorem active_rename_positiveStar
    (ρ : Nat → Nat) (first : Bool) :
    renameStar ρ (activePositiveStar first) =
      activePositiveStar first := by
  funext i
  by_cases hi : i.val = 0
  · simp [renameStar, activePositiveStar, hi, activeNeutral,
      active_rename_nullary]
  · cases first <;>
      simp [renameStar, activePositiveStar, hi,
        activePositiveZero, activePositiveOne, active_rename_nullary]

private theorem active_rename_negativeStar
    (ρ : Nat → Nat) (first : Bool) :
    renameStar ρ (activeNegativeStar first) =
      activeNegativeStar first := by
  funext i
  cases first <;>
    simp [renameStar, activeNegativeStar,
      activeNegativeZero, activeNegativeOne, active_rename_nullary]

/-- Every independent bijective renaming of the indexed four-star
source leaves the raw constellation unchanged. -/
theorem active_renameRaw (ρ : Nat → VariablePermutation) :
    renameRawConstellation ρ activeRaw = activeRaw := by
  funext i
  by_cases h0 : i = 0
  · subst i
    simp [renameRawConstellation, renameRawStar, activeRaw,
      active_rename_positiveStar]
  · by_cases h1 : i = 1
    · subst i
      simp [renameRawConstellation, renameRawStar, activeRaw,
        active_rename_negativeStar]
    · by_cases h2 : i = 2
      · subst i
        simp [renameRawConstellation, renameRawStar, activeRaw,
          active_rename_positiveStar]
      · by_cases h3 : i = 3
        · subst i
          simp [renameRawConstellation, renameRawStar, activeRaw,
            active_rename_negativeStar]
        · simp [renameRawConstellation, activeRaw, h0, h1, h2, h3]

/-- Every diagram representative of the quotient-level active
ground constellation uses exactly the same four raw ground stars.
No canonical α-representative assumption is made. -/
theorem active_raw_eq
    (δ : DiagramOver (quotientOfRaw activeRaw) activeColours) :
    δ.raw = activeRaw := by
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming
    (activeDiagram true) δ
  have h : renameRawConstellation ρ activeRaw = δ.raw := by
    simpa only [activeDiagram, presentedDiagramOver] using hρ
  rw [active_renameRaw] at h
  exact h.symm

/-- Every source-labelled vertex of any presented diagram over the
chosen quotient comes from one of exactly four source indices. -/
theorem active_vertex_label_four
    (δ : DiagramOver (quotientOfRaw activeRaw) activeColours)
    (v : Fin δ.diagram.presentation.graph.vertexCount) :
    δ.diagram.presentation.map.vertex v = 0 ∨
    δ.diagram.presentation.map.vertex v = 1 ∨
    δ.diagram.presentation.map.vertex v = 2 ∨
    δ.diagram.presentation.map.vertex v = 3 := by
  let i := δ.diagram.presentation.map.vertex v
  have hv : Occurs δ.raw i := δ.diagram.presentation.map.vertexDefined v
  have heq : Occurs δ.raw i = Occurs activeRaw i :=
    congrArg (fun f : RawConstellation activeSignature => Occurs f i)
      (active_raw_eq δ)
  have hocc : Occurs activeRaw i := heq ▸ hv
  by_cases h0 : i = 0
  · exact Or.inl h0
  · by_cases h1 : i = 1
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : i = 2
      · exact Or.inr (Or.inr (Or.inl h2))
      · by_cases h3 : i = 3
        · exact Or.inr (Or.inr (Or.inr h3))
        · have hn : activeRaw i = none := by
            simp [activeRaw, h0, h1, h2, h3]
          have nh : ¬ Occurs activeRaw i := by
            simp [Occurs, hn]
          exact False.elim (nh hocc)

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
