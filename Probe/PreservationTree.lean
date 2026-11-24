import Probe.AssocBridges
import Probe.SequentLinks

/-!
# Probe (research only, #58 C3): the tree of the preservation step

Stage G4 of the formula-associativity probes (branch `research/c3-v0-formula-associativity`). For
a member `Φ` of `⟦⊢ C₁, C₂, C₃⟧ᵒ` and every test `T` of the sequent's root placement
(`placedTests`, the pre-tensor `t₁ ⊎ (t₂ ⊎ (t₃ ⊎ ∅))`), the union `Φ ⊎ T` is acyclic and every
star reaches every star (`preservation_tree`). This is the tree that the preservation step of the
associativity study uses (#58 issuecomment-7124748856): its connectivity rests on (A4).

- Site matching (stage 5's `placed_siteMatched`), with duality from (A4) (stage 4).
- The tree of the partitions (track B's `partition_tree_rootRight`): the star partition of `T` is a
  test partition of the placement (`placedTests_facts`' `TestFamily`), so it is orthogonal to the
  witnesses of `C₁ ⅋ (C₂ ⅋ C₃)` at the root placement (G1's `orth_rootRightWit_of_testFamily`,
  through track B's gluing); that of `Φ` is orthogonal to the dual witnesses (stage 7, through G1).
- Down to `Φ ⊎ T`: the forest by `SiteMatched.dependencyAcyclic`, the connectivity by
  `SiteMatched.linkReach`, every star of `Φ` holding a member-sign site (stage 6) and every star of
  `T` a test-sign site (`placedTests_facts`).

The statement does not mention a bracketing. The left one gives the same tree
(`preservation_tree_left`: track B's `partition_tree_rootLeft`, with G1's left bridges).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged, with track B's
probes. No `hMGU` is used.
-/

namespace TranscendentalSyntax.MLL.ProbeFormulaAssociativity

open SourceStellar LocalisedStellar
open LocalisedStellar.RelocPar (keys_bounded_rootRight partition_tree_rootRight rootLeftSites
  partition_tree_rootLeft)

/-- **G4, the tree of the preservation step.** For a member `Φ` of `⟦⊢ C₁, C₂, C₃⟧ᵒ` and a test
`T` of the sequent's root placement, `Φ ⊎ T` is acyclic and every star reaches every star. -/
theorem preservation_tree {C₁ C₂ C₃ : Formula} {Φ T : RawConstellation signature}
    (h : sequent [C₁, C₂, C₃] Φ) (hT : placedTests (rootPlacement [C₁, C₂, C₃] 0) T) :
    DependencyAcyclic (Φ.disjointUnion T) selectStable ∧
      ∀ o o' : (Φ.disjointUnion T).Occurrence,
        (Φ.disjointUnion T).LinkReach selectStable o.val o'.val := by
  have hΘ := rootPlacement_apart [C₁, C₂, C₃] 0
  have hne : rootPlacement [C₁, C₂, C₃] 0 ≠ [] := rootPlacement_ne_nil (List.cons_ne_nil _ _) 0
  have hsites := placedSites_rootPlacement_three C₁ C₂ C₃
  obtain ⟨N, hN⟩ := keys_bounded_rootRight C₁ C₂ C₃
  have hN' : ∀ ℓ, placedSites (rootPlacement [C₁, C₂, C₃] 0) ℓ → ℓ.key < N := by
    rw [hsites]; exact hN
  have H := placed_siteMatched hΘ h hT hN'
  obtain ⟨pT, -, fT, sT⟩ := placedTests_facts _ hΘ hN' hT
  have t := partition_tree_rootRight C₁ C₂ C₃ hN (isPart_starPartition H.uniqueB)
    (isPart_starPartition H.uniqueA)
    (fun ℓ h' => by rw [← hsites]; exact pT.loc.mem_of_starPartition h')
    (fun ℓ h' => by rw [← hsites]; exact h.1.2.mem_of_starPartition h')
    (orth_rootRightWit_of_testFamily hN fT)
    (orth_rootRightWitDual_of_dualWitFamily (placed_starPartition_orth hΘ hne hN' h))
  exact ⟨H.dependencyAcyclic t.symm.forest,
    H.linkReach t.symm.connected (fun k hk => placed_holdsSite hΘ hne h hk) sT⟩

/-- **G4 through the left bracketing**: the same statement, from track B's
`partition_tree_rootLeft` and G1's left bridges (`placedSites_rootPlacement_three_left`,
`orth_rootLeftWit_of_testFamily`, `orth_rootLeftWitDual_of_dualWitFamily`). -/
theorem preservation_tree_left {C₁ C₂ C₃ : Formula} {Φ T : RawConstellation signature}
    (h : sequent [C₁, C₂, C₃] Φ) (hT : placedTests (rootPlacement [C₁, C₂, C₃] 0) T) :
    DependencyAcyclic (Φ.disjointUnion T) selectStable ∧
      ∀ o o' : (Φ.disjointUnion T).Occurrence,
        (Φ.disjointUnion T).LinkReach selectStable o.val o'.val := by
  have hΘ := rootPlacement_apart [C₁, C₂, C₃] 0
  have hne : rootPlacement [C₁, C₂, C₃] 0 ≠ [] := rootPlacement_ne_nil (List.cons_ne_nil _ _) 0
  have hsites := placedSites_rootPlacement_three_left C₁ C₂ C₃
  obtain ⟨N, hN'⟩ := SitePartition.placed_keys_bounded (rootPlacement [C₁, C₂, C₃] 0)
  have hN : ∀ ℓ, rootLeftSites C₁ C₂ C₃ ℓ → ℓ.key < N := by
    rw [← hsites]; exact hN'
  have H := placed_siteMatched hΘ h hT hN'
  obtain ⟨pT, -, fT, sT⟩ := placedTests_facts _ hΘ hN' hT
  have t := partition_tree_rootLeft C₁ C₂ C₃ hN (isPart_starPartition H.uniqueB)
    (isPart_starPartition H.uniqueA)
    (fun ℓ h' => by rw [← hsites]; exact pT.loc.mem_of_starPartition h')
    (fun ℓ h' => by rw [← hsites]; exact h.1.2.mem_of_starPartition h')
    (orth_rootLeftWit_of_testFamily hN fT)
    (orth_rootLeftWitDual_of_dualWitFamily (placed_starPartition_orth hΘ hne hN' h))
  exact ⟨H.dependencyAcyclic t.symm.forest,
    H.linkReach t.symm.connected (fun k hk => placed_holdsSite hΘ hne h hk) sT⟩

end TranscendentalSyntax.MLL.ProbeFormulaAssociativity
