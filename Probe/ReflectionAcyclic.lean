import Probe.AssocBridges
import Probe.WeakSiteMatched
import Probe.SequentLinks

/-!
# Probe (research only, #58 C3): the acyclicity of the reflection step

Stage G3 of the formula-associativity probes (branch `research/c3-v0-formula-associativity`). For a
member `Φ` of `⟦⊢ C₁, C₂, C₃⟧ᵒ`, a test `t₁` of `C₁` at `(0, [])` and a test `u` of the inner par
`P₂₃` (`rootPar C₂ C₃`, track B), the union `Φ ⊎ (t₁ ⊎ u)` is acyclic
(`reflection_dependencyAcyclic`). This is step 2 of the reflection argument (#58
issuecomment-7124530485): acyclicity from the partitions and the normal forms alone,
independently of any orthogonality of `Φ ⊎ t₁` with `u`.

- The weak site matching (stage G2), for the member signs on `Φ` and the test signs on `t₁ ⊎ u`:
  - at most one member-sign ray of `Φ` at each site (stage 1);
  - at most one test-sign ray of `t₁ ⊎ u` at each site: `t₁` is a test side by the interface of
    `C₁`, `u` by track B's `testSide_rootPar`, for the sequent's signs (`hasLeafSigns_placedSign`),
    and their sites are apart (`TestSide.union`);
  - designated links (`designated_links`): no link inside `Φ` (stage 1) or inside `t₁ ⊎ u` (its
    test side), and the wrong-sign pairs never meet: where the sequent's sign is `+`, `Φ` has no
    negative ray (stage 2); where it is `−`, `t₁ ⊎ u` has none (`testsRight_no_negativeRay`:
    `SignNormalForm` for `C₁`, track B's `signNormalForm_rootPar` with `placedSign_eq_rootParSign`
    for `u`);
  - the keys below a bound of the sequent's sites (`keys_bounded_rootRight`).
  Duality is not asked: it is not known for `Φ` against a test of `P₂₃`.
- The tree of the partitions (track B's `partition_tree_rootRight`): the star partition of
  `t₁ ⊎ u` is orthogonal to the witnesses of `C₁ ⅋ (C₂ ⅋ C₃)` at the root placement
  (`tests_starPartition_orth_rootRight`), and that of `Φ` to its dual witnesses (stage 7, through
  G1's `orth_rootRightWitDual_of_dualWitFamily`). Its forest comes down to `Φ ⊎ (t₁ ⊎ u)`
  (`WeakSiteMatched.dependencyAcyclic`).

Connectivity of `Φ ⊎ (t₁ ⊎ u)` is not claimed: it would need the duality of the designated pairs.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged, with track B's
probes. No `hMGU` is used. The left bracketing is not done here: it needs the tests of
`P₁₂ = ⟦C₁⟧ ⅋ ⟦C₂⟧` (their test side, sign normal form and star partitions), which track B is
adding.
-/

namespace TranscendentalSyntax.MLL.ProbeFormulaAssociativity

open SourceStellar LocalisedStellar
open SitePartition.RelocPar (rootParSites rootRightSites rootParSites_apart)
open LocalisedStellar.RelocPar (rootPar testSide_rootPar signNormalForm_rootPar
  placedSign_eq_rootParSign keys_bounded_rootRight tests_starPartition_orth_rootRight
  partition_tree_rootRight)

/-- **The tests' side of the right bracketing carries no negative ray where the sequent's sign is
`−`**: `t₁` by `SignNormalForm` for `C₁`, `u` by track B's `signNormalForm_rootPar`. -/
theorem testsRight_no_negativeRay {C₁ C₂ C₃ : Formula} {t₁ u : RawConstellation signature}
    (ht₁ : tests C₁ (0, []) t₁) (hu : neg (rootParSites C₂ C₃) (rootPar C₂ C₃) u)
    {ℓ : StableSite} (hσ : placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ = false) {k p : Nat}
    {q : Term signature} (hq : (t₁.disjointUnion u).rayRef k p = some (siteRay false ℓ q)) :
    False := by
  rw [RawConstellation.rayRef_disjointUnion] at hq
  split at hq
  · have hℓ : formulaSites C₁ (0, []) ℓ := (ht₁.1.2.rayRef_siteRay hq).2
    have hs := placedSign_eq_leafSign (rootPlacement_apart [C₁, C₂, C₃] 0)
      (c := (C₁, (0, []))) (by simp [rootPlacement]) hℓ
    rw [hσ] at hs
    have hneg : isNegativeLeaf C₁ (0, []) ℓ = true := by
      cases e : isNegativeLeaf C₁ (0, []) ℓ
      · simp [leafSign, e] at hs
      · rfl
    exact ((signNormalForm_and_dual C₁).1 (0, [])).2 ℓ hℓ hneg t₁ ht₁ _ _ _ hq
  · have hℓ : rootParSites C₂ C₃ ℓ := (hu.1.2.rayRef_siteRay hq).2
    rw [placedSign_eq_rootParSign C₁ C₂ C₃ hℓ] at hσ
    exact (signNormalForm_rootPar C₂ C₃).2 ℓ hℓ hσ u hu _ _ _ hq

/-- **G3, the acyclicity of the reflection step.** For a member `Φ` of `⟦⊢ C₁, C₂, C₃⟧ᵒ`, a test
`t₁` of `C₁` at `(0, [])` and a test `u` of `P₂₃`, `Φ ⊎ (t₁ ⊎ u)` is acyclic. -/
theorem reflection_dependencyAcyclic {C₁ C₂ C₃ : Formula} {Φ t₁ u : RawConstellation signature}
    (h : sequent [C₁, C₂, C₃] Φ) (ht₁ : tests C₁ (0, []) t₁)
    (hu : neg (rootParSites C₂ C₃) (rootPar C₂ C₃) u) :
    DependencyAcyclic (Φ.disjointUnion (t₁.disjointUnion u)) selectStable := by
  have hΘ := rootPlacement_apart [C₁, C₂, C₃] 0
  have hne : rootPlacement [C₁, C₂, C₃] 0 ≠ [] := rootPlacement_ne_nil (List.cons_ne_nil _ _) 0
  have hsites := placedSites_rootPlacement_three C₁ C₂ C₃
  obtain ⟨h₁, h₂, h₃⟩ := hasLeafSigns_rootPlacement_three C₁ C₂ C₃
  obtain ⟨N, hN⟩ := keys_bounded_rootRight C₁ C₂ C₃
  have hN' : ∀ ℓ, placedSites (rootPlacement [C₁, C₂, C₃] 0) ℓ → ℓ.key < N := by
    rw [hsites]; exact hN
  have p₁ : TestSide t₁ (formulaSites C₁ (0, [])) (placedSign (rootPlacement [C₁, C₂, C₃] 0)) :=
    ((interface_interp_of_hasLeafSigns C₁ _ h₁).test_facts ht₁).1
  have pB : TestSide (t₁.disjointUnion u) (placedSites (rootPlacement [C₁, C₂, C₃] 0))
      (placedSign (rootPlacement [C₁, C₂, C₃] 0)) :=
    TestSide.union p₁ (testSide_rootPar h₂ h₃ hu) (rootParSites_apart C₁ C₂ C₃)
      (fun ℓ hℓ => by rw [hsites]; exact hℓ)
  have pΦ := placed_testSide hΘ h
  have H : WeakSiteMatched Φ (t₁.disjointUnion u) (placedSign (rootPlacement [C₁, C₂, C₃] 0))
      (fun ℓ => !placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ) N :=
    { uniqueA := ⟨fun h₁ h₂ => placed_memberSign_unique hΘ h h₁ h₂⟩
      uniqueB := ⟨pB.uniq⟩
      links := fun hl => designated_links pΦ pB (fun {ℓ k p k' p' t s} ht hs => by
          cases e : placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ
          · rw [e] at ht
            exact testsRight_no_negativeRay ht₁ hu e ht
          · rw [e] at hs
            exact placed_no_negativeRay_of_placedSign hΘ h e hs) hl
      keyA := fun ⟨_, _, h'⟩ => hN' _ (h.1.2.rayRef_siteRay h').2
      keyB := fun ⟨_, _, h'⟩ => hN' _ (pB.loc.rayRef_siteRay h').2 }
  have t := partition_tree_rootRight C₁ C₂ C₃ hN (isPart_starPartition H.uniqueB)
    (isPart_starPartition H.uniqueA)
    (fun ℓ h' => by rw [← hsites]; exact pB.loc.mem_of_starPartition h')
    (fun ℓ h' => by rw [← hsites]; exact h.1.2.mem_of_starPartition h')
    (tests_starPartition_orth_rootRight h₁ h₂ h₃ hN ht₁ hu)
    (orth_rootRightWitDual_of_dualWitFamily (placed_starPartition_orth hΘ hne hN' h))
  exact H.dependencyAcyclic t.symm.forest

end TranscendentalSyntax.MLL.ProbeFormulaAssociativity
