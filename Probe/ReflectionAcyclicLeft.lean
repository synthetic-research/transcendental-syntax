import Probe.ReflectionAcyclic
import Probe.RelocParLeft

/-!
# Probe (research only, #58 C3): the acyclicity of the reflection step, left bracketing

Stage G3-left of the formula-associativity probes (branch `research/c3-v0-formula-associativity`).
For a member `Φ` of `⟦⊢ C₁, C₂, C₃⟧ᵒ`, a test `u` of the left inner par `P₁₂`
(`rootLeftPar C₁ C₂`, track B) and a test `t₃` of `C₃` at `(2, [])`, the unions
`Φ ⊎ (u ⊎ t₃)` and `Φ ⊎ (t₃ ⊎ u)` are acyclic (`reflection_dependencyAcyclic_left`,
`reflection_dependencyAcyclic_left_swap`): G3 for the left bracketing.

- The assembly, at placement generality (`dependencyAcyclic_of_tree`). For a member `Φ` of an apart
  placement, and a test side `B` for its signs with no negative ray where the member sign is `−`,
  a tree of the star partitions of `B` (test signs) and `Φ` (member signs) makes `Φ ⊎ B` acyclic:
  `Φ ⊎ B` is weakly site-matched (stage G2), its uniqueness from stage 1 and `B`'s test side, its
  links designated (`designated_links`, with stage 2 where the sign is `+` and the hypothesis on `B`
  where it is `−`), its keys below the bound; the forest comes down
  (`WeakSiteMatched.dependencyAcyclic`). Duality is not asked.
- The left instance:
  - `B` is `u ⊎ t₃` (or `t₃ ⊎ u`): a test side by track B's `testSide_rootLeftPar` and `C₃`'s
    interface, for the sequent's signs (G1's `hasLeafSigns_rootPlacement_three`), on apart sites;
  - no negative ray where the sign is `−` (`testsLeft_no_negativeRay`): `u` by track B's
    `signNormalForm_rootLeftPar` with `placedSign_eq_rootLeftParSign`, `t₃` by `C₃`'s
    `SignNormalForm`;
  - the tree is track B's `partition_tree_rootLeft`, with `P(u ⊎ t₃)` (or `P(t₃ ⊎ u)`) from
    `tests_starPartition_orth_rootLeft` (or its `_swap`) and `P(Φ)` from stage 7 through G1's
    `orth_rootLeftWitDual_of_dualWitFamily`.

Connectivity is not claimed: it would need the duality of the designated pairs.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged, with track B's
probes. No `hMGU` is used.
-/

namespace TranscendentalSyntax.MLL.ProbeFormulaAssociativity

open SourceStellar LocalisedStellar
open SitePartition (Tree)
open LocalisedStellar.RelocPar (rootLeftSites rootLeftPar rootLeftParSites rootLeftParSites_apart
  testSide_rootLeftPar signNormalForm_rootLeftPar placedSign_eq_rootLeftParSign
  tests_starPartition_orth_rootLeft tests_starPartition_orth_rootLeft_swap
  partition_tree_rootLeft)

/-! ## The assembly at placement generality -/

section Assembly

/-- **A member and a test side in sign normal form, whose star partitions make a tree, make an
acyclic union.** For a member `Φ` of `placed Θ`, `Θ` apart, a test side `B` for the placement's
signs with no negative ray where the member sign is `−`, and a tree of the star partitions of `B`
(test signs) and `Φ` (member signs), `Φ ⊎ B` is acyclic. -/
theorem dependencyAcyclic_of_tree {Θ : Placement} (hΘ : PlacedApart Θ)
    {Φ B : RawConstellation signature} (h : placed Θ Φ)
    (pB : TestSide B (placedSites Θ) (placedSign Θ))
    (hneg : ∀ {ℓ : StableSite} {k p : Nat} {q : Term signature}, placedSign Θ ℓ = false →
      B.rayRef k p = some (siteRay false ℓ q) → False)
    {N : Nat} (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)
    (t : Tree N (starPartition B (fun ℓ => !placedSign Θ ℓ)) (starPartition Φ (placedSign Θ))) :
    DependencyAcyclic (Φ.disjointUnion B) selectStable := by
  have H : WeakSiteMatched Φ B (placedSign Θ) (fun ℓ => !placedSign Θ ℓ) N :=
    { uniqueA := ⟨fun h₁ h₂ => placed_memberSign_unique hΘ h h₁ h₂⟩
      uniqueB := ⟨pB.uniq⟩
      links := fun hl => designated_links (placed_testSide hΘ h) pB
        (fun {ℓ k p k' p' t s} ht hs => by
          cases e : placedSign Θ ℓ
          · rw [e] at ht
            exact hneg e ht
          · rw [e] at hs
            exact placed_no_negativeRay_of_placedSign hΘ h e hs) hl
      keyA := fun ⟨_, _, h'⟩ => hN _ (h.1.2.rayRef_siteRay h').2
      keyB := fun ⟨_, _, h'⟩ => hN _ (pB.loc.rayRef_siteRay h').2 }
  exact H.dependencyAcyclic t.symm.forest

/-- **No negative ray in a union where neither side has one.** -/
theorem no_negativeRay_disjointUnion {A B : RawConstellation signature} {ℓ : StableSite}
    (hA : ∀ {k p : Nat} {q : Term signature}, A.rayRef k p = some (siteRay false ℓ q) → False)
    (hB : ∀ {k p : Nat} {q : Term signature}, B.rayRef k p = some (siteRay false ℓ q) → False)
    {k p : Nat} {q : Term signature}
    (hq : (A.disjointUnion B).rayRef k p = some (siteRay false ℓ q)) : False := by
  rw [RawConstellation.rayRef_disjointUnion] at hq
  split at hq
  · exact hA hq
  · exact hB hq

end Assembly

/-! ## The left bracketing -/

section Left

variable {C₁ C₂ C₃ : Formula}

/-- **A test of `P₁₂` carries no negative ray where the sequent's sign is `−`**: track B's
`signNormalForm_rootLeftPar`, through `placedSign_eq_rootLeftParSign`. -/
theorem rootLeftParTests_no_negativeRay {u : RawConstellation signature}
    (hu : neg (rootLeftParSites C₁ C₂) (rootLeftPar C₁ C₂) u) {ℓ : StableSite}
    (hσ : placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ = false) {k p : Nat} {q : Term signature}
    (hq : u.rayRef k p = some (siteRay false ℓ q)) : False := by
  have hℓ : rootLeftParSites C₁ C₂ ℓ := (hu.1.2.rayRef_siteRay hq).2
  rw [placedSign_eq_rootLeftParSign C₁ C₂ C₃ hℓ] at hσ
  exact (signNormalForm_rootLeftPar C₁ C₂).2 ℓ hℓ hσ u hu _ _ _ hq

/-- **A test of `C₃` at `(2, [])` carries no negative ray where the sequent's sign is `−`**:
`C₃`'s `SignNormalForm`. -/
theorem thirdTests_no_negativeRay {t₃ : RawConstellation signature} (ht₃ : tests C₃ (2, []) t₃)
    {ℓ : StableSite} (hσ : placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ = false) {k p : Nat}
    {q : Term signature} (hq : t₃.rayRef k p = some (siteRay false ℓ q)) : False := by
  have hℓ : formulaSites C₃ (2, []) ℓ := (ht₃.1.2.rayRef_siteRay hq).2
  have hs := placedSign_eq_leafSign (rootPlacement_apart [C₁, C₂, C₃] 0)
    (c := (C₃, (2, []))) (by simp [rootPlacement]) hℓ
  rw [hσ] at hs
  have hneg : isNegativeLeaf C₃ (2, []) ℓ = true := by
    cases e : isNegativeLeaf C₃ (2, []) ℓ
    · simp [leafSign, e] at hs
    · rfl
  exact ((signNormalForm_and_dual C₃).1 (2, [])).2 ℓ hℓ hneg t₃ ht₃ _ _ _ hq

/-- **The tests' side of the left bracketing carries no negative ray where the sequent's sign is
`−`**, in the order `u ⊎ t₃`. -/
theorem testsLeft_no_negativeRay {u t₃ : RawConstellation signature}
    (hu : neg (rootLeftParSites C₁ C₂) (rootLeftPar C₁ C₂) u) (ht₃ : tests C₃ (2, []) t₃)
    {ℓ : StableSite} (hσ : placedSign (rootPlacement [C₁, C₂, C₃] 0) ℓ = false) {k p : Nat}
    {q : Term signature} (hq : (u.disjointUnion t₃).rayRef k p = some (siteRay false ℓ q)) :
    False :=
  no_negativeRay_disjointUnion (rootLeftParTests_no_negativeRay hu hσ)
    (thirdTests_no_negativeRay ht₃ hσ) hq

/-- **The tests' side of the left bracketing is a test side** for the sequent's signs, in the order
`u ⊎ t₃`. -/
theorem testSide_testsLeft {u t₃ : RawConstellation signature}
    (hu : neg (rootLeftParSites C₁ C₂) (rootLeftPar C₁ C₂) u) (ht₃ : tests C₃ (2, []) t₃) :
    TestSide (u.disjointUnion t₃) (placedSites (rootPlacement [C₁, C₂, C₃] 0))
      (placedSign (rootPlacement [C₁, C₂, C₃] 0)) := by
  obtain ⟨h₁, h₂, h₃⟩ := hasLeafSigns_rootPlacement_three C₁ C₂ C₃
  exact TestSide.union (testSide_rootLeftPar h₁ h₂ hu)
    ((interface_interp_of_hasLeafSigns C₃ _ h₃).test_facts ht₃).1
    (rootLeftParSites_apart C₁ C₂ C₃)
    (fun ℓ hℓ => by rw [placedSites_rootPlacement_three_left]; exact hℓ)

/-- **G3-left, the acyclicity of the reflection step for the left bracketing.** For a member `Φ`
of `⟦⊢ C₁, C₂, C₃⟧ᵒ`, a test `u` of `P₁₂` and a test `t₃` of `C₃` at `(2, [])`, `Φ ⊎ (u ⊎ t₃)` is
acyclic. -/
theorem reflection_dependencyAcyclic_left {Φ u t₃ : RawConstellation signature}
    (h : sequent [C₁, C₂, C₃] Φ) (hu : neg (rootLeftParSites C₁ C₂) (rootLeftPar C₁ C₂) u)
    (ht₃ : tests C₃ (2, []) t₃) :
    DependencyAcyclic (Φ.disjointUnion (u.disjointUnion t₃)) selectStable := by
  have hΘ := rootPlacement_apart [C₁, C₂, C₃] 0
  have hne : rootPlacement [C₁, C₂, C₃] 0 ≠ [] := rootPlacement_ne_nil (List.cons_ne_nil _ _) 0
  have hsites := placedSites_rootPlacement_three_left C₁ C₂ C₃
  obtain ⟨h₁, h₂, h₃⟩ := hasLeafSigns_rootPlacement_three C₁ C₂ C₃
  obtain ⟨N, hN'⟩ := SitePartition.placed_keys_bounded (rootPlacement [C₁, C₂, C₃] 0)
  have hN : ∀ ℓ, rootLeftSites C₁ C₂ C₃ ℓ → ℓ.key < N := by
    rw [← hsites]; exact hN'
  have pB := testSide_testsLeft hu ht₃
  have t := partition_tree_rootLeft C₁ C₂ C₃ hN (isPart_starPartition ⟨pB.uniq⟩)
    (isPart_starPartition ⟨fun h₁ h₂ => placed_memberSign_unique hΘ h h₁ h₂⟩)
    (fun ℓ h' => by rw [← hsites]; exact pB.loc.mem_of_starPartition h')
    (fun ℓ h' => by rw [← hsites]; exact h.1.2.mem_of_starPartition h')
    (tests_starPartition_orth_rootLeft h₁ h₂ h₃ hN hu ht₃)
    (orth_rootLeftWitDual_of_dualWitFamily (placed_starPartition_orth hΘ hne hN' h))
  exact dependencyAcyclic_of_tree hΘ h pB (fun hσ hq => testsLeft_no_negativeRay hu ht₃ hσ hq)
    hN' t

/-- **G3-left in the order `t₃ ⊎ u`**: `Φ ⊎ (t₃ ⊎ u)` is acyclic. -/
theorem reflection_dependencyAcyclic_left_swap {Φ u t₃ : RawConstellation signature}
    (h : sequent [C₁, C₂, C₃] Φ) (hu : neg (rootLeftParSites C₁ C₂) (rootLeftPar C₁ C₂) u)
    (ht₃ : tests C₃ (2, []) t₃) :
    DependencyAcyclic (Φ.disjointUnion (t₃.disjointUnion u)) selectStable := by
  have hΘ := rootPlacement_apart [C₁, C₂, C₃] 0
  have hne : rootPlacement [C₁, C₂, C₃] 0 ≠ [] := rootPlacement_ne_nil (List.cons_ne_nil _ _) 0
  have hsites := placedSites_rootPlacement_three_left C₁ C₂ C₃
  obtain ⟨h₁, h₂, h₃⟩ := hasLeafSigns_rootPlacement_three C₁ C₂ C₃
  obtain ⟨N, hN'⟩ := SitePartition.placed_keys_bounded (rootPlacement [C₁, C₂, C₃] 0)
  have hN : ∀ ℓ, rootLeftSites C₁ C₂ C₃ ℓ → ℓ.key < N := by
    rw [← hsites]; exact hN'
  have pB : TestSide (t₃.disjointUnion u) (placedSites (rootPlacement [C₁, C₂, C₃] 0))
      (placedSign (rootPlacement [C₁, C₂, C₃] 0)) :=
    TestSide.union ((interface_interp_of_hasLeafSigns C₃ _ h₃).test_facts ht₃).1
      (testSide_rootLeftPar h₁ h₂ hu) (fun ℓ h₃' h' => rootLeftParSites_apart C₁ C₂ C₃ ℓ h' h₃')
      (fun ℓ hℓ => by rw [hsites]; exact hℓ.elim .inr .inl)
  have t := partition_tree_rootLeft C₁ C₂ C₃ hN (isPart_starPartition ⟨pB.uniq⟩)
    (isPart_starPartition ⟨fun h₁ h₂ => placed_memberSign_unique hΘ h h₁ h₂⟩)
    (fun ℓ h' => by rw [← hsites]; exact pB.loc.mem_of_starPartition h')
    (fun ℓ h' => by rw [← hsites]; exact h.1.2.mem_of_starPartition h')
    (tests_starPartition_orth_rootLeft_swap h₁ h₂ h₃ hN hu ht₃)
    (orth_rootLeftWitDual_of_dualWitFamily (placed_starPartition_orth hΘ hne hN' h))
  exact dependencyAcyclic_of_tree hΘ h pB
    (fun hσ hq => no_negativeRay_disjointUnion (thirdTests_no_negativeRay ht₃ hσ)
      (rootLeftParTests_no_negativeRay hu hσ) hq) hN' t

end Left

end TranscendentalSyntax.MLL.ProbeFormulaAssociativity
