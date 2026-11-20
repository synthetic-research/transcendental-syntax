import TranscendentalSyntax.ComponentEntries
import TranscendentalSyntax.LinearFreezing
import TranscendentalSyntax.LocatedSwitchingBridge

/-!
# The source switching test executes to the located test

Item (iii)(c) of #58's C3 source-correspondence scoping note: the execution correspondence between
#294's stable form of the source-faithful switching test (`ProofStructure.stableTest?`, Def 4.27's
test at the stable sites) and #307's located switching test (`switchingTest`). A reconstruction
(#58's evidence label 6), on the library's ray-injective execution (`rayInjectiveExecutionRaw`),
which ES2022 Def 2.16 does not ask for, under `hMGU`, counting classes (one entry for each correct
saturated class), up to equivalence of presentations (multiplicities included). Its anchor is
thesis v2 §68.6, which pre-executes the tests "to obtain compact tests … made of stars for each
connected components linking inputs for atoms to unpolarised outputs corresponding to
conclusions", not ES2022, which runs the tests beside the vehicle (Def 5.4, Prop 5.7, Lemma 5.2).
Thesis §68.21 then reads correctness on `Φ^ax ⊎ Ex(Φ_S^φ)`, the pre-executed test beside the
vehicle; that corollary is not proved here.

**The execution.** `A = selectPosition`: the colours of the position sites, the internal links of
the switched syntax forest (#314's `selectPosition`). Partial execution `Ex_A`, on the library's
ray-injective execution, under `hMGU`.

**The theorem** (`ProofStructure.stableTest_execution`, `ProofStructure.exists_stableTest_execution`).
For a well-formed, well-typed, cut-free `ProofStructure` with conclusions labelled `Γ` and a
switching `ϕ` of `⊢ Γ`, `Ex_A(stableTest? (switchingOf ϕ))` and `rootedTest Γ ϕ` are equivalent
presentations. `rootedTest Γ ϕ` is `switchingTest Γ ϕ` with the root `q_{(k, ε)}(X)` of each
conclusion `k` added at the end of its root star: one star for each component of the switched
syntax forest, holding the address rays `−s_v(X)` of its leaves and, for the component of a
conclusion, that conclusion's root, which is §68.6's compact test at the stable sites. No
hypothesis on the formulas or the switching: the theorem is for every eligible structure.

**#307's steps 1–3** (`ProofStructure.switchingTest_of_execution`, `rootedTest_keepSites`).
`LocatedSwitchingTests` builds `switchingTest` by hand in three steps. Here: step 1 (fusing the
switched forest) is the partial execution `Ex_A`; step 2 (leaf rays `−s_v(X)`) is #294's stable
reading of the atoms' stars, which the stable test already has; step 3 (erasing the roots) is
`keepSites`, which removes the rays of no site colour, and `keepSites (rootedTest Γ ϕ) =
switchingTest Γ ϕ` holds as an equality. So the located test is the pre-executed stable test with
its roots erased, the erasure applied to the presentation `rootedTest`; that `keepSites` respects
equivalence of presentations is not proved, so it is not applied to `Ex_A` itself.

**The proof.**
- **Shapes** (`SourceStar`, `SourceShaped`, `ProofStructure.sourceShaped`). The stable test's
  stars are named by the vertices of `ST(⊢ Γ)`: an atom's `[−s_x(X), +p_x(X)]`, a tensor's, a par's
  kept and cut-off stars, and a conclusion's `[−p_{(k,ε)}(X), q_{(k,ε)}(X)]`; each shape occurs
  (through #216's names and `SequentTestCorrespondence`'s pieces), with at most one partner (#294's
  `stable_linearPair`) and no cycle at the position sites (#314's `stableUnion_positionAcyclic`).
- **Unique partners, equal links and one variable** follow, so every component is a tree and its
  entry is the star of its free rays (#209, #220).
- **Components** (`shapeImage`, `SourceShaped.descent`, `BottomVertex.inj`). A star goes to the
  star of the located test holding its vertices (`seqStar`); linked stars go to one star. Going
  down along positive position rays, each star reaches a root star (a conclusion's, or a cut-off
  premise's), and distinct roots go to distinct stars (`CutRoute.inj`), so the components match
  the stars of `rootedTest Γ ϕ` one for one.
- **Entries** (`ComponentEntries`). The rays of no position colour of a component are its leaves'
  address rays and its root, and they are, one for one, the rays of its star of the rooted test
  (`switchingTest_ray`, the converse of #314's `switchingTest_rayRef`).

**What is not claimed.**
- ES2022's side-by-side reading (Prop 5.7, Lemma 5.2) and thesis §68.21 itself.
- Any observation statement: that executing first or not gives the same orthogonality against the
  vehicle (the semantic form of #332's per-switching bridge) is not proved here; it needs Lemma
  3.17 for the union with the vehicle under the tree hypotheses, and the erasure of the roots
  under the linear pole.
- `keepSites` applied to `Ex_A` up to presentation; sets of entries; tests with cuts.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## The located test with its roots -/

section Rooted

/-- **The root ray** `q_w(X)` of the vertex `w`: uncoloured, the root of Def 5.4's conclusion
star. -/
abbrev rootRay (w : SequentVertex) : Term signature := vertexTerm w X

/-- **The located test of `A` at `w` with its root**: #307's `locatedTest`, the root
`q_w(X)` added at the end of the root star. -/
def rootedLocatedTest (ϕ : Switching) (A : Formula) (w : SequentVertex) :
    RawConstellation signature :=
  (RawConstellation.ofList [listStar (testRoot ϕ A w ++ [rootRay w])]).disjointUnion
    (testRest ϕ A w)

/-- **The rooted tests of a list of conclusions**, each at `(k, ε)`, nested as
`conclusionsTest` nests them. -/
def rootedConclusionsTest (ϕ : Switching) : List (Formula × Nat) → RawConstellation signature
  | [] => emptyConstellation signature
  | (C, k) :: Γ => (rootedLocatedTest ϕ C (k, [])).disjointUnion (rootedConclusionsTest ϕ Γ)

/-- **The located switching test with its roots**: `switchingTest Γ ϕ` with the root
`q_{(k, ε)}(X)` added to the root star of each conclusion `k`. -/
def rootedTest (Γ : List Formula) (ϕ : Switching) : RawConstellation signature :=
  rootedConclusionsTest ϕ (LocatedBasis.indexed Γ 0)

/-- **Every leaf ray of the root star of `A` is where `testStar` and `testPos` put it**, and so
is every ray of the other stars: the converse of `leafAt`. -/
theorem testRoot_ray (ϕ : Switching) : ∀ (A : Formula) (w : SequentVertex) (t : Nat)
    {v : Term signature}, (testRoot ϕ A w)[t]? = some v →
      ∃ π C, A.at? π = some C ∧ C.IsAtomic = true ∧ testStar ϕ A w π = 0 ∧
        testPos ϕ A w π = t ∧ v = leafRay (w.1, w.2 ++ π)
  | .atom _, w, t, v, h => by
      simp only [testRoot, List.getElem?_singleton] at h
      split at h
      · cases h
        exact ⟨[], _, rfl, rfl, testStar_nil .., by subst_vars; rfl, by simp⟩
      · cases h
  | .negAtom _, w, t, v, h => by
      simp only [testRoot, List.getElem?_singleton] at h
      split at h
      · cases h
        exact ⟨[], _, rfl, rfl, testStar_nil .., by subst_vars; rfl, by simp⟩
      · cases h
  | .tensor a b, w, t, v, h => by
      simp only [testRoot] at h
      by_cases ht : t < (testRoot ϕ a (child w .left)).length
      · rw [List.getElem?_append_left ht] at h
        obtain ⟨π, C, hπ, hC, h₀, hp, rfl⟩ := testRoot_ray ϕ a (child w .left) t h
        refine ⟨.left :: π, C, hπ, hC, by simp [testStar, h₀], by simp [testPos, hp], ?_⟩
        rw [child_append]
      · rw [List.getElem?_append_right (by omega)] at h
        obtain ⟨π, C, hπ, hC, h₀, hp, rfl⟩ := testRoot_ray ϕ b (child w .right) _ h
        refine ⟨.right :: π, C, hπ, hC, by simp [testStar, h₀], ?_, ?_⟩
        · simp only [testPos, h₀, ↓reduceIte, hp]
          omega
        · rw [child_append]
  | .par a b, w, t, v, h => by
      simp only [testRoot] at h
      by_cases hϕ : ϕ w
      · simp only [hϕ, ↓reduceIte] at h
        obtain ⟨π, C, hπ, hC, h₀, hp, rfl⟩ := testRoot_ray ϕ b (child w .right) t h
        refine ⟨.right :: π, C, hπ, hC, by simp [testStar, hϕ, h₀], by simp [testPos, hp], ?_⟩
        rw [child_append]
      · simp only [hϕ, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨π, C, hπ, hC, h₀, hp, rfl⟩ := testRoot_ray ϕ a (child w .left) t h
        refine ⟨.left :: π, C, hπ, hC, by simp [testStar, hϕ, h₀], by simp [testPos, hp], ?_⟩
        rw [child_append]

/-- **Every ray of the other stars of `A` is where `testStar` and `testPos` put it.** -/
theorem testRest_ray (ϕ : Switching) : ∀ (A : Formula) (w : SequentVertex) (r t : Nat)
    {v : Term signature}, (testRest ϕ A w).rayRef r t = some v →
      ∃ π C, A.at? π = some C ∧ C.IsAtomic = true ∧ testStar ϕ A w π = 2 * r + 1 ∧
        testPos ϕ A w π = t ∧ v = leafRay (w.1, w.2 ++ π)
  | .atom _, _, _, _, _, h => by simp [testRest, RawConstellation.rayRef, emptyConstellation] at h
  | .negAtom _, _, _, _, _, h => by
      simp [testRest, RawConstellation.rayRef, emptyConstellation] at h
  | .tensor a b, w, r, t, v, h => by
      simp only [testRest] at h
      rw [RawConstellation.rayRef_disjointUnion] at h
      split at h
      · obtain ⟨π, C, hπ, hC, h₀, hp, rfl⟩ := testRest_ray ϕ a (child w .left) _ t h
        refine ⟨.left :: π, C, hπ, hC, ?_, by simp [testPos, hp], by rw [child_append]⟩
        simp only [testStar, h₀, show 2 * (r / 2) + 1 ≠ 0 by omega, ↓reduceIte]
        omega
      · obtain ⟨π, C, hπ, hC, h₀, hp, rfl⟩ := testRest_ray ϕ b (child w .right) _ t h
        refine ⟨.right :: π, C, hπ, hC, ?_, ?_, by rw [child_append]⟩
        · simp only [testStar, h₀, show 2 * (r / 2) + 1 ≠ 0 by omega, ↓reduceIte]
          omega
        · simp [testPos, h₀, hp]
  | .par a b, w, r, t, v, h => by
      simp only [testRest] at h
      by_cases hϕ : ϕ w
      · simp only [hϕ, ↓reduceIte] at h
        rw [RawConstellation.rayRef_disjointUnion] at h
        split at h
        · rw [RawConstellation.rayRef_disjointUnion] at h
          split at h
          · rw [rayRef_ofList_listStar] at h
            split at h
            · obtain ⟨π, C, hπ, hC, h₀, hp, rfl⟩ := testRoot_ray ϕ a (child w .left) t h
              refine ⟨.left :: π, C, hπ, hC, ?_, by simp [testPos, hp], by rw [child_append]⟩
              simp only [testStar, hϕ, h₀, ↓reduceIte]
              omega
            · cases h
          · obtain ⟨π, C, hπ, hC, h₀, hp, rfl⟩ := testRest_ray ϕ a (child w .left) _ t h
            refine ⟨.left :: π, C, hπ, hC, ?_, by simp [testPos, hp], by rw [child_append]⟩
            simp only [testStar, hϕ, h₀, ↓reduceIte]
            omega
        · obtain ⟨π, C, hπ, hC, h₀, hp, rfl⟩ := testRest_ray ϕ b (child w .right) _ t h
          refine ⟨.right :: π, C, hπ, hC, ?_, by simp [testPos, hp], by rw [child_append]⟩
          simp only [testStar, hϕ, h₀, show 2 * (r / 2) + 1 ≠ 0 by omega, ↓reduceIte]
          omega
      · simp only [hϕ, Bool.false_eq_true, ↓reduceIte] at h
        rw [RawConstellation.rayRef_disjointUnion] at h
        split at h
        · obtain ⟨π, C, hπ, hC, h₀, hp, rfl⟩ := testRest_ray ϕ a (child w .left) _ t h
          refine ⟨.left :: π, C, hπ, hC, ?_, by simp [testPos, hp], by rw [child_append]⟩
          simp only [testStar, hϕ, h₀, show 2 * (r / 2) + 1 ≠ 0 by omega, Bool.false_eq_true,
            ↓reduceIte]
          omega
        · rw [RawConstellation.rayRef_disjointUnion] at h
          split at h
          · rw [rayRef_ofList_listStar] at h
            split at h
            · obtain ⟨π, C, hπ, hC, h₀, hp, rfl⟩ := testRoot_ray ϕ b (child w .right) t h
              refine ⟨.right :: π, C, hπ, hC, ?_, by simp [testPos, hp], by rw [child_append]⟩
              simp only [testStar, hϕ, h₀, Bool.false_eq_true, ↓reduceIte]
              omega
            · cases h
          · obtain ⟨π, C, hπ, hC, h₀, hp, rfl⟩ := testRest_ray ϕ b (child w .right) _ t h
            refine ⟨.right :: π, C, hπ, hC, ?_, by simp [testPos, hp], by rw [child_append]⟩
            simp only [testStar, hϕ, h₀, Bool.false_eq_true, ↓reduceIte]
            omega

/-- **Every ray of `A`'s located test is where `testStar` and `testPos` put it.** -/
theorem locatedTest_ray (ϕ : Switching) (A : Formula) (w : SequentVertex) (j t : Nat)
    {v : Term signature} (h : (locatedTest ϕ A w).rayRef j t = some v) :
    ∃ π C, A.at? π = some C ∧ C.IsAtomic = true ∧ testStar ϕ A w π = j ∧
      testPos ϕ A w π = t ∧ v = leafRay (w.1, w.2 ++ π) := by
  unfold locatedTest at h
  rw [RawConstellation.rayRef_disjointUnion] at h
  split at h
  · rw [rayRef_ofList_listStar] at h
    split at h
    · obtain ⟨π, C, hπ, hC, h₀, hp, rfl⟩ := testRoot_ray ϕ A w t h
      exact ⟨π, C, hπ, hC, by omega, hp, rfl⟩
    · cases h
  · obtain ⟨π, C, hπ, hC, h₀, hp, rfl⟩ := testRest_ray ϕ A w _ t h
    exact ⟨π, C, hπ, hC, by omega, hp, rfl⟩

/-- **Every ray of a sequent's located tests is a leaf's**, where `seqStar` and `seqPos` put
it. -/
theorem conclusionsTest_ray (ϕ : Switching) : ∀ (Γ : List Formula) (m j t : Nat)
    {v : Term signature}, (conclusionsTest ϕ (LocatedBasis.indexed Γ m)).rayRef j t = some v →
      ∃ x B C, m ≤ x.1 ∧ Γ[x.1 - m]? = some B ∧ B.at? x.2 = some C ∧ C.IsAtomic = true ∧
        seqStar ϕ (LocatedBasis.indexed Γ m) x = j ∧ seqPos ϕ (LocatedBasis.indexed Γ m) x = t ∧
          v = leafRay x
  | [], _, _, _, _, h => by
      simp [LocatedBasis.indexed, conclusionsTest, RawConstellation.rayRef, emptyConstellation] at h
  | B' :: Γ, m, j, t, v, h => by
      simp only [LocatedBasis.indexed, conclusionsTest] at h ⊢
      rw [RawConstellation.rayRef_disjointUnion] at h
      split at h
      · obtain ⟨π, C, hπ, hC, h₀, hp, rfl⟩ := locatedTest_ray ϕ B' (m, []) _ t h
        refine ⟨(m, π), B', C, Nat.le_refl m, by simp, hπ, hC, ?_, ?_, by simp⟩
        · simp only [seqStar, ↓reduceIte, h₀]
          omega
        · simp only [seqPos, ↓reduceIte, hp]
      · obtain ⟨x, B, C, hm, hB, hx, hC, h₀, hp, rfl⟩ := conclusionsTest_ray ϕ Γ (m + 1) _ t h
        have hk : x.1 ≠ m := by omega
        refine ⟨x, B, C, by omega, ?_, hx, hC, ?_, ?_, rfl⟩
        · rw [show x.1 - m = (x.1 - (m + 1)) + 1 by omega, List.getElem?_cons_succ]
          exact hB
        · simp only [seqStar, hk, ↓reduceIte, h₀]
          omega
        · simp only [seqPos, hk, ↓reduceIte, hp]

/-- **Every ray of `Test(⊢ Γ)^ϕ` is a leaf's ray `−s_x(X)`**, at `x`'s star and position: the
converse of `switchingTest_rayRef`. -/
theorem switchingTest_ray (ϕ : Switching) {Γ : List Formula} {j t : Nat} {v : Term signature}
    (h : (switchingTest Γ ϕ).rayRef j t = some v) :
    ∃ x, IsLeaf Γ x ∧ seqStar ϕ (LocatedBasis.indexed Γ 0) x = j ∧
      seqPos ϕ (LocatedBasis.indexed Γ 0) x = t ∧ v = leafRay x := by
  obtain ⟨x, B, C, -, hB, hx, hC, h₀, hp, rfl⟩ := conclusionsTest_ray ϕ Γ 0 j t h
  exact ⟨x, ⟨C, ⟨B, by rw [Nat.sub_zero] at hB; exact hB, hx⟩, hC⟩, h₀, hp, rfl⟩

theorem getElem?_append_singleton {α : Type} (l : List α) (a : α) (t : Nat) :
    (l ++ [a])[t]? = if t < l.length then l[t]? else if t = l.length then some a else none := by
  split
  · rename_i ht
    exact List.getElem?_append_left ht
  · rename_i ht
    rw [List.getElem?_append_right (by omega)]
    split
    · rename_i he
      subst he
      simp
    · rw [List.getElem?_singleton]
      split <;> first | rfl | omega

/-- **A ray of the rooted test of `A` is a ray of its located test, or its root.** -/
theorem rootedLocatedTest_ray {ϕ : Switching} {A : Formula} {w : SequentVertex} {j t : Nat}
    {v : Term signature} (h : (rootedLocatedTest ϕ A w).rayRef j t = some v) :
    (locatedTest ϕ A w).rayRef j t = some v ∨
      (j = 0 ∧ t = (testRoot ϕ A w).length ∧ v = rootRay w) := by
  unfold rootedLocatedTest at h
  unfold locatedTest
  rw [RawConstellation.rayRef_disjointUnion] at h ⊢
  split at h
  · rename_i hj
    simp only [hj, ↓reduceIte]
    rw [rayRef_ofList_listStar] at h ⊢
    split at h
    · rename_i hj'
      simp only [hj', ↓reduceIte]
      rw [getElem?_append_singleton] at h
      split at h
      · exact .inl h
      · split at h
        · cases h
          exact .inr ⟨by omega, by assumption, rfl⟩
        · cases h
    · cases h
  · rename_i hj
    simp only [hj, ↓reduceIte]
    exact .inl h

/-- **A ray of the located test of `A` is a ray of its rooted test, at the same place.** -/
theorem rootedLocatedTest_of_ray {ϕ : Switching} {A : Formula} {w : SequentVertex} {j t : Nat}
    {v : Term signature} (h : (locatedTest ϕ A w).rayRef j t = some v) :
    (rootedLocatedTest ϕ A w).rayRef j t = some v := by
  unfold rootedLocatedTest
  unfold locatedTest at h
  rw [RawConstellation.rayRef_disjointUnion] at h ⊢
  split at h
  · rename_i hj
    simp only [hj, ↓reduceIte]
    rw [rayRef_ofList_listStar] at h ⊢
    split at h
    · rename_i hj'
      simp only [hj', ↓reduceIte]
      rw [getElem?_append_singleton]
      have ht : t < (testRoot ϕ A w).length := (List.getElem?_eq_some_iff.mp h).1
      simp only [ht, ↓reduceIte]
      exact h
    · cases h
  · rename_i hj
    simp only [hj, ↓reduceIte]
    exact h

/-- **The root of the rooted test of `A`** ends its root star. -/
theorem rootedLocatedTest_root (ϕ : Switching) (A : Formula) (w : SequentVertex) :
    (rootedLocatedTest ϕ A w).rayRef 0 (testRoot ϕ A w).length = some (rootRay w) := by
  unfold rootedLocatedTest
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div]
  rw [rayRef_ofList_listStar_zero]
  simp

/-- **A ray of the rooted tests of a sequent** is a ray of its located tests, or the root of a
conclusion `k`, at the end of the star of `(k, ε)`. -/
theorem rootedConclusionsTest_ray (ϕ : Switching) : ∀ (Γ : List Formula) (m j t : Nat)
    {v : Term signature}, (rootedConclusionsTest ϕ (LocatedBasis.indexed Γ m)).rayRef j t = some v →
      (conclusionsTest ϕ (LocatedBasis.indexed Γ m)).rayRef j t = some v ∨
        ∃ k B, m ≤ k ∧ Γ[k - m]? = some B ∧ j = seqStar ϕ (LocatedBasis.indexed Γ m) (k, []) ∧
          t = (testRoot ϕ B (k, [])).length ∧ v = rootRay (k, [])
  | [], _, _, _, _, h => by
      simp [LocatedBasis.indexed, rootedConclusionsTest, RawConstellation.rayRef,
        emptyConstellation] at h
  | B' :: Γ, m, j, t, v, h => by
      simp only [LocatedBasis.indexed, rootedConclusionsTest, conclusionsTest] at h ⊢
      rw [RawConstellation.rayRef_disjointUnion] at h ⊢
      split at h
      · rename_i hj
        simp only [hj, ↓reduceIte]
        rcases rootedLocatedTest_ray h with h | ⟨h₀, ht, rfl⟩
        · exact .inl h
        · refine .inr ⟨m, B', Nat.le_refl m, by simp, ?_, ht, rfl⟩
          simp only [seqStar, ↓reduceIte, testStar_nil]
          omega
      · rename_i hj
        simp only [hj, ↓reduceIte]
        rcases rootedConclusionsTest_ray ϕ Γ (m + 1) _ t h with h | ⟨k, B, hk, hB, h₀, ht, rfl⟩
        · exact .inl h
        · refine .inr ⟨k, B, by omega, ?_, ?_, ht, rfl⟩
          · rw [show k - m = (k - (m + 1)) + 1 by omega, List.getElem?_cons_succ]
            exact hB
          · have hk' : k ≠ m := by omega
            simp only [seqStar, hk', ↓reduceIte, ← h₀]
            omega

/-- **A ray of the located tests of a sequent is a ray of its rooted tests.** -/
theorem rootedConclusionsTest_of_ray (ϕ : Switching) : ∀ (L : List (Formula × Nat)) {j t : Nat}
    {v : Term signature}, (conclusionsTest ϕ L).rayRef j t = some v →
      (rootedConclusionsTest ϕ L).rayRef j t = some v
  | [], _, _, _, h => h
  | (C, k) :: L, j, t, v, h => by
      simp only [rootedConclusionsTest, conclusionsTest] at h ⊢
      rw [RawConstellation.rayRef_disjointUnion] at h ⊢
      split at h
      · rename_i hj
        simp only [hj, ↓reduceIte]
        exact rootedLocatedTest_of_ray h
      · rename_i hj
        simp only [hj, ↓reduceIte]
        exact rootedConclusionsTest_of_ray ϕ L h

/-- **The root of the conclusion `k`** ends the star of `(k, ε)` in the rooted tests. -/
theorem rootedConclusionsTest_root (ϕ : Switching) : ∀ (Γ : List Formula) (m k : Nat) {B : Formula},
    m ≤ k → Γ[k - m]? = some B →
      (rootedConclusionsTest ϕ (LocatedBasis.indexed Γ m)).rayRef
        (seqStar ϕ (LocatedBasis.indexed Γ m) (k, [])) (testRoot ϕ B (k, [])).length =
          some (rootRay (k, []))
  | [], _, _, _, _, h => by simp at h
  | B' :: Γ, m, k, B, hm, hB => by
      simp only [LocatedBasis.indexed, rootedConclusionsTest, seqStar]
      rw [RawConstellation.rayRef_disjointUnion]
      by_cases hk : k = m
      · subst hk
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hB
        subst hB
        simp only [↓reduceIte, testStar_nil, Nat.mul_zero, Nat.zero_mod, Nat.zero_div]
        exact rootedLocatedTest_root ϕ _ _
      · simp only [hk, ↓reduceIte, show (2 * seqStar ϕ (LocatedBasis.indexed Γ (m + 1)) (k, []) + 1) % 2
          = 1 by omega, show (2 * seqStar ϕ (LocatedBasis.indexed Γ (m + 1)) (k, []) + 1) / 2 =
          seqStar ϕ (LocatedBasis.indexed Γ (m + 1)) (k, []) by omega, Nat.one_ne_zero]
        rw [show k - m = (k - (m + 1)) + 1 by omega, List.getElem?_cons_succ] at hB
        exact rootedConclusionsTest_root ϕ Γ (m + 1) k (by omega) hB

/-! ### Every star has a first ray -/

/-- **Every star has a ray at position `0`.** -/
def RaysAtZero (R : RawConstellation signature) : Prop :=
  ∀ j, (R j).isSome → ∃ v, R.rayRef j 0 = some v

theorem raysAtZero_disjointUnion {R R' : RawConstellation signature} (h : RaysAtZero R)
    (h' : RaysAtZero R') : RaysAtZero (R.disjointUnion R') := by
  intro j hj
  rw [RawConstellation.rayRef_disjointUnion]
  unfold RawConstellation.disjointUnion at hj
  split at hj
  · rename_i hj'
    simp only [hj', ↓reduceIte]
    exact h _ hj
  · rename_i hj'
    simp only [hj', ↓reduceIte]
    exact h' _ hj

theorem raysAtZero_ofList_listStar {l : List (Term signature)} (hl : l ≠ []) :
    RaysAtZero (RawConstellation.ofList [listStar l]) := by
  intro j hj
  rw [rayRef_ofList_listStar]
  cases j with
  | zero =>
      obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
      exact ⟨a, rfl⟩
  | succ j => simp [RawConstellation.ofList] at hj

theorem raysAtZero_empty : RaysAtZero (emptyConstellation signature) := by
  intro j hj
  simp [emptyConstellation] at hj

theorem testRoot_ne_nil (ϕ : Switching) : ∀ (A : Formula) (w : SequentVertex),
    testRoot ϕ A w ≠ []
  | .atom _, _ => by simp [testRoot]
  | .negAtom _, _ => by simp [testRoot]
  | .tensor a _, w => by
      simp only [testRoot]
      exact fun h => testRoot_ne_nil ϕ a _ (List.append_eq_nil_iff.mp h).1
  | .par a b, w => by
      simp only [testRoot]
      split
      · exact testRoot_ne_nil ϕ b _
      · exact testRoot_ne_nil ϕ a _

theorem testRest_raysAtZero (ϕ : Switching) : ∀ (A : Formula) (w : SequentVertex),
    RaysAtZero (testRest ϕ A w)
  | .atom _, _ => raysAtZero_empty
  | .negAtom _, _ => raysAtZero_empty
  | .tensor a b, w => raysAtZero_disjointUnion (testRest_raysAtZero ϕ a _)
      (testRest_raysAtZero ϕ b _)
  | .par a b, w => by
      simp only [testRest]
      split
      · exact raysAtZero_disjointUnion (raysAtZero_disjointUnion
          (raysAtZero_ofList_listStar (testRoot_ne_nil ϕ a _)) (testRest_raysAtZero ϕ a _))
          (testRest_raysAtZero ϕ b _)
      · exact raysAtZero_disjointUnion (testRest_raysAtZero ϕ a _)
          (raysAtZero_disjointUnion (raysAtZero_ofList_listStar (testRoot_ne_nil ϕ b _))
            (testRest_raysAtZero ϕ b _))

theorem rootedConclusionsTest_raysAtZero (ϕ : Switching) :
    ∀ L : List (Formula × Nat), RaysAtZero (rootedConclusionsTest ϕ L)
  | [] => raysAtZero_empty
  | (C, k) :: L => raysAtZero_disjointUnion
      (raysAtZero_disjointUnion (raysAtZero_ofList_listStar (by simp)) (testRest_raysAtZero ϕ C _))
      (rootedConclusionsTest_raysAtZero ϕ L)

end Rooted

/-! ## The roots of the components of the switched syntax forest -/

section Bottoms

/-- **The premise a par cuts off**: the left one when `ϕ` keeps the right, and the other way. -/
def cutSide (ϕ : Switching) (w : SequentVertex) : Branch := if ϕ w then .left else .right

/-- **A route to a cut-off premise** below `A` at `w`: the premise of a par vertex that its
switching cuts off, the root of a component of the switched syntax tree other than the root's. -/
inductive CutRoute (ϕ : Switching) : Formula → SequentVertex → List Branch → Prop
  | here {a b : Formula} {w : SequentVertex} : CutRoute ϕ (.par a b) w [cutSide ϕ w]
  | tensorLeft {a b : Formula} {w : SequentVertex} {ρ : List Branch} :
      CutRoute ϕ a (child w .left) ρ → CutRoute ϕ (.tensor a b) w (.left :: ρ)
  | tensorRight {a b : Formula} {w : SequentVertex} {ρ : List Branch} :
      CutRoute ϕ b (child w .right) ρ → CutRoute ϕ (.tensor a b) w (.right :: ρ)
  | parLeft {a b : Formula} {w : SequentVertex} {ρ : List Branch} :
      CutRoute ϕ a (child w .left) ρ → CutRoute ϕ (.par a b) w (.left :: ρ)
  | parRight {a b : Formula} {w : SequentVertex} {ρ : List Branch} :
      CutRoute ϕ b (child w .right) ρ → CutRoute ϕ (.par a b) w (.right :: ρ)

/-- **The premise a par vertex cuts off is at a cut route.** -/
theorem cutRoute_of_par (ϕ : Switching) : ∀ (π : List Branch) (A : Formula) (w : SequentVertex)
    {a b : Formula}, A.at? π = some (.par a b) →
      CutRoute ϕ A w (π ++ [cutSide ϕ (w.1, w.2 ++ π)])
  | [], A, w, a, b, h => by
      simp only [Formula.at?_nil, Option.some.injEq] at h
      subst h
      simpa using CutRoute.here
  | d :: π, A, w, a, b, h => by
      cases A with
      | atom => cases h
      | negAtom => cases h
      | tensor a' b' =>
          cases d with
          | left =>
              have := cutRoute_of_par ϕ π a' (child w .left) h
              rw [child_append] at this
              exact .tensorLeft this
          | right =>
              have := cutRoute_of_par ϕ π b' (child w .right) h
              rw [child_append] at this
              exact .tensorRight this
      | par a' b' =>
          cases d with
          | left =>
              have := cutRoute_of_par ϕ π a' (child w .left) h
              rw [child_append] at this
              exact .parLeft this
          | right =>
              have := cutRoute_of_par ϕ π b' (child w .right) h
              rw [child_append] at this
              exact .parRight this

/-- **A cut-off premise is in a star other than the root's**: its `testStar` is odd. -/
theorem CutRoute.odd {ϕ : Switching} {A : Formula} {w : SequentVertex} {ρ : List Branch}
    (h : CutRoute ϕ A w ρ) : testStar ϕ A w ρ % 2 = 1 := by
  induction h with
  | @here a b w =>
      unfold cutSide
      by_cases hϕ : ϕ w
      · simp only [hϕ, ↓reduceIte, testStar, testStar_nil]
      · simp only [hϕ, Bool.false_eq_true, ↓reduceIte, testStar, testStar_nil]
  | @tensorLeft a b w ρ _ ih =>
      simp only [testStar, show ¬ (testStar ϕ a (child w .left) ρ = 0) by omega, ↓reduceIte]
      omega
  | @tensorRight a b w ρ _ ih =>
      simp only [testStar, show ¬ (testStar ϕ b (child w .right) ρ = 0) by omega, ↓reduceIte]
      omega
  | @parLeft a b w ρ _ ih =>
      simp only [testStar]
      split
      · omega
      · simp only [show ¬ (testStar ϕ a (child w .left) ρ = 0) by omega, ↓reduceIte]
        omega
  | @parRight a b w ρ _ ih =>
      simp only [testStar]
      split
      · simp only [show ¬ (testStar ϕ b (child w .right) ρ = 0) by omega, ↓reduceIte]
        omega
      · omega

/-- **Distinct cut-off premises are in distinct stars.** -/
theorem CutRoute.inj {ϕ : Switching} {A : Formula} {w : SequentVertex} {ρ ρ' : List Branch}
    (h : CutRoute ϕ A w ρ) (h' : CutRoute ϕ A w ρ')
    (he : testStar ϕ A w ρ = testStar ϕ A w ρ') : ρ = ρ' := by
  induction h generalizing ρ' with
  | @here a b w =>
      cases h' with
      | here => rfl
      | @parLeft _ _ _ ρ₁ h₁ =>
          have := h₁.odd
          unfold cutSide at he
          by_cases hϕ : ϕ w
          · simp only [hϕ, ↓reduceIte, testStar, testStar_nil] at he
            omega
          · simp only [hϕ, Bool.false_eq_true, ↓reduceIte, testStar, testStar_nil,
              show ¬ (testStar ϕ a (child w .left) ρ₁ = 0) by omega] at he
            omega
      | @parRight _ _ _ ρ₁ h₁ =>
          have := h₁.odd
          unfold cutSide at he
          by_cases hϕ : ϕ w
          · simp only [hϕ, ↓reduceIte, testStar, testStar_nil,
              show ¬ (testStar ϕ b (child w .right) ρ₁ = 0) by omega] at he
            omega
          · simp only [hϕ, Bool.false_eq_true, ↓reduceIte, testStar, testStar_nil] at he
            omega
  | @tensorLeft a b w ρ h₁ ih =>
      have o₁ := h₁.odd
      cases h' with
      | @tensorLeft _ _ _ ρ₂ h₂ =>
          have o₂ := h₂.odd
          simp only [testStar, show ¬ (testStar ϕ a (child w .left) ρ = 0) by omega,
            show ¬ (testStar ϕ a (child w .left) ρ₂ = 0) by omega, ↓reduceIte] at he
          rw [ih h₂ (by omega)]
      | @tensorRight _ _ _ ρ₂ h₂ =>
          have o₂ := h₂.odd
          simp only [testStar, show ¬ (testStar ϕ a (child w .left) ρ = 0) by omega,
            show ¬ (testStar ϕ b (child w .right) ρ₂ = 0) by omega, ↓reduceIte] at he
          omega
  | @tensorRight a b w ρ h₁ ih =>
      have o₁ := h₁.odd
      cases h' with
      | @tensorLeft _ _ _ ρ₂ h₂ =>
          have o₂ := h₂.odd
          simp only [testStar, show ¬ (testStar ϕ b (child w .right) ρ = 0) by omega,
            show ¬ (testStar ϕ a (child w .left) ρ₂ = 0) by omega, ↓reduceIte] at he
          omega
      | @tensorRight _ _ _ ρ₂ h₂ =>
          have o₂ := h₂.odd
          simp only [testStar, show ¬ (testStar ϕ b (child w .right) ρ = 0) by omega,
            show ¬ (testStar ϕ b (child w .right) ρ₂ = 0) by omega, ↓reduceIte] at he
          rw [ih h₂ (by omega)]
  | @parLeft a b w ρ h₁ ih =>
      have o₁ := h₁.odd
      cases h' with
      | here =>
          unfold cutSide at he
          by_cases hϕ : ϕ w
          · simp only [hϕ, ↓reduceIte, testStar, testStar_nil] at he
            omega
          · simp only [hϕ, Bool.false_eq_true, ↓reduceIte, testStar, testStar_nil,
              show ¬ (testStar ϕ a (child w .left) ρ = 0) by omega] at he
            omega
      | @parLeft _ _ _ ρ₂ h₂ =>
          have o₂ := h₂.odd
          by_cases hϕ : ϕ w
          · simp only [testStar, hϕ, ↓reduceIte] at he
            rw [ih h₂ (by omega)]
          · simp only [testStar, hϕ, Bool.false_eq_true, ↓reduceIte,
              show ¬ (testStar ϕ a (child w .left) ρ = 0) by omega,
              show ¬ (testStar ϕ a (child w .left) ρ₂ = 0) by omega] at he
            rw [ih h₂ (by omega)]
      | @parRight _ _ _ ρ₂ h₂ =>
          have o₂ := h₂.odd
          by_cases hϕ : ϕ w
          · simp only [testStar, hϕ, ↓reduceIte,
              show ¬ (testStar ϕ b (child w .right) ρ₂ = 0) by omega] at he
            omega
          · simp only [testStar, hϕ, Bool.false_eq_true, ↓reduceIte,
              show ¬ (testStar ϕ a (child w .left) ρ = 0) by omega] at he
            omega
  | @parRight a b w ρ h₁ ih =>
      have o₁ := h₁.odd
      cases h' with
      | here =>
          unfold cutSide at he
          by_cases hϕ : ϕ w
          · simp only [hϕ, ↓reduceIte, testStar, testStar_nil,
              show ¬ (testStar ϕ b (child w .right) ρ = 0) by omega] at he
            omega
          · simp only [hϕ, Bool.false_eq_true, ↓reduceIte, testStar, testStar_nil] at he
            omega
      | @parLeft _ _ _ ρ₂ h₂ =>
          have o₂ := h₂.odd
          by_cases hϕ : ϕ w
          · simp only [testStar, hϕ, ↓reduceIte,
              show ¬ (testStar ϕ b (child w .right) ρ = 0) by omega] at he
            omega
          · simp only [testStar, hϕ, Bool.false_eq_true, ↓reduceIte,
              show ¬ (testStar ϕ a (child w .left) ρ₂ = 0) by omega] at he
            omega
      | @parRight _ _ _ ρ₂ h₂ =>
          have o₂ := h₂.odd
          by_cases hϕ : ϕ w
          · simp only [testStar, hϕ, ↓reduceIte,
              show ¬ (testStar ϕ b (child w .right) ρ = 0) by omega,
              show ¬ (testStar ϕ b (child w .right) ρ₂ = 0) by omega] at he
            rw [ih h₂ (by omega)]
          · simp only [testStar, hϕ, Bool.false_eq_true, ↓reduceIte] at he
            rw [ih h₂ (by omega)]

/-- **`seqStar` tells conclusions apart**, and within one it is `testStar`. -/
theorem seqStar_inj (ϕ : Switching) : ∀ (Γ : List Formula) (m : Nat) (x y : SequentVertex)
    {B B' : Formula}, m ≤ x.1 → Γ[x.1 - m]? = some B → m ≤ y.1 → Γ[y.1 - m]? = some B' →
      seqStar ϕ (LocatedBasis.indexed Γ m) x = seqStar ϕ (LocatedBasis.indexed Γ m) y →
        x.1 = y.1 ∧ testStar ϕ B (x.1, []) x.2 = testStar ϕ B (x.1, []) y.2
  | [], _, _, _, _, _, _, h, _, _, _ => by simp at h
  | C :: Γ, m, x, y, B, B', hx, hB, hy, hB', he => by
      simp only [LocatedBasis.indexed, seqStar] at he
      by_cases h₁ : x.1 = m <;> by_cases h₂ : y.1 = m
      · simp only [h₁, h₂, ↓reduceIte] at he
        rw [h₁, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hB
        subst hB
        refine ⟨h₁.trans h₂.symm, ?_⟩
        rw [h₁]
        omega
      · simp only [h₁, h₂, ↓reduceIte] at he
        omega
      · simp only [h₁, h₂, ↓reduceIte] at he
        omega
      · simp only [h₁, h₂, ↓reduceIte] at he
        rw [show x.1 - m = (x.1 - (m + 1)) + 1 by omega, List.getElem?_cons_succ] at hB
        rw [show y.1 - m = (y.1 - (m + 1)) + 1 by omega, List.getElem?_cons_succ] at hB'
        exact seqStar_inj ϕ Γ (m + 1) x y (by omega) hB (by omega) hB' (by omega)

/-- **The root of a component of the switched syntax forest**: a conclusion `(k, ε)`, or a
premise that a par vertex cuts off. -/
def BottomVertex (ϕ : Switching) (Γ : List Formula) (u : SequentVertex) : Prop :=
  ∃ B, Γ[u.1]? = some B ∧ (u.2 = [] ∨ CutRoute ϕ B (u.1, []) u.2)

/-- **Distinct roots are in distinct stars of the located test.** -/
theorem BottomVertex.inj {ϕ : Switching} {Γ : List Formula} {u u' : SequentVertex}
    (h : BottomVertex ϕ Γ u) (h' : BottomVertex ϕ Γ u')
    (he : seqStar ϕ (LocatedBasis.indexed Γ 0) u = seqStar ϕ (LocatedBasis.indexed Γ 0) u') :
    u = u' := by
  obtain ⟨B, hB, hu⟩ := h
  obtain ⟨B', hB', hu'⟩ := h'
  obtain ⟨e₁, e₂⟩ := seqStar_inj ϕ Γ 0 u u' (Nat.zero_le _) (by simpa using hB) (Nat.zero_le _)
    (by simpa using hB') he
  obtain ⟨k, π⟩ := u
  obtain ⟨k', π'⟩ := u'
  simp only at e₁ e₂ hu hu' hB hB'
  subst e₁
  rw [hB, Option.some.injEq] at hB'
  subst hB'
  refine Prod.ext rfl ?_
  rcases hu with rfl | hc <;> rcases hu' with rfl | hc'
  · rfl
  · have := hc'.odd
    rw [testStar_nil] at e₂
    omega
  · have := hc.odd
    rw [testStar_nil] at e₂
    omega
  · exact hc.inj hc' e₂

/-- **The vertex at a premise.** -/
theorem IsVertex.child {Γ : List Formula} {x : SequentVertex} {C D : Formula} (h : IsVertex Γ x C)
    {d : Branch} (hd : C.at? [d] = some D) : IsVertex Γ (child x d) D := by
  obtain ⟨B, hB, hx⟩ := h
  refine ⟨B, hB, ?_⟩
  show B.at? (x.2 ++ [d]) = some D
  rw [Formula.at?_append, hx]
  exact hd

/-- **Every vertex is in the star of a leaf**: going up through tensors and kept premises. -/
theorem exists_leaf_seqStar (ϕ : Switching) {Γ : List Formula} :
    ∀ (C : Formula) (x : SequentVertex), IsVertex Γ x C →
      ∃ z, IsLeaf Γ z ∧ seqStar ϕ (LocatedBasis.indexed Γ 0) z = seqStar ϕ (LocatedBasis.indexed Γ 0) x
  | .atom _, x, h => ⟨x, ⟨_, h, rfl⟩, rfl⟩
  | .negAtom _, x, h => ⟨x, ⟨_, h, rfl⟩, rfl⟩
  | .tensor a b, x, h => by
      obtain ⟨z, hz, he⟩ := exists_leaf_seqStar ϕ a (child x .left) (h.child (d := .left) (by simp [Formula.at?]))
      exact ⟨z, hz, he.trans (seqStar_tensor ϕ h .left)⟩
  | .par a b, x, h => by
      have hk := seqStar_par ϕ h
      unfold kept at hk
      by_cases hϕ : ϕ x
      · simp only [hϕ, ↓reduceIte] at hk
        obtain ⟨z, hz, he⟩ := exists_leaf_seqStar ϕ b (child x .right) (h.child (d := .right) (by simp [Formula.at?]))
        exact ⟨z, hz, he.trans hk⟩
      · simp only [hϕ, Bool.false_eq_true, ↓reduceIte] at hk
        obtain ⟨z, hz, he⟩ := exists_leaf_seqStar ϕ a (child x .left) (h.child (d := .left) (by simp [Formula.at?]))
        exact ⟨z, hz, he.trans hk⟩

end Bottoms

/-! ## The stars of the source test, by their shapes -/

section Shapes

/-- **The stable star of an atom** at the leaf `x`: `[−s_x(X), +p_x(X)]`, its address ray and
its position ray. -/
def atomShape (x : SequentVertex) : RawStar signature :=
  binaryStar (stableRay false (.address x)) (stableRay true (.position x))

/-- **The stable star of a tensor vertex** `x`: `[−p_{x·l}(X), −p_{x·r}(X), +p_x(X)]`. -/
def tensorShape (x : SequentVertex) : RawStar signature :=
  ternaryStar (stableRay false (.position (child x .left)))
    (stableRay false (.position (child x .right))) (stableRay true (.position x))

/-- **The stable star of a par vertex** `x` holding the premise its switching keeps:
`[−p_{x·k}(X), +p_x(X)]`. -/
def keptShape (ϕ : Switching) (x : SequentVertex) : RawStar signature :=
  binaryStar (stableRay false (.position (child x (kept ϕ x)))) (stableRay true (.position x))

/-- **The stable star of the premise a par vertex** `x` cuts off: `[−p_{x·c}(X)]`. -/
def cutShape (ϕ : Switching) (x : SequentVertex) : RawStar signature :=
  unaryStar (stableRay false (.position (child x (cutSide ϕ x))))

/-- **The stable star of the conclusion** `k`: `[−p_{(k, ε)}(X), q_{(k, ε)}(X)]`, with its root. -/
def conclusionShape (k : Nat) : RawStar signature :=
  binaryStar (stableRay false (.position (k, []))) (rootRay (k, []))

/-- **A star of the stable source test of `⊢ Γ` for `ϕ`**, by its shape: #294's stable stars of
Def 4.27's test (`ProofStructure.stableTest?`), named by the vertices of `ST(⊢ Γ)`. -/
inductive SourceStar (ϕ : Switching) (Γ : List Formula) : RawStar signature → Prop
  | atom {x : SequentVertex} : IsLeaf Γ x → SourceStar ϕ Γ (atomShape x)
  | tensor {x : SequentVertex} {a b : Formula} : IsVertex Γ x (.tensor a b) →
      SourceStar ϕ Γ (tensorShape x)
  | parKept {x : SequentVertex} {a b : Formula} : IsVertex Γ x (.par a b) →
      SourceStar ϕ Γ (keptShape ϕ x)
  | parCut {x : SequentVertex} {a b : Formula} : IsVertex Γ x (.par a b) →
      SourceStar ϕ Γ (cutShape ϕ x)
  | conclusion {k : Nat} {B : Formula} : Γ[k]? = some B → SourceStar ϕ Γ (conclusionShape k)

/-- **A presentation of the stable source test** of `⊢ Γ` for `ϕ`: its stars are the shapes above,
each shape is one of its stars, it has at most one partner for each ray at a position site, finite
support, and no cycle through the position sites. `ProofStructure.sourceShaped` shows that #294's
`stableTest? (switchingOf ϕ)` is one, for an eligible structure with conclusions `Γ`. -/
structure SourceShaped (ϕ : Switching) (Γ : List Formula) (R : RawConstellation signature) :
    Prop where
  star : ∀ {i : Nat} {s : RawStar signature}, R i = some s → SourceStar ϕ Γ s
  has : ∀ {s : RawStar signature}, SourceStar ϕ Γ s → ∃ i, R i = some s
  atMostOnePartner : R.AtMostOnePartner selectPosition
  support : ∃ N, R.SupportBelow N
  acyclic : DependencyAcyclic R selectPosition

theorem IsLeaf.vertex {Γ : List Formula} {x : SequentVertex} (h : IsLeaf Γ x) :
    ∃ C, IsVertex Γ x C :=
  let ⟨C, hC, _⟩ := h
  ⟨C, hC⟩

/-- **The rays of a source star**: an atom's address ray `−s_x(X)` first in its star, a ray at the
position site of a vertex, or a conclusion's root second in its star. -/
theorem SourceStar.ray_cases {ϕ : Switching} {Γ : List Formula} {s : RawStar signature}
    (h : SourceStar ϕ Γ s) (k : Fin s.1) :
    (∃ x, IsLeaf Γ x ∧ s = atomShape x ∧ k.val = 0 ∧ s.2 k = stableRay false (.address x)) ∨
      (∃ b y C, IsVertex Γ y C ∧ s.2 k = stableRay b (.position y)) ∨
      (∃ m B, Γ[m]? = some B ∧ s = conclusionShape m ∧ k.val = 1 ∧ s.2 k = rootRay (m, [])) := by
  cases h with
  | @atom x hx =>
      obtain ⟨C, hC⟩ := hx.vertex
      rcases k with ⟨_ | _ | k, hk⟩
      · exact .inl ⟨x, hx, rfl, rfl, rfl⟩
      · exact .inr (.inl ⟨true, x, C, hC, rfl⟩)
      · exact absurd hk (by simp [atomShape, binaryStar])
  | @tensor x a b hx =>
      rcases k with ⟨_ | _ | _ | k, hk⟩
      · exact .inr (.inl ⟨false, _, a, hx.child (d := .left) (by simp [Formula.at?]), rfl⟩)
      · exact .inr (.inl ⟨false, _, b, hx.child (d := .right) (by simp [Formula.at?]), rfl⟩)
      · exact .inr (.inl ⟨true, x, _, hx, rfl⟩)
      · exact absurd hk (by simp [tensorShape, ternaryStar])
  | @parKept x a b hx =>
      rcases k with ⟨_ | _ | k, hk⟩
      · refine .inr (.inl ⟨false, _, if ϕ x then b else a, hx.child ?_, rfl⟩)
        unfold MLL.kept
        split <;> simp [Formula.at?]
      · exact .inr (.inl ⟨true, x, _, hx, rfl⟩)
      · exact absurd hk (by simp [keptShape, binaryStar])
  | @parCut x a b hx =>
      rcases k with ⟨_ | k, hk⟩
      · refine .inr (.inl ⟨false, _, if ϕ x then a else b, hx.child ?_, rfl⟩)
        unfold cutSide
        split <;> simp [Formula.at?]
      · exact absurd hk (by simp [cutShape, unaryStar])
  | @conclusion m B hB =>
      rcases k with ⟨_ | _ | k, hk⟩
      · exact .inr (.inl ⟨false, (m, []), B, ⟨B, hB, by simp⟩, rfl⟩)
      · exact .inr (.inr ⟨m, B, hB, rfl, rfl, rfl⟩)
      · exact absurd hk (by simp [conclusionShape, binaryStar])

theorem SourceStar.pos {ϕ : Switching} {Γ : List Formula} {s : RawStar signature}
    (h : SourceStar ϕ Γ s) : 0 < s.1 := by
  cases h <;> simp [atomShape, tensorShape, keptShape, cutShape, conclusionShape, binaryStar,
    ternaryStar, unaryStar]

/-- **The first ray of a source star is at a site.** -/
theorem SourceStar.first {ϕ : Switching} {Γ : List Formula} {s : RawStar signature}
    (h : SourceStar ϕ Γ s) : ∃ b ℓ, s.2 ⟨0, h.pos⟩ = stableRay b ℓ := by
  cases h <;> exact ⟨_, _, rfl⟩

/-- **The sites of a source star are in one star of the located test**: the star of its first
ray's vertex. -/
theorem SourceStar.site {ϕ : Switching} {Γ : List Formula} {s : RawStar signature}
    (h : SourceStar ϕ Γ s) {k : Fin s.1} {b : Bool} {ℓ : StableSite}
    (hk : s.2 k = stableRay b ℓ) :
    seqStar ϕ (LocatedBasis.indexed Γ 0) ℓ.vertex =
      seqStar ϕ (LocatedBasis.indexed Γ 0) (siteVertex (s.2 ⟨0, h.pos⟩)) := by
  cases h with
  | @atom x hx =>
      show _ = seqStar ϕ _ (siteVertex (stableRay false (.address x)))
      rw [siteVertex_stableRay]
      rcases k with ⟨_ | _ | k, hk'⟩
      · cases (stableRay_inj hk).2
        rfl
      · cases (stableRay_inj hk).2
        rfl
      · exact absurd hk' (by simp [atomShape, binaryStar])
  | @tensor x a c hx =>
      show _ = seqStar ϕ _ (siteVertex (stableRay false (.position (child x .left))))
      rw [siteVertex_stableRay]
      have e₁ := seqStar_tensor ϕ hx .left
      have e₂ := seqStar_tensor ϕ hx .right
      rcases k with ⟨_ | _ | _ | k, hk'⟩
      · cases (stableRay_inj hk).2
        rfl
      · cases (stableRay_inj hk).2
        exact e₂.trans e₁.symm
      · cases (stableRay_inj hk).2
        exact e₁.symm
      · exact absurd hk' (by simp [tensorShape, ternaryStar])
  | @parKept x a c hx =>
      show _ = seqStar ϕ _ (siteVertex (stableRay false (.position (child x (MLL.kept ϕ x)))))
      rw [siteVertex_stableRay]
      rcases k with ⟨_ | _ | k, hk'⟩
      · cases (stableRay_inj hk).2
        rfl
      · cases (stableRay_inj hk).2
        exact (seqStar_par ϕ hx).symm
      · exact absurd hk' (by simp [keptShape, binaryStar])
  | @parCut x a c hx =>
      rcases k with ⟨_ | k, hk'⟩
      · cases (stableRay_inj hk).2
        show _ = seqStar ϕ _ (siteVertex (stableRay false _))
        rw [siteVertex_stableRay]
      · exact absurd hk' (by simp [cutShape, unaryStar])
  | @conclusion m B hB =>
      rcases k with ⟨_ | _ | k, hk'⟩
      · cases (stableRay_inj hk).2
        show _ = seqStar ϕ _ (siteVertex (stableRay false _))
        rw [siteVertex_stableRay]
      · exact absurd hk (fun h => by cases h)
      · exact absurd hk' (by simp [conclusionShape, binaryStar])

/-- **A negative and a positive position ray of one source star**: the negative one is at a premise
of the positive one's vertex. -/
theorem SourceStar.premise {ϕ : Switching} {Γ : List Formula} {s : RawStar signature}
    (h : SourceStar ϕ Γ s) {k k' : Fin s.1} {y y' : SequentVertex}
    (hk : s.2 k = stableRay false (.position y)) (hk' : s.2 k' = stableRay true (.position y')) :
    ∃ d, y = child y' d := by
  cases h with
  | atom hx =>
      rcases k with ⟨_ | _ | k, hl⟩
      · cases (stableRay_inj hk).2
      · cases (stableRay_inj hk).1
      · exact absurd hl (by simp [atomShape, binaryStar])
  | tensor hx =>
      rcases k' with ⟨_ | _ | _ | k', hl'⟩
      · cases (stableRay_inj hk').1
      · cases (stableRay_inj hk').1
      · cases (stableRay_inj hk').2
        rcases k with ⟨_ | _ | _ | k, hl⟩
        · cases (stableRay_inj hk).2
          exact ⟨_, rfl⟩
        · cases (stableRay_inj hk).2
          exact ⟨_, rfl⟩
        · cases (stableRay_inj hk).1
        · exact absurd hl (by simp [tensorShape, ternaryStar])
      · exact absurd hl' (by simp [tensorShape, ternaryStar])
  | parKept hx =>
      rcases k' with ⟨_ | _ | k', hl'⟩
      · cases (stableRay_inj hk').1
      · cases (stableRay_inj hk').2
        rcases k with ⟨_ | _ | k, hl⟩
        · cases (stableRay_inj hk).2
          exact ⟨_, rfl⟩
        · cases (stableRay_inj hk).1
        · exact absurd hl (by simp [keptShape, binaryStar])
      · exact absurd hl' (by simp [keptShape, binaryStar])
  | parCut hx =>
      rcases k' with ⟨_ | k', hl'⟩
      · cases (stableRay_inj hk').1
      · exact absurd hl' (by simp [cutShape, unaryStar])
  | conclusion hB =>
      rcases k' with ⟨_ | _ | k', hl'⟩
      · cases (stableRay_inj hk').1
      · exact absurd hk' (fun h => by cases h)
      · exact absurd hl' (by simp [conclusionShape, binaryStar])

/-- **A source star with no positive position ray is a root's**: the star of a cut-off premise or
of a conclusion, whose first ray is at that root. -/
theorem SourceStar.bottom {ϕ : Switching} {Γ : List Formula} {s : RawStar signature}
    (h : SourceStar ϕ Γ s) (hno : ∀ (k : Fin s.1) y, s.2 k ≠ stableRay true (.position y)) :
    ∃ u, BottomVertex ϕ Γ u ∧ s.2 ⟨0, h.pos⟩ = stableRay false (.position u) := by
  cases h with
  | atom hx => exact absurd rfl (hno ⟨1, by simp [atomShape, binaryStar]⟩ _)
  | tensor hx => exact absurd rfl (hno ⟨2, by simp [tensorShape, ternaryStar]⟩ _)
  | parKept hx => exact absurd rfl (hno ⟨1, by simp [keptShape, binaryStar]⟩ _)
  | @parCut x a b hx =>
      obtain ⟨B, hB, hπ⟩ := hx
      refine ⟨child x (cutSide ϕ x), ⟨B, hB, .inr ?_⟩, rfl⟩
      have := cutRoute_of_par ϕ x.2 B (x.1, []) hπ
      simpa [child] using this
  | @conclusion m B hB => exact ⟨(m, []), ⟨B, hB, .inl rfl⟩, rfl⟩

end Shapes

/-! ## The execution of a presentation of the source test -/

section Execution

variable {ϕ : Switching} {Γ : List Formula} {R : RawConstellation signature}

/-- **The star of the located test a star of `R` goes to**: the star of `Test(⊢ Γ)^ϕ` holding the
vertex of its first ray (`seqStar`). -/
noncomputable def shapeImage (ϕ : Switching) (Γ : List Formula) (R : RawConstellation signature)
    (i : Nat) : Nat :=
  seqStar ϕ (LocatedBasis.indexed Γ 0) (siteVertex ((R.rayRef i 0).getD X))

/-- A ray of a star, by its position. -/
def rayAt {i : Nat} {s : RawStar signature} (hi : R i = some s) (k : Fin s.1) :
    IndexedRay R i :=
  ⟨s.1, s.2, hi, k⟩

theorem isSome_of_rayRef {T : RawConstellation signature} {j t : Nat} {v : Term signature}
    (h : T.rayRef j t = some v) : (T j).isSome := by
  obtain ⟨r, -, -⟩ := RawConstellation.exists_ray_of_rayRef h
  exact r.isSome

/-- **The ray at a reference is a ray of the star at that occurrence.** -/
theorem exists_starAt_of_rayRef {T : RawConstellation signature} {j t : Nat} {v : Term signature}
    (h : T.rayRef j t = some v) (o : T.Occurrence) (ho : o.val = j) :
    ∃ k : Fin (T.starAt o).1, k.val = t ∧ (T.starAt o).2 k = v := by
  subst ho
  obtain ⟨s, hs, k, hk, hv⟩ := rayRef_some h
  have e : T.starAt o = s := Option.get_of_eq_some _ hs
  subst e
  exact ⟨k, hk, hv⟩

/-- **The ray of the star at an occurrence, by reference.** -/
theorem rayRef_starAt {T : RawConstellation signature} (o : T.Occurrence) (k : Fin (T.starAt o).1) :
    T.rayRef o.val k.val = some ((T.starAt o).2 k) := by
  have h : T o.val = some (T.starAt o) := (Option.some_get o.property).symm
  simp [RawConstellation.rayRef, h, k.isLt]

theorem shapeImage_eq {i : Nat} {s : RawStar signature} (hi : R i = some s) (hs : SourceStar ϕ Γ s) :
    shapeImage ϕ Γ R i = seqStar ϕ (LocatedBasis.indexed Γ 0) (siteVertex (s.2 ⟨0, hs.pos⟩)) := by
  unfold shapeImage
  simp [RawConstellation.rayRef, hi, hs.pos]

/-- **Every site ray of a star of `R` is in the star of the located test that the star goes to.** -/
theorem shapeImage_site {i : Nat} {s : RawStar signature} (hi : R i = some s)
    (hs : SourceStar ϕ Γ s) {k : Fin s.1} {b : Bool} {ℓ : StableSite} (hk : s.2 k = stableRay b ℓ) :
    shapeImage ϕ Γ R i = seqStar ϕ (LocatedBasis.indexed Γ 0) ℓ.vertex :=
  (shapeImage_eq hi hs).trans (hs.site hk).symm

theorem selectPosition_stableRay {b : Bool} {y : SequentVertex} :
    HasSelectedColour selectPosition (stableRay b (.position y)) :=
  hasSelectedColour_stableRay.mpr (selectPosition_colour.mpr ⟨y, rfl⟩)

theorem not_selectPosition_address {b : Bool} {x : SequentVertex} :
    ¬ HasSelectedColour selectPosition (stableRay b (.address x)) := fun h => by
  obtain ⟨w, hw⟩ := selectPosition_colour.mp (hasSelectedColour_stableRay.mp h)
  cases hw

theorem not_selectPosition_root (w : SequentVertex) :
    ¬ HasSelectedColour selectPosition (rootRay w) := fun h =>
  not_selected_vertexTerm w (h.mono selectPosition_le)

theorem stableRay_ne_rootRay {b : Bool} {ℓ : StableSite} {w : SequentVertex} :
    stableRay b ℓ ≠ rootRay w := fun h => by cases h

theorem rootRay_inj {w w' : SequentVertex} (h : rootRay w = rootRay w') : w = w' := by
  unfold rootRay vertexTerm at h
  injection h with h₁
  injection h₁ with h₂
  exact SequentVertex.code_injective (sequentSymbol_injective h₂)

variable (hR : SourceShaped ϕ Γ R)
include hR

theorem SourceShaped.sourceStar {i : Nat} (r : IndexedRay R i) :
    SourceStar ϕ Γ ⟨r.count, r.star⟩ :=
  hR.star r.found

/-- **The rays of `R`**, by their shapes. -/
theorem SourceShaped.ray_cases {i : Nat} (r : IndexedRay R i) :
    (∃ x, IsLeaf Γ x ∧ (⟨r.count, r.star⟩ : RawStar signature) = atomShape x ∧ r.index.val = 0 ∧
        r.value = stableRay false (.address x)) ∨
      (∃ b y C, IsVertex Γ y C ∧ r.value = stableRay b (.position y)) ∨
      (∃ m B, Γ[m]? = some B ∧ (⟨r.count, r.star⟩ : RawStar signature) = conclusionShape m ∧
        r.index.val = 1 ∧ r.value = rootRay (m, [])) :=
  (hR.sourceStar r).ray_cases r.index

/-- **A ray of `R` with a position colour is at a position site of a vertex.** -/
theorem SourceShaped.position_of_selected {i : Nat} (r : IndexedRay R i)
    (h : HasSelectedColour selectPosition r.value) :
    ∃ b y C, IsVertex Γ y C ∧ r.value = stableRay b (.position y) := by
  rcases hR.ray_cases r with ⟨x, -, -, -, hv⟩ | h' | ⟨m, -, -, -, -, hv⟩
  · rw [hv] at h
    exact absurd h not_selectPosition_address
  · exact h'
  · rw [hv] at h
    exact absurd h (not_selectPosition_root _)

/-- **Every vertex has its positive position ray**, in the star of the atom, tensor or par at
it. -/
theorem SourceShaped.exists_pos {y : SequentVertex} {C : Formula} (hy : IsVertex Γ y C) :
    ∃ i, ∃ q : IndexedRay R i, q.value = stableRay true (.position y) := by
  cases C with
  | atom =>
      obtain ⟨i, hi⟩ := hR.has (.atom ⟨_, hy, rfl⟩)
      exact ⟨i, rayAt hi ⟨1, by simp [atomShape, binaryStar]⟩, rfl⟩
  | negAtom =>
      obtain ⟨i, hi⟩ := hR.has (.atom ⟨_, hy, rfl⟩)
      exact ⟨i, rayAt hi ⟨1, by simp [atomShape, binaryStar]⟩, rfl⟩
  | tensor a b =>
      obtain ⟨i, hi⟩ := hR.has (.tensor hy)
      exact ⟨i, rayAt hi ⟨2, by simp [tensorShape, ternaryStar]⟩, rfl⟩
  | par a b =>
      obtain ⟨i, hi⟩ := hR.has (.parKept (ϕ := ϕ) hy)
      exact ⟨i, rayAt hi ⟨1, by simp [keptShape, binaryStar]⟩, rfl⟩

/-- **Every vertex has its negative position ray**, in the star of its conclusion, of the tensor
below it, or of the par below it. -/
theorem SourceShaped.exists_neg {y : SequentVertex} {C : Formula} (hy : IsVertex Γ y C) :
    ∃ i, ∃ q : IndexedRay R i, q.value = stableRay false (.position y) := by
  obtain ⟨k, π⟩ := y
  obtain ⟨B, hB, hπ⟩ := hy
  rcases List.eq_nil_or_concat π with rfl | ⟨π', d, rfl⟩
  · obtain ⟨i, hi⟩ := hR.has (.conclusion hB)
    exact ⟨i, rayAt hi ⟨0, by simp [conclusionShape, binaryStar]⟩, rfl⟩
  · simp only [List.concat_eq_append] at hπ hB ⊢
    rw [Formula.at?_append] at hπ
    cases hD : B.at? π' with
    | none => rw [hD] at hπ; cases hπ
    | some D =>
    rw [hD] at hπ
    have hx : IsVertex Γ (k, π') D := ⟨B, hB, hD⟩
    cases D with
    | atom => simp [Formula.at?] at hπ
    | negAtom => simp [Formula.at?] at hπ
    | tensor a b =>
        obtain ⟨i, hi⟩ := hR.has (.tensor hx)
        cases d with
        | left => exact ⟨i, rayAt hi ⟨0, by simp [tensorShape, ternaryStar]⟩, rfl⟩
        | right => exact ⟨i, rayAt hi ⟨1, by simp [tensorShape, ternaryStar]⟩, rfl⟩
    | par a b =>
        obtain ⟨i, hi⟩ := hR.has (.parKept (ϕ := ϕ) hx)
        obtain ⟨i', hi'⟩ := hR.has (.parCut (ϕ := ϕ) hx)
        have hk : d = MLL.kept ϕ (k, π') ∨ d = cutSide ϕ (k, π') := by
          unfold MLL.kept cutSide
          cases d <;> cases ϕ (k, π') <;> simp
        rcases hk with rfl | rfl
        · exact ⟨i, rayAt hi ⟨0, by simp [keptShape, binaryStar]⟩, rfl⟩
        · exact ⟨i', rayAt hi' ⟨0, by simp [cutShape, unaryStar]⟩, rfl⟩

/-- **The opposite of a position ray is in `R`.** -/
theorem SourceShaped.exists_opposite {i : Nat} (r : IndexedRay R i) {b : Bool} {y : SequentVertex}
    (hr : r.value = stableRay b (.position y)) :
    ∃ i', ∃ q : IndexedRay R i', q.value = stableRay (!b) (.position y) := by
  obtain ⟨b', y', C, hy, hv⟩ := hR.position_of_selected r (hr ▸ selectPosition_stableRay)
  obtain ⟨-, e⟩ := stableRay_inj (hv.symm.trans hr)
  cases e
  cases b
  · exact hR.exists_pos hy
  · exact hR.exists_neg hy

/-- **Each position ray occurs once in `R`**: its opposite is in `R`, and has at most one
partner. -/
theorem SourceShaped.position_unique {i i' : Nat} (r : IndexedRay R i) (r' : IndexedRay R i')
    {b : Bool} {y : SequentVertex} (h : r.value = stableRay b (.position y))
    (h' : r'.value = stableRay b (.position y)) : i = i' ∧ r.index.val = r'.index.val := by
  obtain ⟨_, q, hq⟩ := hR.exists_opposite r h
  have hd : Dual selectPosition q.value (stableRay b (.position y)) := by
    rw [hq, dual_stableRay_iff]
    exact ⟨selectPosition_colour.mpr ⟨y, rfl⟩, selectPosition_colour.mpr ⟨y, rfl⟩, by simp, rfl⟩
  exact hR.atMostOnePartner q r r' (h ▸ hd) (h' ▸ hd)

/-- **Unique partners at the position sites.** -/
theorem SourceShaped.uniquePartners : R.UniquePartners selectPosition := by
  intro i r hr
  obtain ⟨b, y, -, -, hv⟩ := hR.position_of_selected r hr
  obtain ⟨j, q, hq⟩ := hR.exists_opposite r hv
  have hd : Dual selectPosition r.value q.value := by
    rw [hv, hq, dual_stableRay_iff]
    exact ⟨selectPosition_colour.mpr ⟨y, rfl⟩, selectPosition_colour.mpr ⟨y, rfl⟩, by simp, rfl⟩
  exact ⟨j, q, hd, fun j' s' hs' => hR.atMostOnePartner r s' q hs' hd⟩

/-- **Linked rays of `R` have one colour-erased term**: they are `±p_y(X)` at one site. -/
theorem SourceShaped.equalLinked : R.EqualLinked selectPosition := by
  intro i j s s' hd
  obtain ⟨b, y, -, -, hv⟩ := hR.position_of_selected s hd.1
  obtain ⟨b', y', -, -, hv'⟩ := hR.position_of_selected s' hd.2.1
  rw [hv, hv'] at hd ⊢
  obtain ⟨-, -, -, e⟩ := dual_stableRay_iff.mp hd
  cases e
  rfl

omit hR in
theorem stableRay_oneVariable' (b : Bool) (ℓ : StableSite) :
    (stableRay b ℓ).HasVar 0 ∧ ∀ z, (stableRay b ℓ).HasVar z → z = 0 := by
  have hpos : 0 < (Head.colour b ℓ.colour ℓ.colour_colourable : Head signature).arity := by
    rw [show (Head.colour b ℓ.colour ℓ.colour_colourable : Head signature).arity =
      signature.arity ℓ.colour from rfl, arity_of_colourable ℓ.colour_colourable]
    exact Nat.one_pos
  exact ⟨⟨⟨0, hpos⟩, rfl⟩, fun _ ⟨_, h⟩ => h.symm⟩

omit hR in
theorem rootRay_oneVariable (w : SequentVertex) :
    (rootRay w).HasVar 0 ∧ ∀ z, (rootRay w).HasVar z → z = 0 := by
  have hpos : 0 < (Head.plain (sequentSymbol w.code) : Head signature).arity := by
    rw [show (Head.plain (sequentSymbol w.code) : Head signature).arity =
      signature.arity (sequentSymbol w.code) from rfl, arity_sequentSymbol]
    exact Nat.one_pos
  exact ⟨⟨⟨0, hpos⟩, rfl⟩, fun _ ⟨_, h⟩ => h.symm⟩

/-- **Every ray of `R` has the one variable `X`.** -/
theorem SourceShaped.oneVariable : R.OneVariable := by
  intro i r
  rcases hR.ray_cases r with ⟨_, _, _, _, hv⟩ | ⟨_, _, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩
  · rw [hv]
    exact stableRay_oneVariable' _ _
  · rw [hv]
    exact stableRay_oneVariable' _ _
  · rw [hv]
    exact rootRay_oneVariable _

/-- **Linked stars go to one star of the located test.** -/
theorem SourceShaped.image_linked {i j : Nat} (h : R.Linked selectPosition i j) :
    shapeImage ϕ Γ R i = shapeImage ϕ Γ R j := by
  obtain ⟨r, s, hd⟩ := h
  obtain ⟨b, y, -, -, hv⟩ := hR.position_of_selected r hd.1
  obtain ⟨b', y', -, -, hv'⟩ := hR.position_of_selected s hd.2.1
  have e : y = y' := by
    rw [hv, hv'] at hd
    obtain ⟨-, -, -, e⟩ := dual_stableRay_iff.mp hd
    cases e
    rfl
  subst e
  rw [shapeImage_site r.found (hR.sourceStar r) hv, shapeImage_site s.found (hR.sourceStar s) hv']

/-- **The image of a star of `R` is a star of the rooted test.** -/
theorem SourceShaped.image_isSome (o : R.Occurrence) :
    (rootedTest Γ ϕ (shapeImage ϕ Γ R o.val)).isSome := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp o.property
  have hss := hR.star hs
  obtain ⟨b, ℓ, hℓ⟩ := hss.first
  rw [shapeImage_site hs hss hℓ]
  have hv : ∃ C, IsVertex Γ ℓ.vertex C := by
    rcases hss.ray_cases ⟨0, hss.pos⟩ with ⟨x, hx, -, -, h⟩ | ⟨b', y, C, hy, h⟩ | ⟨-, -, -, -, h, -⟩
    · cases (stableRay_inj (hℓ.symm.trans h)).2
      exact hx.vertex
    · cases (stableRay_inj (hℓ.symm.trans h)).2
      exact ⟨C, hy⟩
    · cases h
  obtain ⟨C, hC⟩ := hv
  obtain ⟨z, hz, he⟩ := exists_leaf_seqStar ϕ C _ hC
  rw [← he]
  exact isSome_of_rayRef (rootedConclusionsTest_of_ray ϕ _ (switchingTest_rayRef ϕ hz))

omit hR in
theorem exists_bound : ∀ {m : Nat} (f : Fin m → Nat), ∃ n, ∀ k, f k < n
  | 0, _ => ⟨0, fun k => k.elim0⟩
  | m + 1, f => by
      obtain ⟨n, hn⟩ := exists_bound (fun k : Fin m => f k.succ)
      refine ⟨max n (f 0 + 1), fun k => ?_⟩
      refine Fin.cases ?_ (fun k => ?_) k
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
      · exact Nat.lt_of_lt_of_le (hn k) (Nat.le_max_left _ _)

/-- **A root star**: one with no positive position ray. -/
def NoPositive (s : RawStar signature) : Prop :=
  ∀ (k : Fin s.1) (y : SequentVertex), s.2 k ≠ stableRay true (.position y)

/-- **Every star reaches a root star with its image**, going down along the positive position
rays: by induction on a bound for the depth of its positive ray. -/
theorem SourceShaped.descent : ∀ (n : Nat) {i : Nat} {s : RawStar signature}, R i = some s →
    (∀ (k : Fin s.1) (y : SequentVertex), s.2 k = stableRay true (.position y) → y.2.length < n) →
      ∃ b sb, R b = some sb ∧ NoPositive sb ∧ shapeImage ϕ Γ R b = shapeImage ϕ Γ R i ∧
        R.LinkReach selectPosition i b
  | n, i, s, hi, hn => by
      by_cases hp : ∃ (k : Fin s.1) (y : SequentVertex), s.2 k = stableRay true (.position y)
      · obtain ⟨k, y, hk⟩ := hp
        cases n with
        | zero => exact absurd (hn k y hk) (Nat.not_lt_zero _)
        | succ m =>
        obtain ⟨i', q, hq⟩ := hR.exists_opposite (rayAt hi k) hk
        have hlink : R.Linked selectPosition i i' := by
          refine ⟨rayAt hi k, q, ?_⟩
          show Dual selectPosition (s.2 k) q.value
          rw [hk, hq, dual_stableRay_iff]
          exact ⟨selectPosition_colour.mpr ⟨y, rfl⟩, selectPosition_colour.mpr ⟨y, rfl⟩, rfl, rfl⟩
        have hs' := hR.sourceStar q
        obtain ⟨b, sb, hb, hno, himg, hreach⟩ := SourceShaped.descent m q.found
          (fun k' y' hk' => by
            obtain ⟨d, rfl⟩ := hs'.premise (k := q.index) hq hk'
            have := hn k _ hk
            simp only [child, List.length_append, List.length_singleton] at this
            omega)
        exact ⟨b, sb, hb, hno, himg.trans (hR.image_linked hlink).symm,
          (RawConstellation.LinkReach.single hlink).trans hreach⟩
      · exact ⟨i, s, hi, fun k y h => hp ⟨k, y, h⟩, rfl, .refl⟩

theorem SourceShaped.descent' {i : Nat} {s : RawStar signature} (hi : R i = some s) :
    ∃ b sb, R b = some sb ∧ NoPositive sb ∧ shapeImage ϕ Γ R b = shapeImage ϕ Γ R i ∧
      R.LinkReach selectPosition i b := by
  obtain ⟨n, hn⟩ := exists_bound (fun k : Fin s.1 => (siteVertex (s.2 k)).2.length)
  refine hR.descent n hi fun k y hk => ?_
  have := hn k
  rw [hk, siteVertex_stableRay] at this
  exact this

/-- **Root stars with one image are one star.** -/
theorem SourceShaped.bottom_unique {b b' : Nat} {sb sb' : RawStar signature} (hb : R b = some sb)
    (hb' : R b' = some sb') (hno : NoPositive sb) (hno' : NoPositive sb')
    (he : shapeImage ϕ Γ R b = shapeImage ϕ Γ R b') : b = b' := by
  have hs := hR.star hb
  have hs' := hR.star hb'
  obtain ⟨u, hu, h₀⟩ := hs.bottom hno
  obtain ⟨u', hu', h₀'⟩ := hs'.bottom hno'
  rw [shapeImage_site hb hs h₀, shapeImage_site hb' hs' h₀'] at he
  have e := hu.inj hu' he
  subst e
  exact (hR.position_unique (rayAt hb ⟨0, hs.pos⟩) (rayAt hb' ⟨0, hs'.pos⟩) h₀ h₀').1

/-- **Every star of the rooted test has a star of `R` going to it**: an atom's star for a leaf
ray, a conclusion's star for a root. -/
theorem SourceShaped.exists_preimage (j : (rootedTest Γ ϕ).Occurrence) :
    ∃ i s, R i = some s ∧ shapeImage ϕ Γ R i = j.val := by
  obtain ⟨v, hv⟩ := rootedConclusionsTest_raysAtZero ϕ _ j.val j.property
  rcases rootedConclusionsTest_ray ϕ Γ 0 j.val 0 hv with h | ⟨k, B, -, hB, hj, -, -⟩
  · obtain ⟨x, hx, hj, -, -⟩ := switchingTest_ray ϕ h
    obtain ⟨i, hi⟩ := hR.has (.atom (ϕ := ϕ) hx)
    exact ⟨i, _, hi, (shapeImage_site hi (.atom hx) (k := ⟨0, by simp [atomShape, binaryStar]⟩)
      rfl).trans hj⟩
  · rw [Nat.sub_zero] at hB
    obtain ⟨i, hi⟩ := hR.has (.conclusion (ϕ := ϕ) hB)
    exact ⟨i, _, hi, (shapeImage_site hi (.conclusion hB)
      (k := ⟨0, by simp [conclusionShape, binaryStar]⟩) rfl).trans hj.symm⟩

theorem SourceShaped.exists_bottom (j : (rootedTest Γ ϕ).Occurrence) :
    ∃ b sb, R b = some sb ∧ NoPositive sb ∧ shapeImage ϕ Γ R b = j.val := by
  obtain ⟨i, s, hi, hj⟩ := hR.exists_preimage j
  obtain ⟨b, sb, hb, hno, himg, -⟩ := hR.descent' hi
  exact ⟨b, sb, hb, hno, himg.trans hj⟩

/-- **The root star of each star of the rooted test.** -/
noncomputable def SourceShaped.occ (j : (rootedTest Γ ϕ).Occurrence) : R.Occurrence :=
  ⟨Classical.choose (hR.exists_bottom j), by
    obtain ⟨sb, hb, -⟩ := Classical.choose_spec (hR.exists_bottom j)
    rw [hb]
    rfl⟩

theorem SourceShaped.occ_spec (j : (rootedTest Γ ϕ).Occurrence) :
    ∃ sb, R (hR.occ j).val = some sb ∧ NoPositive sb ∧ shapeImage ϕ Γ R (hR.occ j).val = j.val :=
  Classical.choose_spec (hR.exists_bottom j)

omit hR in
/-- **The rays of a star of the rooted test are distinct.** -/
theorem rootedTest_injective (j : (rootedTest Γ ϕ).Occurrence) :
    Function.Injective ((rootedTest Γ ϕ).starAt j).2 := by
  intro k k' he
  have h₁ := rayRef_starAt j k
  have h₂ := rayRef_starAt j k'
  rw [he] at h₁
  refine Fin.ext ?_
  rcases rootedConclusionsTest_ray ϕ Γ 0 _ _ h₁ with h₁ | ⟨m, B, -, hB, -, ht, hv⟩ <;>
    rcases rootedConclusionsTest_ray ϕ Γ 0 _ _ h₂ with h₂ | ⟨m', B', -, hB', -, ht', hv'⟩
  · obtain ⟨x, -, -, hp, hv⟩ := switchingTest_ray ϕ h₁
    obtain ⟨x', -, -, hp', hv'⟩ := switchingTest_ray ϕ h₂
    cases (stableRay_inj (hv.symm.trans hv')).2
    exact hp.symm.trans hp'
  · obtain ⟨x, -, -, -, hv⟩ := switchingTest_ray ϕ h₁
    exact absurd (hv.symm.trans hv') stableRay_ne_rootRay
  · obtain ⟨x, -, -, -, hv'⟩ := switchingTest_ray ϕ h₂
    exact absurd (hv'.symm.trans hv) stableRay_ne_rootRay
  · have e := rootRay_inj (hv.symm.trans hv')
    simp only [Prod.mk.injEq, and_true] at e
    subst e
    rw [hB, Option.some.injEq] at hB'
    subst hB'
    exact ht.trans ht'.symm

omit hR in
/-- **The image of an atom's star** is the star of its leaf. -/
theorem shapeImage_atom {i : Nat} {x : SequentVertex} (hi : R i = some (atomShape x))
    (hx : IsLeaf Γ x) : shapeImage ϕ Γ R i = seqStar ϕ (LocatedBasis.indexed Γ 0) x :=
  shapeImage_site hi (.atom hx) (k := ⟨0, by simp [atomShape, binaryStar]⟩) rfl

omit hR in
/-- **The image of a conclusion's star** is the star of its root. -/
theorem shapeImage_conclusion {i m : Nat} {B : Formula} (hi : R i = some (conclusionShape m))
    (hB : Γ[m]? = some B) :
    shapeImage ϕ Γ R i = seqStar ϕ (LocatedBasis.indexed Γ 0) (m, []) :=
  shapeImage_site hi (.conclusion hB) (k := ⟨0, by simp [conclusionShape, binaryStar]⟩) rfl

/-- **The source test executes to the rooted test**: for a presentation `R` of the stable source
test (`SourceShaped`), `Ex_A(R)`, executing the position-site colours `A` (`selectPosition`), and
`rootedTest Γ ϕ` are equivalent presentations, counting classes, on the library's ray-injective
execution under `hMGU`. -/
theorem SourceShaped.execution (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
    (rayInjectiveExecutionRaw hMGU R selectPosition).PresentationEquivalent (rootedTest Γ ϕ) := by
  obtain ⟨N, hN⟩ := hR.support
  refine rayInjectiveExecutionRaw_presentationEquivalent_ofFibres hMGU hN hR.uniquePartners
    hR.equalLinked hR.oneVariable hR.acyclic (shapeImage ϕ Γ R) (fun i j h => hR.image_linked h)
    hR.image_isSome hR.occ (fun j => by obtain ⟨_, _, _, h⟩ := hR.occ_spec j; exact h) ?_ rootedTest_injective ?_ ?_ ?_
  · intro o
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp o.property
    obtain ⟨b, sb, hb, hno, himg, hreach⟩ := hR.descent' hs
    obtain ⟨sb', hb', hno', himg'⟩ := hR.occ_spec ⟨shapeImage ϕ Γ R o.val, hR.image_isSome o⟩
    have e := hR.bottom_unique hb' hb hno' hno (himg'.trans himg.symm)
    rw [e]
    exact hreach.symm
  · intro j i r hi hr
    rcases hR.ray_cases r with ⟨x, hx, hs, -, hv⟩ | ⟨b, y, -, -, hv⟩ | ⟨m, B, hB, hs, -, hv⟩
    · have hfound : R i = some (atomShape x) := r.found.trans (congrArg some hs)
      rw [shapeImage_atom hfound hx] at hi
      obtain ⟨k, -, hk⟩ := exists_starAt_of_rayRef
        (rootedConclusionsTest_of_ray ϕ _ (switchingTest_rayRef ϕ hx)) j hi.symm
      exact ⟨k, hk.trans hv.symm⟩
    · rw [hv] at hr
      exact absurd selectPosition_stableRay hr
    · have hfound : R i = some (conclusionShape m) := r.found.trans (congrArg some hs)
      rw [shapeImage_conclusion hfound hB] at hi
      obtain ⟨k, -, hk⟩ := exists_starAt_of_rayRef
        (rootedConclusionsTest_root ϕ Γ 0 m (Nat.zero_le _) (by simpa using hB)) j hi.symm
      exact ⟨k, hk.trans hv.symm⟩
  · intro j k
    rcases rootedConclusionsTest_ray ϕ Γ 0 _ _ (rayRef_starAt j k) with h | ⟨m, B, -, hB, hj, -, hv⟩
    · obtain ⟨x, hx, hj, -, hv⟩ := switchingTest_ray ϕ h
      obtain ⟨i, hi⟩ := hR.has (.atom (ϕ := ϕ) hx)
      exact ⟨i, rayAt hi ⟨0, by simp [atomShape, binaryStar]⟩,
        (shapeImage_atom hi hx).trans hj, not_selectPosition_address, hv.symm⟩
    · rw [Nat.sub_zero] at hB
      obtain ⟨i, hi⟩ := hR.has (.conclusion (ϕ := ϕ) hB)
      exact ⟨i, rayAt hi ⟨1, by simp [conclusionShape, binaryStar]⟩,
        (shapeImage_conclusion hi hB).trans hj.symm, not_selectPosition_root _, hv.symm⟩
  · intro i i' r r' _ hr hr' he
    rcases hR.ray_cases r with ⟨x, hx, hs, h0, hv⟩ | ⟨b, y, -, -, hv⟩ | ⟨m, B, hB, hs, h1, hv⟩
    · rcases hR.ray_cases r' with ⟨x', hx', hs', h0', hv'⟩ | ⟨b, y, -, -, hv'⟩ |
        ⟨m', B', hB', hs', h1', hv'⟩
      · cases (stableRay_inj (hv.symm.trans (he.trans hv'))).2
        have hf : R i = some (atomShape x) := r.found.trans (congrArg some hs)
        have hf' : R i' = some (atomShape x) := r'.found.trans (congrArg some hs')
        refine ⟨(hR.position_unique (rayAt hf ⟨1, by simp [atomShape, binaryStar]⟩)
          (rayAt hf' ⟨1, by simp [atomShape, binaryStar]⟩) rfl rfl).1, h0.trans h0'.symm⟩
      · rw [hv'] at hr'
        exact absurd selectPosition_stableRay hr'
      · exact absurd (hv.symm.trans (he.trans hv')) stableRay_ne_rootRay
    · rw [hv] at hr
      exact absurd selectPosition_stableRay hr
    · rcases hR.ray_cases r' with ⟨x', hx', hs', h0', hv'⟩ | ⟨b, y, -, -, hv'⟩ |
        ⟨m', B', hB', hs', h1', hv'⟩
      · exact absurd (hv'.symm.trans (he.symm.trans hv)) stableRay_ne_rootRay
      · rw [hv'] at hr'
        exact absurd selectPosition_stableRay hr'
      · have e := rootRay_inj (hv.symm.trans (he.trans hv'))
        simp only [Prod.mk.injEq, and_true] at e
        subst e
        have hf : R i = some (conclusionShape m) := r.found.trans (congrArg some hs)
        have hf' : R i' = some (conclusionShape m) := r'.found.trans (congrArg some hs')
        refine ⟨(hR.position_unique (rayAt hf ⟨0, by simp [conclusionShape, binaryStar]⟩)
          (rayAt hf' ⟨0, by simp [conclusionShape, binaryStar]⟩) rfl rfl).1, h1.trans h1'.symm⟩

end Execution

/-! ## The stable test of an eligible structure is a presentation of the source test -/

theorem mem_zip_map_of_mem {α β : Type} (g : α → β) :
    ∀ (l : List α) {a : α}, a ∈ l → (a, g a) ∈ l.zip (l.map g)
  | [], _, h => by cases h
  | b :: l, a, h => by
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h ⊢
      rcases h with rfl | h
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (mem_zip_map_of_mem g l h)

namespace ProofStructure

variable {n : Nat} {p : ProofStructure n}

section Eligible

variable (hwf : p.WellFormed = true) (hcut : p.cuts = []) {label : Fin n → Formula}
  (hty : p.WellTyped label = true) {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)
  (ϕ : Switching)
include hwf hcut hty hΓ

omit hcut hΓ in
/-- **A live position with an atomic label is an atom**: no tensor or par link concludes it. -/
theorem isAtom_of_atomic {v : Fin n} (hv : v ∈ p.live) (hC : (label v).IsAtomic = true) :
    p.IsAtom v = true := by
  refine isAtom_of_introducer?_eq_none hwf hv ?_
  cases h : p.introducer? v with
  | none => rfl
  | some l =>
      obtain ⟨hl, rfl⟩ := introducer?_spec h
      have hty' := hty
      simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty'
      rcases List.mem_append.mp hl with hl | hl
      · rw [hty'.1.1.2 l hl] at hC
        cases hC
      · rw [hty'.1.2 l hl] at hC
        cases hC

/-- **The stars of the stable test of an eligible structure are the source stars of `⊢ Γ`.** -/
theorem stableTest_sourceStar {Φ' : RawConstellation signature}
    (hΦ' : p.stableTest? (p.switchingOf ϕ) = some Φ') {i : Nat} {s : RawStar signature}
    (hs : Φ' i = some s) : SourceStar ϕ Γ s := by
  have hlinks := ((wellFormed_iff p).mp hwf).2.2.1
  have hty' := hty
  simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty'
  unfold stableTest? at hΦ'
  simp only [switchingOf_length, ↓reduceIte] at hΦ'
  cases hm : p.axiomEnds.mapM p.stableAtomStar? with
  | none => rw [hm] at hΦ'; cases hΦ'
  | some atoms =>
  rw [hm] at hΦ'
  simp only [Option.map_some, Option.some.injEq] at hΦ'
  subst hΦ'
  have hmem : s ∈ atoms ++ p.tensors.map p.stableTensorStar ++
      (p.pars.zip (p.switchingOf ϕ)).flatMap (fun lc => p.stableParStars lc.1 lc.2) ++
      p.conclusions.map p.stableConclusionStar := List.mem_of_getElem? hs
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hmem
  rcases hmem with ((hs | ⟨l, hl, rfl⟩) | ⟨⟨l, ch⟩, hl, hs⟩) | ⟨v, hv, rfl⟩
  · obtain ⟨v, -, hv⟩ := List.mem_of_mapM_some hm hs
    unfold stableAtomStar? at hv
    cases ha : p.address? v with
    | none => rw [ha] at hv; cases hv
    | some cπ =>
    obtain ⟨c, π⟩ := cπ
    rw [ha] at hv
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hv
    subst hv
    have hname := nameOf_eq (name?_of_address ha)
    have hleaf : IsLeaf Γ (p.conclusions.idxOf c, π) := by
      have := nameOf_isVertex hwf hcut hty hΓ (live_of_address hwf ha)
      rw [hname] at this
      exact ⟨_, this, isAtomic_of_isAtom hty (isAtom_of_address? ha)⟩
    have e : binaryStar (stableRay false (p.addressSiteOf c π)) (stableRay true (p.positionSite v)) =
        atomShape (p.conclusions.idxOf c, π) := by
      unfold positionSite
      rw [hname]
      rfl
    rw [e]
    exact .atom hleaf
  · have hl' := List.mem_append_left p.pars hl
    have hvx := nameOf_isVertex hwf hcut hty hΓ (hlinks l hl').1
    rw [hty'.1.1.2 l hl] at hvx
    have e : p.stableTensorStar l = tensorShape (p.nameOf l.principal) := by
      unfold stableTensorStar tensorShape positionSite
      rw [show l.left = l.premise .left from rfl, show l.right = l.premise .right from rfl,
        nameOf_premise hwf hcut hty hΓ hl' .left, nameOf_premise hwf hcut hty hΓ hl' .right]
      rfl
    rw [e]
    exact .tensor hvx
  · have hl₀ := (List.of_mem_zip hl).1
    have hch : ch = ϕ (p.nameOf l.principal) := mem_zip_map _ p.pars hl
    have hl' := List.mem_append_right p.tensors hl₀
    have hvx := nameOf_isVertex hwf hcut hty hΓ (hlinks l hl').1
    rw [hty'.1.2 l hl₀] at hvx
    have e₁ := nameOf_premise hwf hcut hty hΓ hl' .left
    have e₂ := nameOf_premise hwf hcut hty hΓ hl' .right
    unfold stableParStars at hs
    subst hch
    cases hϕ : ϕ (p.nameOf l.principal) with
    | true =>
        simp only [hϕ, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · have e : unaryStar (stableRay false (p.positionSite l.left)) =
              cutShape ϕ (p.nameOf l.principal) := by
            unfold cutShape cutSide positionSite
            rw [show l.left = l.premise .left from rfl, e₁, hϕ]
            rfl
          rw [e]
          exact .parCut hvx
        · have e : binaryStar (stableRay false (p.positionSite l.right))
              (stableRay true (p.positionSite l.principal)) = keptShape ϕ (p.nameOf l.principal) := by
            unfold keptShape MLL.kept positionSite
            rw [show l.right = l.premise .right from rfl, e₂, hϕ]
            rfl
          rw [e]
          exact .parKept hvx
    | false =>
        simp only [hϕ, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false] at hs
        rcases hs with rfl | rfl
        · have e : binaryStar (stableRay false (p.positionSite l.left))
              (stableRay true (p.positionSite l.principal)) = keptShape ϕ (p.nameOf l.principal) := by
            unfold keptShape MLL.kept positionSite
            rw [show l.left = l.premise .left from rfl, e₁, hϕ]
            rfl
          rw [e]
          exact .parKept hvx
        · have e : unaryStar (stableRay false (p.positionSite l.right)) =
              cutShape ϕ (p.nameOf l.principal) := by
            unfold cutShape cutSide positionSite
            rw [show l.right = l.premise .right from rfl, e₂, hϕ]
            rfl
          rw [e]
          exact .parCut hvx
  · have hname : p.nameOf v = (p.conclusions.idxOf v, []) := nameOf_eq (name?_conclusion hv)
    have hB : Γ[p.conclusions.idxOf v]? = some (label v) := by
      rw [← hΓ, List.getElem?_map,
        List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hv), List.getElem_idxOf]
      rfl
    have e : p.stableConclusionStar v = conclusionShape (p.conclusions.idxOf v) := by
      unfold stableConclusionStar conclusionShape positionSite
      rw [hname]
    rw [e]
    exact .conclusion hB

/-- **Every source star of `⊢ Γ` is a star of the stable test of an eligible structure.** -/
theorem stableTest_has {Φ' : RawConstellation signature}
    (hΦ' : p.stableTest? (p.switchingOf ϕ) = some Φ') {s : RawStar signature}
    (hs : SourceStar ϕ Γ s) : ∃ i, Φ' i = some s := by
  have hlinks := ((wellFormed_iff p).mp hwf).2.2.1
  unfold stableTest? at hΦ'
  simp only [switchingOf_length, ↓reduceIte] at hΦ'
  cases hm : p.axiomEnds.mapM p.stableAtomStar? with
  | none => rw [hm] at hΦ'; cases hΦ'
  | some atoms =>
  rw [hm] at hΦ'
  simp only [Option.map_some, Option.some.injEq] at hΦ'
  subst hΦ'
  suffices h : s ∈ atoms ++ p.tensors.map p.stableTensorStar ++
      (p.pars.zip (p.switchingOf ϕ)).flatMap (fun lc => p.stableParStars lc.1 lc.2) ++
      p.conclusions.map p.stableConclusionStar by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
    exact ⟨i, hi⟩
  simp only [List.mem_append, List.mem_map, List.mem_flatMap]
  have hpiece : ∀ {w : SequentVertex} {B : Formula} {x : TestPiece}, IsVertex Γ w B →
      pieceOf w B = some x → x ∈ structurePieces p := fun hw hx =>
    (mem_structurePieces_iff hwf hcut hty hΓ _).mpr (mem_sequentPieces.mpr (.inl ⟨_, _, hw, hx⟩))
  cases hs with
  | @atom x hx =>
      obtain ⟨C, hC, hCa⟩ := hx
      obtain ⟨v, hv, hname, hlab⟩ := exists_name?_of_isVertex hwf hty hΓ hC
      have hatom := isAtom_of_atomic hwf hty hv (hlab ▸ hCa)
      obtain ⟨c, π, ha⟩ := address?_of_isAtom hwf (named_of_wellTyped hwf hty) hatom
      have hx : x = (p.conclusions.idxOf c, π) := Option.some.inj (hname.symm.trans (name?_of_address ha))
      subst hx
      refine .inl (.inl (.inl (List.mem_mapM_of_mem hm (mem_axiomEnds_of_isAtom hatom) ?_)))
      unfold stableAtomStar?
      rw [ha]
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
      unfold positionSite
      rw [nameOf_eq hname]
      rfl
  | @tensor x a b hx =>
      have hp := hpiece hx (x := .tensor x) rfl
      rcases mem_structurePieces.mp hp with ⟨l, hl, he⟩ | ⟨l, -, he⟩ | ⟨v, -, he⟩
      · cases he
        have hl' := List.mem_append_left p.pars hl
        refine .inl (.inl (.inr ⟨l, hl, ?_⟩))
        unfold stableTensorStar tensorShape positionSite
        rw [show l.left = l.premise .left from rfl, show l.right = l.premise .right from rfl,
          nameOf_premise hwf hcut hty hΓ hl' .left, nameOf_premise hwf hcut hty hΓ hl' .right]
        rfl
      · cases he
      · cases he
  | @parKept x a b hx =>
      have hp := hpiece hx (x := .par x) rfl
      rcases mem_structurePieces.mp hp with ⟨l, -, he⟩ | ⟨l, hl, he⟩ | ⟨v, -, he⟩
      · cases he
      · cases he
        have hl' := List.mem_append_right p.tensors hl
        refine .inl (.inr ⟨(l, ϕ (p.nameOf l.principal)), mem_zip_map_of_mem _ p.pars hl, ?_⟩)
        have e₁ := nameOf_premise hwf hcut hty hΓ hl' .left
        have e₂ := nameOf_premise hwf hcut hty hΓ hl' .right
        unfold stableParStars keptShape MLL.kept positionSite
        cases hϕ : ϕ (p.nameOf l.principal)
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
          refine .inl ?_
          rw [show l.left = l.premise .left from rfl, e₁]
          rfl
        · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
          refine .inr ?_
          rw [show l.right = l.premise .right from rfl, e₂]
          rfl
      · cases he
  | @parCut x a b hx =>
      have hp := hpiece hx (x := .par x) rfl
      rcases mem_structurePieces.mp hp with ⟨l, -, he⟩ | ⟨l, hl, he⟩ | ⟨v, -, he⟩
      · cases he
      · cases he
        have hl' := List.mem_append_right p.tensors hl
        refine .inl (.inr ⟨(l, ϕ (p.nameOf l.principal)), mem_zip_map_of_mem _ p.pars hl, ?_⟩)
        have e₁ := nameOf_premise hwf hcut hty hΓ hl' .left
        have e₂ := nameOf_premise hwf hcut hty hΓ hl' .right
        unfold stableParStars cutShape cutSide positionSite
        cases hϕ : ϕ (p.nameOf l.principal)
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
          refine .inr ?_
          rw [show l.right = l.premise .right from rfl, e₂]
          rfl
        · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
          refine .inl ?_
          rw [show l.left = l.premise .left from rfl, e₁]
          rfl
      · cases he
  | @conclusion k B hB =>
      have hk : k < Γ.length := (List.getElem?_eq_some_iff.mp hB).1
      have hp := (mem_structurePieces_iff hwf hcut hty hΓ (.concl k)).mpr
        (mem_sequentPieces.mpr (.inr ⟨k, hk, rfl⟩))
      rcases mem_structurePieces.mp hp with ⟨l, -, he⟩ | ⟨l, -, he⟩ | ⟨v, hv, he⟩
      · cases he
      · cases he
      · cases he
        refine .inr ⟨v, hv, ?_⟩
        unfold stableConclusionStar conclusionShape positionSite
        rw [nameOf_eq (name?_conclusion hv)]

/-- **The stable test of an eligible structure is a presentation of the source test of `⊢ Γ`**,
for the switching `switchingOf ϕ`: well formed, well typed, cut-free, with conclusions `Γ`. -/
theorem sourceShaped {Φ' : RawConstellation signature}
    (hΦ' : p.stableTest? (p.switchingOf ϕ) = some Φ') : SourceShaped ϕ Γ Φ' := by
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  obtain ⟨Ψ', hΨ', -⟩ := stableVehicle?_of_testVehicle? hΨ
  have hnamed := named_of_wellTyped hwf hty
  refine ⟨stableTest_sourceStar hwf hcut hty hΓ ϕ hΦ', stableTest_has hwf hcut hty hΓ ϕ hΦ',
    ?_, ?_, DependencyAcyclic.left_of_disjointUnion
      (stableUnion_positionAcyclic hwf hcut hty ϕ hΦ hΨ hΦ' hΨ')⟩
  · exact RawConstellation.AtMostOnePartner.mono selectPosition_le
      ((RawConstellation.RayEmbedding.inl Φ' Ψ').atMostOnePartner
        (stable_linearPair hwf hcut hnamed hΦ hΨ hΦ' hΨ').linear)
  · unfold stableTest? at hΦ'
    simp only [switchingOf_length, ↓reduceIte] at hΦ'
    cases hm : p.axiomEnds.mapM p.stableAtomStar? with
    | none => rw [hm] at hΦ'; cases hΦ'
    | some atoms =>
    rw [hm] at hΦ'
    simp only [Option.map_some, Option.some.injEq] at hΦ'
    subst hΦ'
    exact ⟨_, fun i hi => by
      simp only [RawConstellation.ofList, Option.isSome_iff_exists, List.getElem?_eq_some_iff] at hi
      obtain ⟨_, h, _⟩ := hi
      exact h⟩

end Eligible

end ProofStructure

/-! ## The correspondence -/

namespace ProofStructure

variable {n : Nat} {p : ProofStructure n}

/-- **The execution correspondence** (thesis §68.6's pre-executed test, #58's C3 item (iii)(c)).
For a well-formed, well-typed, cut-free structure with conclusions `Γ` and a switching `ϕ`,
partially executing #294's stable test `stableTest? (switchingOf ϕ)` along the position-site
colours (`selectPosition`, the internal links of the switched syntax forest) gives `rootedTest Γ ϕ`:
#307's located test `switchingTest Γ ϕ` with the root `q_{(k, ε)}(X)` of each conclusion added to
its root star. Up to equivalence of presentations, counting classes (multiplicities included), on
the library's ray-injective execution under `hMGU`. -/
theorem stableTest_execution
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (hwf : p.WellFormed = true) (hcut : p.cuts = []) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)
    (ϕ : Switching) {Φ' : RawConstellation signature}
    (hΦ' : p.stableTest? (p.switchingOf ϕ) = some Φ') :
    (rayInjectiveExecutionRaw hMGU Φ' selectPosition).PresentationEquivalent (rootedTest Γ ϕ) :=
  (sourceShaped hwf hcut hty hΓ ϕ hΦ').execution hMGU

/-- **The stable test exists and executes to the rooted test**, for every switching. -/
theorem exists_stableTest_execution
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (hwf : p.WellFormed = true) (hcut : p.cuts = []) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)
    (ϕ : Switching) :
    ∃ Φ', p.stableTest? (p.switchingOf ϕ) = some Φ' ∧
      (rayInjectiveExecutionRaw hMGU Φ' selectPosition).PresentationEquivalent (rootedTest Γ ϕ) := by
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨Φ', hΦ', -⟩ := stableTest?_of_test? hwf hcut hΦ
  exact ⟨Φ', hΦ', stableTest_execution hMGU hwf hcut hty hΓ ϕ hΦ'⟩

end ProofStructure

/-! ## Erasing the roots -/

section Erase

open Classical in
/-- **Whether a ray has a site colour.** -/
noncomputable def sited (t : Term signature) : Bool := decide (HasSelectedColour selectStable t)

/-- **A star with its rays of no site colour removed.** -/
noncomputable def starKeepSites (s : RawStar signature) : RawStar signature :=
  listStar ((List.ofFn s.2).filter sited)

/-- **A constellation with the rays of no site colour removed from each star**, every star kept. -/
noncomputable def keepSites (Φ : RawConstellation signature) : RawConstellation signature :=
  fun i => (Φ i).map starKeepSites

theorem keepSites_disjointUnion (Φ Ψ : RawConstellation signature) :
    keepSites (Φ.disjointUnion Ψ) = (keepSites Φ).disjointUnion (keepSites Ψ) := by
  funext k
  unfold keepSites RawConstellation.disjointUnion
  split <;> rfl

theorem listStar_keepSites (l : List (Term signature)) :
    starKeepSites (listStar l) = listStar (l.filter sited) := by
  unfold starKeepSites
  rw [show List.ofFn (listStar l).2 = l from List.ofFn_getElem]

theorem ofList_listStar_keepSites (l : List (Term signature)) :
    keepSites (RawConstellation.ofList [listStar l]) =
      RawConstellation.ofList [listStar (l.filter sited)] := by
  funext k
  unfold keepSites RawConstellation.ofList
  cases k with
  | zero => simp [listStar_keepSites]
  | succ k => simp

/-- **The leaf rays of the root star have site colours.** -/
theorem testRoot_filter (ϕ : Switching) (A : Formula) (w : SequentVertex) :
    (testRoot ϕ A w).filter sited = testRoot ϕ A w := by
  refine List.filter_eq_self.mpr fun t ht => ?_
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
  obtain ⟨π, -, -, -, -, -, hv⟩ := testRoot_ray ϕ A w k (List.getElem?_eq_some_iff.mpr ⟨hk, rfl⟩)
  rw [hv]
  unfold sited
  exact @decide_eq_true _ (Classical.propDecidable _) (hasSelectedColour_stableRay.mpr ⟨_, rfl⟩)

theorem testRest_keepSites (ϕ : Switching) : ∀ (A : Formula) (w : SequentVertex),
    keepSites (testRest ϕ A w) = testRest ϕ A w
  | .atom _, _ => funext fun _ => rfl
  | .negAtom _, _ => funext fun _ => rfl
  | .tensor a b, w => by
      simp only [testRest, keepSites_disjointUnion, testRest_keepSites ϕ a,
        testRest_keepSites ϕ b]
  | .par a b, w => by
      simp only [testRest]
      split <;> simp only [keepSites_disjointUnion, testRest_keepSites ϕ a,
        testRest_keepSites ϕ b, ofList_listStar_keepSites, testRoot_filter]

theorem rootedConclusionsTest_keepSites (ϕ : Switching) : ∀ L : List (Formula × Nat),
    keepSites (rootedConclusionsTest ϕ L) = conclusionsTest ϕ L
  | [] => funext fun _ => rfl
  | (C, k) :: L => by
      simp only [rootedConclusionsTest, conclusionsTest, rootedLocatedTest, locatedTest,
        keepSites_disjointUnion, ofList_listStar_keepSites, testRest_keepSites,
        rootedConclusionsTest_keepSites ϕ L, List.filter_append, testRoot_filter]
      have : (rootRay (k, [])).HasVar 0 → sited (rootRay (k, [])) = false := fun _ => by
        unfold sited
        exact @decide_eq_false _ (Classical.propDecidable _) (not_selected_vertexTerm _)
      simp [this (rootRay_oneVariable _).1]

/-- **Erasing the roots of the rooted test gives #307's located test**: removing from each star
the rays of no site colour, the roots `q_{(k, ε)}(X)`, gives `switchingTest Γ ϕ` exactly. -/
theorem rootedTest_keepSites (Γ : List Formula) (ϕ : Switching) :
    keepSites (rootedTest Γ ϕ) = switchingTest Γ ϕ :=
  rootedConclusionsTest_keepSites ϕ _

/-- **#307's located test is the pre-executed stable test with its roots erased** (#307's by-hand
steps 1–3): for an eligible structure and a switching `ϕ`, the stable test `stableTest? (switchingOf
ϕ)` executes, along the position-site colours, to a presentation of the rooted test (step 1, fusion,
is this execution; step 2, the leaf rays `−s_v(X)`, is the stable reading of the atoms' stars), and
removing the roots from the rooted test gives `switchingTest Γ ϕ` exactly (step 3). -/
theorem ProofStructure.switchingTest_of_execution {n : Nat} {p : ProofStructure n}
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (hwf : p.WellFormed = true) (hcut : p.cuts = []) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)
    (ϕ : Switching) :
    ∃ Φ', p.stableTest? (p.switchingOf ϕ) = some Φ' ∧
      (rayInjectiveExecutionRaw hMGU Φ' selectPosition).PresentationEquivalent (rootedTest Γ ϕ) ∧
        keepSites (rootedTest Γ ϕ) = switchingTest Γ ϕ := by
  obtain ⟨Φ', hΦ', he⟩ := ProofStructure.exists_stableTest_execution hMGU hwf hcut hty hΓ ϕ
  exact ⟨Φ', hΦ', he, rootedTest_keepSites Γ ϕ⟩

end Erase

end TranscendentalSyntax.MLL
