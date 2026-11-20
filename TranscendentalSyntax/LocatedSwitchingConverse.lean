import TranscendentalSyntax.DependencyContractionLift
import TranscendentalSyntax.LocatedSwitchingBridge

/-!
# `CorrectMIX` exactly when acyclic with every located switching test

The converse of #314's `LocatedSwitchingBridge`, in #58's C3 programme: for a well-formed,
well-typed, cut-free proof-structure with conclusions `Γ` and stable vehicle `V`, if the structure
is `ProofStructure.CorrectMIX` then `V ⊎ Test(⊢ Γ)^ϕ` is acyclic for every switching `ϕ`. With
#314's direction, `CorrectMIX` holds exactly when `V` is acyclic with every one of #307's located
switching tests. This module is a reconstruction (#58's evidence label 6), on the library's
dependency graphs at the stable sites (`stableLocations`, `selectStable`), with #307's located
tests. It characterises structural MLL+MIX correctness (acyclicity of every switching graph, not
connectedness) by the located tests. It is not soundness: that a correct structure's vehicle lies
in `⟦⊢ Γ⟧` (ES2022 Thm 6.7) is a different and harder statement, not claimed here.

**The source.** ES2022 Thm 6.11's proof (rendered page 56) goes from `Test(⊢ Γ)^ϕ ⊥ Φ` for every
`ϕ` to acyclicity by Cor 4.32; #314 proved that step for the located tests. The converse is not a
step of the source's proof: it says that the located tests reject nothing correct.

**The proof.** #314's contraction (`ProofStructure.stable_contraction`) of `stableTest? ⊎
stableVehicle?` into `V ⊎ Test(⊢ Γ)^ϕ`, read in the preserving direction
(`Contraction.dependencyAcyclic_of_lifts`, `DependencyContractionLift`), with its two hypotheses:
- **Every link lifts** (`ProofStructure.stable_lifts`). Every ray of the located test is a leaf's
  `−s_x(X)`, at the one place `seqStar` and `seqPos` give (`switchingTest_ref`,
  `switchingTest_ref_leafRay`, from `refAt_root_rest`), and every ray of `V` is `+s_x(X)` at an
  axiom's end; that atom's star in the stable test holds `−s_x(X)` (`stableVehicle_address`).
- **Each component is connected** (`ProofStructure.stable_connected`). Two leaves in one star of the
  located test lie below a common vertex of the switched syntax forest (`below_of_seqStar_eq`, by
  induction on the formulas, from the indexing of `testStar`). Climbing from an atom to that vertex
  follows position-site links of the stable test: a premise along a tensor, or along the par's
  kept side, sits in one star with its conclusion (`stableTest_edge`), and every live position has
  its ray `−ℓ_w(X)` somewhere (`stableTest_negPosition`). Every vertex of `⊢ Γ` names a live
  position (#216's `exists_name?_of_isVertex`), so every leaf of `Γ` is an atom of the structure;
  no further hypothesis on `Γ` is needed.
Then `CorrectMIX` gives no cycle in the switching graph of `switchingOf ϕ`, so acyclicity of the
library's test and vehicle (Lemma 4.28, `dependencyAcyclic_iff_not_hasCycle`), of the stable ones
(#294's `RayStable.dual_iff`), and, through the contraction, of `V ⊎ Test(⊢ Γ)^ϕ`.

**The results.**
- `ProofStructure.switchingTest_acyclic_of_correctMIX`: `CorrectMIX` gives acyclicity with every
  located test.
- `ProofStructure.correctMIX_iff_switchingTests`: `CorrectMIX` exactly when acyclic with every
  located test.
- `ProofStructure.correctMIX_iff_orthogonalLinearAt`: passing a test is linearity of the union, in
  #292's linear universe `𝒰_L` (the linear base: finite support, at most one partner for each ray,
  finitely many correct saturated classes; the counting-classes reading), on the library's
  ray-injective execution, which ES2022 Def 2.16 does not ask for. Given that `V` and each test lie
  in `𝒰_L` and each union has at most one partner for each ray (assumed, not proved here), the
  structure is `CorrectMIX` exactly when `V ⊎ Test(⊢ Γ)^ϕ` lies in `𝒰_L` for every `ϕ`. This is not
  membership of `V` in an interpretation.

**Instances.** #313 proves `etaStructure A` `CorrectMIX` for every `A`, so the converse applies to
its stable vehicle; that instance is not stated here. The calibration
(`LocatedSwitchingConverseExamples`) applies it to Example 6.10's correct linking, and the iff to
reject the wrong one.

**What is not claimed.** Soundness (Thm 6.7) and Thm 6.11 as printed; that the at-most-one-partner
part holds for `V ⊎ Test(⊢ Γ)^ϕ`, or that `V` and the tests lie in `𝒰_L` (all assumed in
`correctMIX_iff_orthogonalLinearAt`: acyclicity does not give at most one partner); MLL
(connectedness); typed completeness; the normalising bases, `⊥^1`, `⊥^R` and sets of entries. The
iff is about dependency graphs: contraction preserves and reflects acyclicity, with no execution
equivalence between `stableTest?` and the located test, and no statement about the source's
unrestricted orthogonality. So "the located tests recognise exactly `CorrectMIX`" means the
acyclicity test, for an already given eligible structure; it is not membership of `⟦⊢ Γ⟧`, whose
orthogonal holds far more tests than the switching tests.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

set_option hygiene false in
/-- Split every `if` in `h`, `h₀` and the goal, then close by `omega`. -/
local macro "ite_omega" : tactic =>
  `(tactic| ((repeat' (first | (split at h) | (split at h₀) | split)) <;> omega))

/-! ## Below a vertex in the switched syntax forest -/

section Below

/-- **An edge of the switched syntax forest** from the vertex `z` to its premise on the side `d`:
`z` is a tensor, or a par whose switching keeps `d`. -/
def SwitchedEdge (Γ : List Formula) (ϕ : Switching) (z : SequentVertex) (d : Branch) : Prop :=
  (∃ a b, IsVertex Γ z (.tensor a b)) ∨ ((∃ a b, IsVertex Γ z (.par a b)) ∧ d = kept ϕ z)

/-- **`x` lies below `z` in the switched syntax forest**: going down from `x` to `z` along its
edges. -/
inductive SwitchedBelow (Γ : List Formula) (ϕ : Switching) : SequentVertex → SequentVertex → Prop
  | refl (x : SequentVertex) : SwitchedBelow Γ ϕ x x
  | up {x z : SequentVertex} (d : Branch) (h : SwitchedBelow Γ ϕ x (z.1, z.2 ++ [d]))
      (he : SwitchedEdge Γ ϕ z d) : SwitchedBelow Γ ϕ x z

theorem isVertex_child {Γ : List Formula} {w : SequentVertex} {A B : Formula} (h : IsVertex Γ w A)
    {d : Branch} (hd : A.premise d = some B) : IsVertex Γ (child w d) B := by
  obtain ⟨C, hC, hat⟩ := h
  refine ⟨C, hC, ?_⟩
  show C.at? (w.2 ++ [d]) = some B
  rw [Formula.at?_append, hat, Option.bind_some, Formula.at?_singleton, hd]

theorem isVertex_functional {Γ : List Formula} {w : SequentVertex} {A B : Formula}
    (h : IsVertex Γ w A) (h' : IsVertex Γ w B) : A = B := by
  obtain ⟨C, hC, hat⟩ := h
  obtain ⟨C', hC', hat'⟩ := h'
  rw [hC] at hC'
  cases hC'
  rw [hat] at hat'
  exact Option.some.inj hat'

/-- **The star index of a vertex in the located test is `0` or odd.** -/
theorem testStar_parity (ϕ : Switching) (A : Formula) (w : SequentVertex) (π : List Branch) :
    testStar ϕ A w π = 0 ∨ testStar ϕ A w π % 2 = 1 := by
  cases π with
  | nil => exact .inl (testStar_nil ϕ A w)
  | cons b π =>
      cases A <;> cases b <;> simp only [testStar] <;>
        first | exact .inl trivial | ((repeat' split) <;> omega)

variable {Γ : List Formula} {ϕ : Switching}

/-- **A vertex in the root star lies below the root.** -/
theorem below_of_testStar_zero : ∀ (π : List Branch) (A : Formula) (w : SequentVertex)
    {C : Formula}, IsVertex Γ w A → A.at? π = some C → testStar ϕ A w π = 0 →
      SwitchedBelow Γ ϕ (w.1, w.2 ++ π) w
  | [], _, w, _, _, _, _ => by
      rw [List.append_nil]
      exact .refl _
  | b :: π, A, w, C, hw, hA, h₀ => by
      cases A with
      | atom => cases hA
      | negAtom => cases hA
      | tensor a a' =>
          cases b with
          | left =>
              have h : testStar ϕ a (child w .left) π = 0 := by
                simp only [testStar] at h₀
                split at h₀
                · assumption
                · omega
              have ih := below_of_testStar_zero π a (child w .left)
                (isVertex_child hw (B := a) rfl) hA h
              rw [child_append] at ih
              exact .up .left ih (.inl ⟨a, a', hw⟩)
          | right =>
              have h : testStar ϕ a' (child w .right) π = 0 := by
                simp only [testStar] at h₀
                split at h₀
                · assumption
                · omega
              have ih := below_of_testStar_zero π a' (child w .right)
                (isVertex_child hw (B := a') rfl) hA h
              rw [child_append] at ih
              exact .up .right ih (.inl ⟨a, a', hw⟩)
      | par a a' =>
          cases b with
          | left =>
              by_cases hϕ : ϕ w = true
              · simp only [testStar, hϕ, ↓reduceIte] at h₀
                omega
              · have h : testStar ϕ a (child w .left) π = 0 := by
                  simp only [testStar, hϕ, Bool.false_eq_true, ↓reduceIte] at h₀
                  split at h₀
                  · assumption
                  · omega
                have ih := below_of_testStar_zero π a (child w .left)
                  (isVertex_child hw (B := a) rfl) hA h
                rw [child_append] at ih
                exact .up .left ih (.inr ⟨⟨a, a', hw⟩, by simp [kept, hϕ]⟩)
          | right =>
              by_cases hϕ : ϕ w = true
              · have h : testStar ϕ a' (child w .right) π = 0 := by
                  simp only [testStar, hϕ, ↓reduceIte] at h₀
                  split at h₀
                  · assumption
                  · omega
                have ih := below_of_testStar_zero π a' (child w .right)
                  (isVertex_child hw (B := a') rfl) hA h
                rw [child_append] at ih
                exact .up .right ih (.inr ⟨⟨a, a', hw⟩, by simp [kept, hϕ]⟩)
              · simp only [testStar, hϕ, Bool.false_eq_true, ↓reduceIte] at h₀
                omega

/-- **Two vertices in one star of the located test lie below a common vertex** of the switched
syntax forest. -/
theorem below_of_testStar_eq : ∀ (π₁ π₂ : List Branch) (A : Formula) (w : SequentVertex)
    {C₁ C₂ : Formula}, IsVertex Γ w A → A.at? π₁ = some C₁ → A.at? π₂ = some C₂ →
      testStar ϕ A w π₁ = testStar ϕ A w π₂ →
        ∃ z, SwitchedBelow Γ ϕ (w.1, w.2 ++ π₁) z ∧ SwitchedBelow Γ ϕ (w.1, w.2 ++ π₂) z
  | π₁, π₂, A, w, C₁, C₂, hw, h₁, h₂, h => by
      by_cases h₀ : testStar ϕ A w π₁ = 0
      · exact ⟨w, below_of_testStar_zero π₁ A w hw h₁ h₀,
          below_of_testStar_zero π₂ A w hw h₂ (h ▸ h₀)⟩
      cases π₁ with
      | nil => exact absurd (testStar_nil ϕ A w) h₀
      | cons b ρ₁ =>
      cases π₂ with
      | nil => exact absurd (h.trans (testStar_nil ϕ A w)) h₀
      | cons b' ρ₂ =>
      cases A with
      | atom => cases h₁
      | negAtom => cases h₁
      | tensor a a' =>
          have p₁ := testStar_parity ϕ a (child w .left) ρ₁
          have p₂ := testStar_parity ϕ a (child w .left) ρ₂
          have p₃ := testStar_parity ϕ a' (child w .right) ρ₁
          have p₄ := testStar_parity ϕ a' (child w .right) ρ₂
          cases b <;> cases b'
          · have e : testStar ϕ a (child w .left) ρ₁ = testStar ϕ a (child w .left) ρ₂ := by
              simp only [testStar] at h h₀
              ite_omega
            obtain ⟨z, hz₁, hz₂⟩ := below_of_testStar_eq ρ₁ ρ₂ a (child w .left)
              (isVertex_child hw (B := a) rfl) h₁ h₂ e
            rw [child_append] at hz₁ hz₂
            exact ⟨z, hz₁, hz₂⟩
          · exfalso
            simp only [testStar] at h h₀
            ite_omega
          · exfalso
            simp only [testStar] at h h₀
            ite_omega
          · have e : testStar ϕ a' (child w .right) ρ₁ = testStar ϕ a' (child w .right) ρ₂ := by
              simp only [testStar] at h h₀
              ite_omega
            obtain ⟨z, hz₁, hz₂⟩ := below_of_testStar_eq ρ₁ ρ₂ a' (child w .right)
              (isVertex_child hw (B := a') rfl) h₁ h₂ e
            rw [child_append] at hz₁ hz₂
            exact ⟨z, hz₁, hz₂⟩
      | par a a' =>
          have p₁ := testStar_parity ϕ a (child w .left) ρ₁
          have p₂ := testStar_parity ϕ a (child w .left) ρ₂
          have p₃ := testStar_parity ϕ a' (child w .right) ρ₁
          have p₄ := testStar_parity ϕ a' (child w .right) ρ₂
          cases b <;> cases b'
          · have e : testStar ϕ a (child w .left) ρ₁ = testStar ϕ a (child w .left) ρ₂ := by
              simp only [testStar] at h h₀
              ite_omega
            obtain ⟨z, hz₁, hz₂⟩ := below_of_testStar_eq ρ₁ ρ₂ a (child w .left)
              (isVertex_child hw (B := a) rfl) h₁ h₂ e
            rw [child_append] at hz₁ hz₂
            exact ⟨z, hz₁, hz₂⟩
          · exfalso
            simp only [testStar] at h h₀
            ite_omega
          · exfalso
            simp only [testStar] at h h₀
            ite_omega
          · have e : testStar ϕ a' (child w .right) ρ₁ = testStar ϕ a' (child w .right) ρ₂ := by
              simp only [testStar] at h h₀
              ite_omega
            obtain ⟨z, hz₁, hz₂⟩ := below_of_testStar_eq ρ₁ ρ₂ a' (child w .right)
              (isVertex_child hw (B := a') rfl) h₁ h₂ e
            rw [child_append] at hz₁ hz₂
            exact ⟨z, hz₁, hz₂⟩

/-- **Two vertices of `⊢ Γ` in one star of `Test(⊢ Γ)^ϕ` lie below a common vertex**, through the
list of conclusions from the `m`-th. -/
theorem below_of_seqStar_eq_from (Γ₀ : List Formula) : ∀ (Γ : List Formula) (m : Nat),
    (∀ j B, Γ[j]? = some B → IsVertex Γ₀ (m + j, []) B) →
    ∀ (x y : SequentVertex) {B C B' C' : Formula}, m ≤ x.1 → Γ[x.1 - m]? = some B →
      B.at? x.2 = some C → m ≤ y.1 → Γ[y.1 - m]? = some B' → B'.at? y.2 = some C' →
      seqStar ϕ (LocatedBasis.indexed Γ m) x = seqStar ϕ (LocatedBasis.indexed Γ m) y →
        ∃ z, SwitchedBelow Γ₀ ϕ x z ∧ SwitchedBelow Γ₀ ϕ y z
  | [], _, _, _, _, _, _, _, _, _, hB, _, _, _, _, _ => by simp at hB
  | D :: Γ, m, hΓ, x, y, B, C, B', C', hx, hB, hC, hy, hB', hC', h => by
      simp only [LocatedBasis.indexed, seqStar] at h
      by_cases hxm : x.1 = m <;> by_cases hym : y.1 = m
      · simp only [hxm, hym, ↓reduceIte] at h
        have e₁ : x.1 - m = 0 := by omega
        have e₂ : y.1 - m = 0 := by omega
        rw [e₁, List.getElem?_cons_zero, Option.some.injEq] at hB
        rw [e₂, List.getElem?_cons_zero, Option.some.injEq] at hB'
        subst hB hB'
        have hD : IsVertex Γ₀ (m, []) D := by simpa using hΓ 0 D rfl
        obtain ⟨z, hz₁, hz₂⟩ := below_of_testStar_eq (ϕ := ϕ) x.2 y.2 D (m, []) hD hC hC' (by omega)
        have ex : x = ((m, ([] : List Branch)).1, [] ++ x.2) := Prod.ext hxm rfl
        have ey : y = ((m, ([] : List Branch)).1, [] ++ y.2) := Prod.ext hym rfl
        rw [← ex] at hz₁
        rw [← ey] at hz₂
        exact ⟨z, hz₁, hz₂⟩
      · simp only [hxm, hym, ↓reduceIte] at h
        omega
      · simp only [hxm, hym, ↓reduceIte] at h
        omega
      · simp only [hxm, hym, ↓reduceIte] at h
        have e₁ : x.1 - m = (x.1 - (m + 1)) + 1 := by omega
        have e₂ : y.1 - m = (y.1 - (m + 1)) + 1 := by omega
        rw [e₁, List.getElem?_cons_succ] at hB
        rw [e₂, List.getElem?_cons_succ] at hB'
        exact below_of_seqStar_eq_from Γ₀ Γ (m + 1)
          (fun j B hj => by
            have := hΓ (j + 1) B (by rw [List.getElem?_cons_succ]; exact hj)
            rwa [show m + (j + 1) = m + 1 + j by omega] at this)
          x y (by omega) hB hC (by omega) hB' hC' (by omega)

/-- **Two vertices of `⊢ Γ` in one star of `Test(⊢ Γ)^ϕ` lie below a common vertex** of the
switched syntax forest. -/
theorem below_of_seqStar_eq {x y : SequentVertex} {C C' : Formula} (hx : IsVertex Γ x C)
    (hy : IsVertex Γ y C')
    (h : seqStar ϕ (LocatedBasis.indexed Γ 0) x = seqStar ϕ (LocatedBasis.indexed Γ 0) y) :
    ∃ z, SwitchedBelow Γ ϕ x z ∧ SwitchedBelow Γ ϕ y z := by
  obtain ⟨B, hB, hC⟩ := hx
  obtain ⟨B', hB', hC'⟩ := hy
  exact below_of_seqStar_eq_from Γ Γ 0 (fun j B hj => ⟨B, by simpa using hj, by simp⟩) x y
    (Nat.zero_le _) (by simpa using hB) hC (Nat.zero_le _) (by simpa using hB') hC' h

end Below

/-! ## Every ray of the located test is a leaf's -/

section Refs

/-- **The ray `u` is the leaf ray of a leaf `π` of `A` at `w`**, at the star `r` and position `q`
that `testStar` and `testPos` give. -/
def RefAt (ϕ : Switching) (A : Formula) (w : SequentVertex) (r q : Nat) (u : Term signature) :
    Prop :=
  ∃ π C, A.at? π = some C ∧ C.IsAtomic = true ∧ u = leafRay (w.1, w.2 ++ π) ∧
    testStar ϕ A w π = r ∧ testPos ϕ A w π = q

theorem refAt_of_root_rest (ϕ : Switching) (A : Formula) (w : SequentVertex)
    (hroot : ∀ q u, (testRoot ϕ A w)[q]? = some u → RefAt ϕ A w 0 q u)
    (hrest : ∀ r q u, (testRest ϕ A w).rayRef r q = some u → RefAt ϕ A w (2 * r + 1) q u)
    (r q : Nat) (u : Term signature) (h : (locatedTest ϕ A w).rayRef r q = some u) :
    RefAt ϕ A w r q u := by
  unfold locatedTest at h
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hr : r % 2 = 0
  · simp only [hr, ↓reduceIte, rayRef_ofList_listStar] at h
    by_cases hr' : r / 2 = 0
    · simp only [hr', ↓reduceIte] at h
      have := hroot q u h
      rwa [show r = 0 by omega]
    · simp [hr'] at h
  · simp only [hr, ↓reduceIte] at h
    have := hrest _ q u h
    rwa [show 2 * (r / 2) + 1 = r by omega] at this

/-- **Every ray of the root star and of the other stars of the located test** is a leaf's ray, at
the place `testStar` and `testPos` give. -/
theorem refAt_root_rest (ϕ : Switching) : ∀ (A : Formula) (w : SequentVertex),
    (∀ q u, (testRoot ϕ A w)[q]? = some u → RefAt ϕ A w 0 q u) ∧
      (∀ r q u, (testRest ϕ A w).rayRef r q = some u → RefAt ϕ A w (2 * r + 1) q u)
  | .atom _, w => by
      refine ⟨fun q u h => ?_, fun r q u h => by simp [testRest, rayRef_empty] at h⟩
      simp only [testRoot] at h
      obtain ⟨rfl, rfl⟩ : q = 0 ∧ leafRay w = u := by
        cases q with
        | zero => exact ⟨rfl, Option.some.inj h⟩
        | succ q => simp at h
      exact ⟨[], _, rfl, rfl, by simp, testStar_nil ϕ _ w, rfl⟩
  | .negAtom _, w => by
      refine ⟨fun q u h => ?_, fun r q u h => by simp [testRest, rayRef_empty] at h⟩
      simp only [testRoot] at h
      obtain ⟨rfl, rfl⟩ : q = 0 ∧ leafRay w = u := by
        cases q with
        | zero => exact ⟨rfl, Option.some.inj h⟩
        | succ q => simp at h
      exact ⟨[], _, rfl, rfl, by simp, testStar_nil ϕ _ w, rfl⟩
  | .tensor a b, w => by
      obtain ⟨ra, sa⟩ := refAt_root_rest ϕ a (child w .left)
      obtain ⟨rb, sb⟩ := refAt_root_rest ϕ b (child w .right)
      refine ⟨fun q u h => ?_, fun r q u h => ?_⟩
      · simp only [testRoot] at h
        by_cases hq : q < (testRoot ϕ a (child w .left)).length
        · rw [List.getElem?_append_left hq] at h
          obtain ⟨π, C, hπ, hC, rfl, h₁, h₂⟩ := ra q u h
          refine ⟨.left :: π, C, hπ, hC, by rw [← child_append], by simp [testStar, h₁], h₂⟩
        · rw [List.getElem?_append_right (by omega)] at h
          obtain ⟨π, C, hπ, hC, rfl, h₁, h₂⟩ := rb _ u h
          refine ⟨.right :: π, C, hπ, hC, by rw [← child_append], by simp [testStar, h₁], ?_⟩
          simp only [testPos, h₁, ↓reduceIte]
          omega
      · simp only [testRest] at h
        rw [RawConstellation.rayRef_disjointUnion] at h
        by_cases hr : r % 2 = 0
        · simp only [hr, ↓reduceIte] at h
          obtain ⟨π, C, hπ, hC, rfl, h₁, h₂⟩ := sa _ q u h
          refine ⟨.left :: π, C, hπ, hC, by rw [← child_append], ?_, h₂⟩
          simp only [testStar, h₁]
          (repeat' split) <;> omega
        · simp only [hr, ↓reduceIte] at h
          obtain ⟨π, C, hπ, hC, rfl, h₁, h₂⟩ := sb _ q u h
          refine ⟨.right :: π, C, hπ, hC, by rw [← child_append], ?_, ?_⟩
          · simp only [testStar, h₁]
            (repeat' split) <;> omega
          · simp only [testPos, h₁, show 2 * (r / 2) + 1 ≠ 0 by omega, ↓reduceIte]
            exact h₂
  | .par a b, w => by
      obtain ⟨ra, sa⟩ := refAt_root_rest ϕ a (child w .left)
      obtain ⟨rb, sb⟩ := refAt_root_rest ϕ b (child w .right)
      have la := refAt_of_root_rest ϕ a (child w .left) ra sa
      have lb := refAt_of_root_rest ϕ b (child w .right) rb sb
      refine ⟨fun q u h => ?_, fun r q u h => ?_⟩
      · simp only [testRoot] at h
        by_cases hϕ : ϕ w = true
        · simp only [hϕ, ↓reduceIte] at h
          obtain ⟨π, C, hπ, hC, rfl, h₁, h₂⟩ := rb q u h
          exact ⟨.right :: π, C, hπ, hC, by rw [← child_append], by simp [testStar, hϕ, h₁],
            by simp [testPos, h₂]⟩
        · simp only [hϕ, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨π, C, hπ, hC, rfl, h₁, h₂⟩ := ra q u h
          exact ⟨.left :: π, C, hπ, hC, by rw [← child_append], by simp [testStar, hϕ, h₁],
            by simp [testPos, h₂]⟩
      · simp only [testRest] at h
        by_cases hϕ : ϕ w = true
        · simp only [hϕ, ↓reduceIte] at h
          rw [RawConstellation.rayRef_disjointUnion] at h
          by_cases hr : r % 2 = 0
          · simp only [hr, ↓reduceIte] at h
            obtain ⟨π, C, hπ, hC, rfl, h₁, h₂⟩ := la _ q u h
            refine ⟨.left :: π, C, hπ, hC, by rw [← child_append], ?_, by simp [testPos, h₂]⟩
            simp only [testStar, hϕ, h₁, ↓reduceIte]
            omega
          · simp only [hr, ↓reduceIte] at h
            obtain ⟨π, C, hπ, hC, rfl, h₁, h₂⟩ := sb _ q u h
            refine ⟨.right :: π, C, hπ, hC, by rw [← child_append], ?_, by simp [testPos, h₂]⟩
            simp only [testStar, hϕ, h₁, ↓reduceIte]
            (repeat' split) <;> omega
        · simp only [hϕ, Bool.false_eq_true, ↓reduceIte] at h
          rw [RawConstellation.rayRef_disjointUnion] at h
          by_cases hr : r % 2 = 0
          · simp only [hr, ↓reduceIte] at h
            obtain ⟨π, C, hπ, hC, rfl, h₁, h₂⟩ := sa _ q u h
            refine ⟨.left :: π, C, hπ, hC, by rw [← child_append], ?_, by simp [testPos, h₂]⟩
            simp only [testStar, hϕ, h₁, Bool.false_eq_true, ↓reduceIte]
            (repeat' split) <;> omega
          · simp only [hr, ↓reduceIte] at h
            obtain ⟨π, C, hπ, hC, rfl, h₁, h₂⟩ := lb _ q u h
            refine ⟨.right :: π, C, hπ, hC, by rw [← child_append], ?_, by simp [testPos, h₂]⟩
            simp only [testStar, hϕ, h₁, Bool.false_eq_true, ↓reduceIte]
            omega

/-- **Every ray of the located test of a list of conclusions** is a leaf's ray, at the place
`seqStar` and `seqPos` give. -/
theorem conclusionsTest_ref (ϕ : Switching) : ∀ (Γ : List Formula) (m r q : Nat)
    (u : Term signature),
    (conclusionsTest ϕ (LocatedBasis.indexed Γ m)).rayRef r q = some u →
      ∃ (x : SequentVertex) (B C : Formula), m ≤ x.1 ∧ Γ[x.1 - m]? = some B ∧
        B.at? x.2 = some C ∧ C.IsAtomic = true ∧ u = leafRay x ∧
          seqStar ϕ (LocatedBasis.indexed Γ m) x = r ∧ seqPos ϕ (LocatedBasis.indexed Γ m) x = q
  | [], _, _, _, _, h => by simp [LocatedBasis.indexed, conclusionsTest, rayRef_empty] at h
  | D :: Γ, m, r, q, u, h => by
      simp only [LocatedBasis.indexed, conclusionsTest] at h
      rw [RawConstellation.rayRef_disjointUnion] at h
      by_cases hr : r % 2 = 0
      · simp only [hr, ↓reduceIte] at h
        obtain ⟨ra, sa⟩ := refAt_root_rest ϕ D (m, [])
        obtain ⟨π, C, hπ, hC, rfl, h₁, h₂⟩ := refAt_of_root_rest ϕ D (m, []) ra sa _ q u h
        refine ⟨(m, π), D, C, Nat.le_refl _, by simp, hπ, hC, by simp, ?_, ?_⟩
        · simp only [LocatedBasis.indexed, seqStar, ↓reduceIte, h₁]
          omega
        · simp only [LocatedBasis.indexed, seqPos, ↓reduceIte, h₂]
      · simp only [hr, ↓reduceIte] at h
        obtain ⟨x, B, C, hx, hB, hC, hCa, rfl, h₁, h₂⟩ := conclusionsTest_ref ϕ Γ (m + 1) _ q u h
        have hxm : x.1 ≠ m := by omega
        refine ⟨x, B, C, by omega, ?_, hC, hCa, rfl, ?_, ?_⟩
        · rw [show x.1 - m = (x.1 - (m + 1)) + 1 by omega, List.getElem?_cons_succ]
          exact hB
        · simp only [LocatedBasis.indexed, seqStar, hxm, ↓reduceIte, h₁]
          omega
        · simp only [LocatedBasis.indexed, seqPos, hxm, ↓reduceIte, h₂]

/-- **Every ray of `Test(⊢ Γ)^ϕ` is a leaf's ray**, at the place `seqStar` and `seqPos` give. -/
theorem switchingTest_ref (ϕ : Switching) {Γ : List Formula} {r q : Nat} {u : Term signature}
    (h : (switchingTest Γ ϕ).rayRef r q = some u) :
    ∃ x, IsLeaf Γ x ∧ u = leafRay x ∧ seqStar ϕ (LocatedBasis.indexed Γ 0) x = r ∧
      seqPos ϕ (LocatedBasis.indexed Γ 0) x = q := by
  obtain ⟨x, B, C, -, hB, hC, hCa, rfl, h₁, h₂⟩ := conclusionsTest_ref ϕ Γ 0 r q u h
  exact ⟨x, ⟨C, ⟨B, by simpa using hB, hC⟩, hCa⟩, rfl, h₁, h₂⟩

/-- **A leaf's ray is at one place of `Test(⊢ Γ)^ϕ`**, the one `seqStar` and `seqPos` give. -/
theorem switchingTest_ref_leafRay (ϕ : Switching) {Γ : List Formula} {r q : Nat}
    {x : SequentVertex} (h : (switchingTest Γ ϕ).rayRef r q = some (leafRay x)) :
    r = seqStar ϕ (LocatedBasis.indexed Γ 0) x ∧ q = seqPos ϕ (LocatedBasis.indexed Γ 0) x := by
  obtain ⟨y, -, hy, h₁, h₂⟩ := switchingTest_ref ϕ h
  have e := (stableRay_inj hy).2
  cases e
  exact ⟨h₁.symm, h₂.symm⟩

end Refs

/-! ## Where the stable test holds its rays -/

theorem mem_zip_map_self {α β : Type} (g : α → β) :
    ∀ {l : List α} {x : α}, x ∈ l → (x, g x) ∈ l.zip (l.map g)
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, x, h => by
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
      rcases List.mem_cons.mp h with rfl | h
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (mem_zip_map_self g h)

theorem stableRay_ne_vertexTerm {b : Bool} {ℓ : StableSite} {w : SequentVertex} :
    stableRay b ℓ ≠ vertexTerm w X := fun h =>
  not_selected_vertexTerm w (h ▸ hasSelectedColour_stableRay.mpr ⟨ℓ, rfl⟩)

theorem rayRef_of_eq {R : RawConstellation signature} {i : Nat} {s : RawStar signature}
    (hs : R i = some s) (k : Fin s.1) : R.rayRef i k.val = some (s.2 k) := by
  simp [RawConstellation.rayRef, hs, k.isLt]

theorem binaryStar_rayRef {R : RawConstellation signature} {i : Nat} {t u : Term signature}
    (hs : R i = some (binaryStar t u)) : R.rayRef i 0 = some t ∧ R.rayRef i 1 = some u :=
  ⟨rayRef_of_eq hs (⟨0, by decide⟩ : Fin 2), rayRef_of_eq hs (⟨1, by decide⟩ : Fin 2)⟩

namespace ProofStructure

variable {n : Nat} {p : ProofStructure n}

section Places

variable (hwf : p.WellFormed = true) (hcut : p.cuts = []) {label : Fin n → Formula}
  (hty : p.WellTyped label = true) {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)
  (ϕ : Switching) {Φ' : RawConstellation signature}
  (hΦ' : p.stableTest? (p.switchingOf ϕ) = some Φ')

include hΦ' in
/-- **Every star the stable test is built from is at some index.** -/
theorem stableTest_index {s : RawStar signature}
    (hs : (∃ u ∈ p.axiomEnds, p.stableAtomStar? u = some s) ∨ (∃ l ∈ p.tensors,
      s = p.stableTensorStar l) ∨ (∃ l ∈ p.pars, s ∈ p.stableParStars l
        (ϕ (p.nameOf l.principal))) ∨ ∃ c ∈ p.conclusions, s = p.stableConclusionStar c) :
    ∃ i, Φ' i = some s := by
  unfold stableTest? at hΦ'
  simp only [switchingOf_length, ↓reduceIte] at hΦ'
  cases hm : p.axiomEnds.mapM p.stableAtomStar? with
  | none => rw [hm] at hΦ'; cases hΦ'
  | some atoms =>
  rw [hm] at hΦ'
  simp only [Option.map_some, Option.some.injEq] at hΦ'
  subst hΦ'
  suffices hmem : s ∈ atoms ++ p.tensors.map p.stableTensorStar ++
      (p.pars.zip (p.switchingOf ϕ)).flatMap (fun lc => p.stableParStars lc.1 lc.2) ++
      p.conclusions.map p.stableConclusionStar by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
    exact ⟨i, hi⟩
  simp only [List.mem_append, List.mem_map, List.mem_flatMap]
  rcases hs with ⟨u, hu, hs⟩ | ⟨l, hl, rfl⟩ | ⟨l, hl, hs⟩ | ⟨c, hc, rfl⟩
  · exact .inl (.inl (.inl (List.mem_mapM_of_mem hm hu hs)))
  · exact .inl (.inl (.inr ⟨l, hl, rfl⟩))
  · exact .inl (.inr ⟨(l, ϕ (p.nameOf l.principal)), mem_zip_map_self _ hl, hs⟩)
  · exact .inr ⟨c, hc, rfl⟩

include hwf hΦ' in
/-- **The address ray `−s_x(X)` of the stable test is in an atom's star**, whose other ray is
`+ℓ_x(X)`, at the position site of the atom, named `x`. -/
theorem stableTest_address {i k : Nat} {x : SequentVertex}
    (h : Φ'.rayRef i k = some (stableRay false (.address x))) :
    Φ'.rayRef i 1 = some (stableRay true (.position x)) ∧ ∃ u ∈ p.live, p.nameOf u = x := by
  obtain ⟨s, hs, k', -, hk'⟩ := rayRef_some h
  have hs₀ := hs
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
  rcases hmem with ((hs | ⟨l, -, rfl⟩) | ⟨⟨l, ch⟩, -, hs⟩) | ⟨v, -, rfl⟩
  · obtain ⟨u, hu, hv⟩ := List.mem_of_mapM_some hm hs
    unfold stableAtomStar? at hv
    cases ha : p.address? u with
    | none => rw [ha] at hv; cases hv
    | some cπ =>
    obtain ⟨c, π⟩ := cπ
    rw [ha] at hv
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hv
    subst hv
    have hname := nameOf_eq (name?_of_address ha)
    revert hk'
    show (if k'.val = 0 then _ else _) = _ → _
    split
    · intro hk'
      have e := (stableRay_inj hk').2
      simp only [addressSiteOf, StableSite.address.injEq] at e
      subst e
      refine ⟨?_, u, live_of_address hwf ha, hname⟩
      rw [(binaryStar_rayRef hs₀).2, positionSite, hname]
    · intro hk'
      cases (stableRay_inj hk').1
  · revert hk'
    show (if k'.val = 0 then _ else if k'.val = 1 then _ else _) = _ → _
    split
    · intro hk'; cases (stableRay_inj hk').2
    · split
      · intro hk'; cases (stableRay_inj hk').2
      · intro hk'; cases (stableRay_inj hk').1
  · unfold stableParStars at hs
    cases ch <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hs <;> rcases hs with rfl | rfl <;> revert hk' <;>
      first
      | (show stableRay _ _ = _ → _; intro hk'; cases (stableRay_inj hk').2)
      | (show (if k'.val = 0 then _ else _) = _ → _
         split
         · intro hk'; cases (stableRay_inj hk').2
         · intro hk'; cases (stableRay_inj hk').2)
  · revert hk'
    show (if k'.val = 0 then _ else _) = _ → _
    split
    · intro hk'; cases (stableRay_inj hk').2
    · intro hk'; exact absurd hk'.symm stableRay_ne_vertexTerm

include hwf hcut hty hΓ hΦ' in
/-- **A step down the switched syntax forest is a star of the stable test**: if the live
position `w` is named by the premise `d` of `z`, along an edge of the switched forest, one star
holds `−ℓ_w(X)` and `+ℓ_z(X)`, at the site of a live position named `z`. -/
theorem stableTest_edge {w : Fin n} (hw : w ∈ p.live) {z : SequentVertex} {d : Branch}
    (hname : p.nameOf w = (z.1, z.2 ++ [d])) (he : SwitchedEdge Γ ϕ z d) :
    ∃ i k₁ k₂, Φ'.rayRef i k₁ = some (stableRay false (.position (z.1, z.2 ++ [d]))) ∧
      Φ'.rayRef i k₂ = some (stableRay true (.position z)) ∧ ∃ w' ∈ p.live, p.nameOf w' = z := by
  have hlinks := ((wellFormed_iff p).mp hwf).2.2.1
  cases hpar : p.parent? w with
  | none =>
      have hc := mem_conclusions_of_root hcut hw hpar
      have := nameOf_eq (name?_conclusion hc)
      rw [hname] at this
      have := congrArg (fun x => x.2.length) this
      simp at this
  | some wb =>
  obtain ⟨w₀, b⟩ := wb
  obtain ⟨l, hl, hw₀, hlb⟩ := parent?_eq_some hpar
  have hprem := nameOf_premise hwf hcut hty hΓ hl b
  rw [hlb, hname] at hprem
  obtain ⟨e₁, e₂⟩ : z.1 = (p.nameOf l.principal).1 ∧
      z.2 ++ [d] = (p.nameOf l.principal).2 ++ [b] := Prod.mk.inj hprem
  obtain ⟨e₄, e₃⟩ := List.append_inj' e₂ rfl
  cases e₃
  have hz : p.nameOf l.principal = z := Prod.ext e₁.symm e₄.symm
  have hlive := (hlinks l hl).1
  suffices h : ∃ i k₁ k₂, Φ'.rayRef i k₁ = some (stableRay false (.position (z.1, z.2 ++ [d]))) ∧
      Φ'.rayRef i k₂ = some (stableRay true (.position z)) by
    obtain ⟨i, k₁, k₂, h₁, h₂⟩ := h
    exact ⟨i, k₁, k₂, h₁, h₂, l.principal, hlive, hz⟩
  have hsite : ∀ v, p.positionSite v = .position (p.nameOf v) := fun _ => rfl
  rcases List.mem_append.mp hl with hlt | hlp
  · obtain ⟨i, hi⟩ := stableTest_index ϕ hΦ' (.inr (.inl ⟨l, hlt, rfl⟩))
    have hn : p.nameOf (l.premise d) = (z.1, z.2 ++ [d]) := hlb ▸ hname
    refine ⟨i, if d = .left then 0 else 1, 2, ?_, ?_⟩
    · cases d
      · have := rayRef_of_eq hi (⟨0, by decide⟩ : Fin 3)
        simp only [stableTensorStar, ternaryStar] at this
        simp only [BinaryLink.premise] at hn
        simpa [hsite, hn] using this
      · have := rayRef_of_eq hi (⟨1, by decide⟩ : Fin 3)
        simp only [stableTensorStar, ternaryStar] at this
        simp only [BinaryLink.premise] at hn
        simpa [hsite, hn] using this
    · have := rayRef_of_eq hi (⟨2, by decide⟩ : Fin 3)
      simp only [stableTensorStar, ternaryStar] at this
      simpa [hsite, hz] using this
  · have hlab : label l.principal = .par (label l.left) (label l.right) := by
      simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty
      exact hty.1.2 l hlp
    have hvx := nameOf_isVertex hwf hcut hty hΓ hlive
    rw [hlab, hz] at hvx
    have hd : d = kept ϕ z := by
      rcases he with ⟨a, a', ht⟩ | ⟨-, hd⟩
      · cases isVertex_functional hvx ht
      · exact hd
    have hmem : binaryStar (stableRay false (p.positionSite (l.premise d)))
        (stableRay true (p.positionSite l.principal)) ∈
          p.stableParStars l (ϕ (p.nameOf l.principal)) := by
      rw [hz, hd]
      unfold stableParStars kept
      cases ϕ z <;> simp [BinaryLink.premise]
    obtain ⟨i, hi⟩ := stableTest_index ϕ hΦ' (.inr (.inr (.inl ⟨l, hlp, hmem⟩)))
    obtain ⟨h₀, h₁⟩ := binaryStar_rayRef hi
    refine ⟨i, 0, 1, ?_, ?_⟩
    · rw [h₀, hsite, hlb, hname]
    · rw [h₁, hsite, hz]

include hcut hΦ' in
/-- **Every live position's ray `−ℓ_w(X)` is in the stable test.** -/
theorem stableTest_negPosition {w : Fin n} (hw : w ∈ p.live) :
    ∃ i k, Φ'.rayRef i k = some (stableRay false (.position (p.nameOf w))) := by
  have hsite : ∀ v, p.positionSite v = .position (p.nameOf v) := fun _ => rfl
  cases hpar : p.parent? w with
  | none =>
      have hc := mem_conclusions_of_root hcut hw hpar
      obtain ⟨i, hi⟩ := stableTest_index ϕ hΦ' (.inr (.inr (.inr ⟨w, hc, rfl⟩)))
      exact ⟨i, 0, by rw [(binaryStar_rayRef hi).1, hsite]⟩
  | some wb =>
  obtain ⟨w₀, b⟩ := wb
  obtain ⟨l, hl, -, hlb⟩ := parent?_eq_some hpar
  subst hlb
  rcases List.mem_append.mp hl with hlt | hlp
  · obtain ⟨i, hi⟩ := stableTest_index ϕ hΦ' (.inr (.inl ⟨l, hlt, rfl⟩))
    cases b
    · have := rayRef_of_eq hi (⟨0, by decide⟩ : Fin 3)
      simp only [stableTensorStar, ternaryStar] at this
      exact ⟨i, 0, by simpa [hsite, BinaryLink.premise] using this⟩
    · have := rayRef_of_eq hi (⟨1, by decide⟩ : Fin 3)
      simp only [stableTensorStar, ternaryStar] at this
      exact ⟨i, 1, by simpa [hsite, BinaryLink.premise] using this⟩
  · have key : ∀ s ∈ p.stableParStars l (ϕ (p.nameOf l.principal)),
        (∃ i, Φ' i = some s) := fun s hs =>
      stableTest_index ϕ hΦ' (.inr (.inr (.inl ⟨l, hlp, hs⟩)))
    unfold stableParStars at key
    generalize ϕ (p.nameOf l.principal) = ch at key
    cases ch <;> cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at key
    · obtain ⟨i, hi⟩ := key.1
      exact ⟨i, 0, by rw [(binaryStar_rayRef hi).1, hsite]; rfl⟩
    · obtain ⟨i, hi⟩ := key.2
      exact ⟨i, 0, by rw [rayRef_of_eq hi (⟨0, by decide⟩ : Fin 1)]; rfl⟩
    · obtain ⟨i, hi⟩ := key.1
      exact ⟨i, 0, by rw [rayRef_of_eq hi (⟨0, by decide⟩ : Fin 1)]; rfl⟩
    · obtain ⟨i, hi⟩ := key.2
      exact ⟨i, 0, by rw [(binaryStar_rayRef hi).1, hsite]; rfl⟩

end Places

/-- **An address ray `+s_x(X)` of the stable vehicle has its atom's star in the stable test**,
with `−s_x(X)` first. -/
theorem stableVehicle_address (ϕ : Switching)
    {Φ' Ψ' : RawConstellation signature} (hΦ' : p.stableTest? (p.switchingOf ϕ) = some Φ')
    (hΨ' : p.stableVehicle? = some Ψ') {i k : Nat} {x : SequentVertex}
    (h : Ψ'.rayRef i k = some (stableRay true (.address x))) :
    ∃ m, Φ'.rayRef m 0 = some (stableRay false (.address x)) := by
  obtain ⟨s, hs, k', -, hk'⟩ := rayRef_some h
  unfold stableVehicle? at hΨ'
  cases hm : p.axioms.mapM p.stableAxiomStar? with
  | none => rw [hm] at hΨ'; cases hΨ'
  | some L =>
  rw [hm] at hΨ'
  simp only [Option.map_some, Option.some.injEq] at hΨ'
  subst hΨ'
  obtain ⟨e, he, hse⟩ := List.mem_of_mapM_some hm (List.mem_of_getElem? hs)
  unfold stableAxiomStar? at hse
  cases h₁ : p.address? e.1 with
  | none => rw [h₁] at hse; cases hse
  | some cπ₁ =>
  cases h₂ : p.address? e.2 with
  | none => rw [h₁, h₂] at hse; cases hse
  | some cπ₂ =>
  obtain ⟨c₁, π₁⟩ := cπ₁
  obtain ⟨c₂, π₂⟩ := cπ₂
  rw [h₁, h₂] at hse
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hse
  subst hse
  have key : ∀ (u : Fin n) (c : Fin n) (π : List Branch), u ∈ p.axiomEnds →
      p.address? u = some (c, π) → p.addressSiteOf c π = .address x →
        ∃ m, Φ'.rayRef m 0 = some (stableRay false (.address x)) := by
    intro u c π hu ha hx
    have hat : p.stableAtomStar? u = some (binaryStar (stableRay false (p.addressSiteOf c π))
        (stableRay true (p.positionSite u))) := by simp [stableAtomStar?, ha]
    obtain ⟨m, hm⟩ := stableTest_index ϕ hΦ' (.inl ⟨u, hu, hat⟩)
    exact ⟨m, by rw [(binaryStar_rayRef hm).1, hx]⟩
  have hmem : ∀ b, b = e.1 ∨ b = e.2 → b ∈ p.axiomEnds := fun b hb =>
    List.mem_flatMap.mpr ⟨e, he, by rcases hb with rfl | rfl <;> simp⟩
  revert hk'
  show (if k'.val = 0 then _ else _) = _ → _
  split
  · intro hk'
    exact key e.1 c₁ π₁ (hmem _ (.inl rfl)) h₁ (stableRay_inj hk').2
  · intro hk'
    exact key e.2 c₂ π₂ (hmem _ (.inr rfl)) h₂ (stableRay_inj hk').2

/-! ## The converse bridge -/

theorem rayRef_even {Φ Ψ : RawConstellation signature} {m k : Nat} {v : Term signature}
    (h : Φ.rayRef m k = some v) : (Φ.disjointUnion Ψ).rayRef (2 * m) k = some v := by
  rw [RawConstellation.rayRef_disjointUnion]
  simp only [show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega, ↓reduceIte]
  exact h

theorem not_selectPosition_address {b : Bool} {x : SequentVertex} :
    ¬ HasSelectedColour selectPosition (stableRay b (.address x)) := fun h => by
  obtain ⟨w, hw⟩ := selectPosition_colour.mp (hasSelectedColour_stableRay.mp h)
  cases hw

theorem selectPosition_position {b : Bool} {x : SequentVertex} :
    HasSelectedColour selectPosition (stableRay b (.position x)) :=
  hasSelectedColour_stableRay.mpr (selectPosition_colour.mpr ⟨x, rfl⟩)

theorem dual_position (x : SequentVertex) :
    Dual selectStable (stableRay true (.position x)) (stableRay false (.position x)) :=
  dual_stableRay_iff.mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl⟩

section Converse

variable (hwf : p.WellFormed = true) (hcut : p.cuts = []) {label : Fin n → Formula}
  (hty : p.WellTyped label = true) {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)
  (ϕ : Switching) {Φ Ψ Φ' Ψ' : RawConstellation signature}
  (hΦ : p.test? (p.switchingOf ϕ) = some Φ) (hΨ : p.testVehicle? = some Ψ)
  (hΦ' : p.stableTest? (p.switchingOf ϕ) = some Φ') (hΨ' : p.stableVehicle? = some Ψ')

include hΦ' hΨ' in
/-- **Every link of `V ⊎ Test(⊢ Γ)^ϕ` lifts** to a link of the stable test and vehicle between
address rays: `+s_x(X)` of the vehicle, and `−s_x(X)` of the atom's star. -/
theorem stable_lifts :
    Contraction.Lifts (Φ'.disjointUnion Ψ') selectStable selectPosition
      (Ψ'.disjointUnion (switchingTest Γ ϕ)) selectStable
      (bridgeRef ϕ Γ (Φ'.disjointUnion Ψ')) := by
  have side : ∀ (a' : Nat × Nat) (v' : Term signature),
      (Ψ'.disjointUnion (switchingTest Γ ϕ)).rayRef a'.1 a'.2 = some v' →
        (a'.1 % 2 = 0 ∧ ∃ x, v' = stableRay true (.address x) ∧
          Ψ'.rayRef (a'.1 / 2) a'.2 = some v') ∨
        (a'.1 % 2 = 1 ∧ ∃ x, v' = leafRay x ∧
          seqStar ϕ (LocatedBasis.indexed Γ 0) x = a'.1 / 2 ∧
            seqPos ϕ (LocatedBasis.indexed Γ 0) x = a'.2) := by
    intro a' v' h
    rw [RawConstellation.rayRef_disjointUnion] at h
    by_cases he : a'.1 % 2 = 0
    · simp only [he, ↓reduceIte] at h
      obtain ⟨s, hs, k, -, hk⟩ := rayRef_some h
      obtain ⟨x, hx⟩ := stableVehicle_ray hΨ' hs k
      exact .inl ⟨he, x, hk ▸ hx, h⟩
    · simp only [he, ↓reduceIte] at h
      obtain ⟨x, -, rfl, h₁, h₂⟩ := switchingTest_ref ϕ h
      exact .inr ⟨by omega, x, rfl, h₁, h₂⟩
  -- the preimages of a vehicle reference and a test reference holding `±s_x(X)`
  have pre : ∀ (a' b' : Nat × Nat) (x : SequentVertex), a'.1 % 2 = 0 →
      Ψ'.rayRef (a'.1 / 2) a'.2 = some (stableRay true (.address x)) →
      seqStar ϕ (LocatedBasis.indexed Γ 0) x = b'.1 / 2 → b'.1 % 2 = 1 →
      seqPos ϕ (LocatedBasis.indexed Γ 0) x = b'.2 →
      ∃ α β : Nat × Nat, (Φ'.disjointUnion Ψ').rayRef α.1 α.2 =
          some (stableRay true (.address x)) ∧
        (Φ'.disjointUnion Ψ').rayRef β.1 β.2 = some (stableRay false (.address x)) ∧
        bridgeRef ϕ Γ (Φ'.disjointUnion Ψ') α = a' ∧
          bridgeRef ϕ Γ (Φ'.disjointUnion Ψ') β = b' := by
    intro a' b' x ha hv hb₁ hb hb₂
    obtain ⟨m, hm⟩ := stableVehicle_address ϕ hΦ' hΨ' hv
    have hα : (Φ'.disjointUnion Ψ').rayRef (a'.1 + 1) a'.2 =
        some (stableRay true (.address x)) := by
      rw [RawConstellation.rayRef_disjointUnion]
      simp only [show (a'.1 + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show (a'.1 + 1) / 2 = a'.1 / 2 by omega]
      exact hv
    have hβ := rayRef_even (Ψ := Ψ') hm
    refine ⟨(a'.1 + 1, a'.2), (2 * m, 0), hα, hβ, ?_, ?_⟩
    · simp only [bridgeRef, show (a'.1 + 1) % 2 = 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
    · simp only [bridgeRef, show 2 * m % 2 ≠ 1 by omega, ↓reduceIte, hβ, Option.getD_some,
        siteVertex_stableRay, StableSite.vertex, hb₁, hb₂]
      exact Prod.ext (by simp only; omega) rfl
  intro a' b' v' w' ha hb hd
  rcases side a' v' ha with ⟨hae, x, rfl, hvx⟩ | ⟨hao, x, rfl, hx₁, hx₂⟩ <;>
    rcases side b' w' hb with ⟨hbe, y, rfl, hwy⟩ | ⟨hbo, y, rfl, hy₁, hy₂⟩
  · obtain ⟨-, -, h, -⟩ := dual_stableRay_iff.mp hd
    cases h
  · obtain ⟨-, -, -, h⟩ := dual_stableRay_iff.mp hd
    cases h
    obtain ⟨α, β, hα, hβ, e₁, e₂⟩ := pre a' b' x hae hvx hy₁ hbo hy₂
    exact ⟨α, β, _, _, hα, hβ, dual_stableRay_iff.mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl⟩,
      not_selectPosition_address, e₁, e₂⟩
  · obtain ⟨-, -, -, h⟩ := dual_stableRay_iff.mp hd
    cases h
    obtain ⟨α, β, hα, hβ, e₁, e₂⟩ := pre b' a' x hbe hwy hx₁ hao hx₂
    exact ⟨β, α, _, _, hβ, hα, dual_stableRay_iff.mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl⟩,
      not_selectPosition_address, e₂, e₁⟩
  · obtain ⟨-, -, h, -⟩ := dual_stableRay_iff.mp hd
    cases h

include hwf hcut hty hΓ hΦ hΨ hΦ' hΨ' in
/-- **Each component of the stable test is connected**: two atoms' address rays sent to one star
of `Test(⊢ Γ)^ϕ` lie below a common vertex of the switched syntax forest
(`below_of_seqStar_eq`), and climbing to it follows position links. -/
theorem stable_connected :
    Contraction.Connected (Φ'.disjointUnion Ψ') selectStable selectPosition
      (bridgeStar ϕ Γ (Φ'.disjointUnion Ψ')) := by
  have H := stable_contraction hwf hcut hty hΓ ϕ hΦ hΨ hΦ' hΨ'
  -- climbing below a vertex, by position links
  have climb : ∀ {x z : SequentVertex}, SwitchedBelow Γ ϕ x z → ∀ i₀ : Nat,
      (∃ i, InternallyJoined (Φ'.disjointUnion Ψ') selectStable selectPosition i₀ i ∧
        ∃ k, (Φ'.disjointUnion Ψ').rayRef i k = some (stableRay true (.position x)) ∧
          ∃ u ∈ p.live, p.nameOf u = x) →
      (∃ i, InternallyJoined (Φ'.disjointUnion Ψ') selectStable selectPosition i₀ i ∧
        ∃ k, (Φ'.disjointUnion Ψ').rayRef i k = some (stableRay true (.position z)) ∧
          ∃ u ∈ p.live, p.nameOf u = z) := by
    intro x z hxz
    induction hxz with
    | refl => exact fun _ h => h
    | @up z d _ he ih =>
        intro i₀ hq
        obtain ⟨i, hj, k, hk, u, hu, hun⟩ := ih i₀ hq
        obtain ⟨m, k₁, k₂, h₁, h₂, w', hw', hw'n⟩ :=
          stableTest_edge hwf hcut hty hΓ ϕ hΦ' hu hun he
        refine ⟨2 * m, hj.trans (.single ⟨(i, k), (2 * m, k₁), _, _, rfl, rfl, hk,
          rayRef_even h₁, dual_position _, selectPosition_position⟩), k₂, rayRef_even h₂,
          w', hw', hw'n⟩
  intro a b v w ha hb hv hw hvI hwI hab
  have star_even : ∀ (c : Nat × Nat) (u : Term signature),
      (Φ'.disjointUnion Ψ').rayRef c.1 c.2 = some u → c.1 % 2 = 0 →
        bridgeStar ϕ Γ (Φ'.disjointUnion Ψ') c =
          2 * seqStar ϕ (LocatedBasis.indexed Γ 0) (siteVertex u) + 1 := by
    intro c u hc he
    simp only [bridgeStar, show c.1 % 2 ≠ 1 by omega, ↓reduceIte, hc, Option.getD_some]
  have star_odd : ∀ c : Nat × Nat, c.1 % 2 = 1 → bridgeStar ϕ Γ (Φ'.disjointUnion Ψ') c = c.1 - 1 :=
    fun c hc => by simp only [bridgeStar, hc, ↓reduceIte]
  -- an even external reference holds an atom's address ray, in a star holding `+ℓ_x(X)`
  have start : ∀ (c : Nat × Nat) (u : Term signature),
      (Φ'.disjointUnion Ψ').rayRef c.1 c.2 = some u → c.1 % 2 = 0 →
        HasSelectedColour selectStable u → ¬ HasSelectedColour selectPosition u →
        ∃ x, u = stableRay false (.address x) ∧ IsLeaf Γ x ∧
          (Φ'.disjointUnion Ψ').rayRef c.1 1 = some (stableRay true (.position x)) ∧
            ∃ u ∈ p.live, p.nameOf u = x := by
    intro c u hc he hu huI
    rcases stableUnion_ray hwf hcut hty hΓ ϕ hΦ' hΨ' hc with
      ⟨-, (⟨x, rfl, hx⟩ | ⟨b', u', rfl⟩ | hn), -⟩ | ⟨ho, -⟩
    · have hc' := hc
      rw [RawConstellation.rayRef_disjointUnion] at hc'
      simp only [he, ↓reduceIte] at hc'
      obtain ⟨h₁, h₂⟩ := stableTest_address hwf ϕ hΦ' hc'
      refine ⟨x, rfl, hx, ?_, h₂⟩
      have := rayRef_even (Ψ := Ψ') h₁
      rwa [show 2 * (c.1 / 2) = c.1 by omega] at this
    · exact absurd selectPosition_position huI
    · exact absurd hu hn
    · omega
  by_cases hae : a.1 % 2 = 0 <;> by_cases hbe : b.1 % 2 = 0
  · obtain ⟨x, rfl, ⟨C, hx, -⟩, hx₁, hx₂⟩ := start a v ha hae hv hvI
    obtain ⟨y, rfl, ⟨C', hy, -⟩, hy₁, hy₂⟩ := start b w hb hbe hw hwI
    rw [star_even a _ ha hae, star_even b _ hb hbe, siteVertex_stableRay,
      siteVertex_stableRay] at hab
    obtain ⟨z, hxz, hyz⟩ := below_of_seqStar_eq (ϕ := ϕ) hx hy
      (by simp only [StableSite.vertex] at hab; omega)
    obtain ⟨i₁, hj₁, k₁, hk₁, u, hu, hun⟩ := climb hxz a.1 ⟨a.1, .refl _, 1, hx₁, hx₂⟩
    obtain ⟨i₂, hj₂, k₂, hk₂, -, -, -⟩ := climb hyz b.1 ⟨b.1, .refl _, 1, hy₁, hy₂⟩
    obtain ⟨m, k, hm⟩ := stableTest_negPosition hcut ϕ hΦ' hu
    rw [hun] at hm
    have s₁ : InternalStep (Φ'.disjointUnion Ψ') selectStable selectPosition i₁ (2 * m) :=
      ⟨(i₁, k₁), (2 * m, k), _, _, rfl, rfl, hk₁, rayRef_even hm, dual_position _,
        selectPosition_position⟩
    have s₂ : InternalStep (Φ'.disjointUnion Ψ') selectStable selectPosition i₂ (2 * m) :=
      ⟨(i₂, k₂), (2 * m, k), _, _, rfl, rfl, hk₂, rayRef_even hm, dual_position _,
        selectPosition_position⟩
    exact hj₁.trans ((InternallyJoined.single s₁).trans
      (((InternallyJoined.single s₂).symm H.closed).trans (hj₂.symm H.closed)))
  · rw [star_even a v ha hae, star_odd b (by omega)] at hab
    omega
  · rw [star_odd a (by omega), star_even b w hb hbe] at hab
    omega
  · rw [star_odd a (by omega), star_odd b (by omega)] at hab
    have e : a.1 = b.1 := by omega
    rw [e]
    exact .refl _

end Converse

/-- **`CorrectMIX` gives acyclicity with every located switching test** (the converse of #314's
`ProofStructure.not_hasCycle_of_switchingTest`): for a well-formed, well-typed, cut-free structure
with conclusions `Γ` and stable vehicle `V`, if the structure is `CorrectMIX` then
`V ⊎ Test(⊢ Γ)^ϕ` is acyclic, for every switching `ϕ`. -/
theorem switchingTest_acyclic_of_correctMIX (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) {V : RawConstellation signature}
    (hV : p.stableVehicle? = some V) (hc : p.CorrectMIX = true) (ϕ : Switching) :
    DependencyAcyclic (V.disjointUnion (switchingTest Γ ϕ)) selectStable := by
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  obtain ⟨Φ', hΦ', -⟩ := stableTest?_of_test? hwf hcut hΦ
  have hnamed := named_of_wellTyped hwf hty
  have hrel := (stable_union hwf hcut hΦ hΨ hΦ' hV).2.2
  have hCT : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT :=
    (dependencyAcyclic_iff_not_hasCycle hwf hcut hΦ hΨ).mpr
      ((correctMIX_iff.mp hc).2 _ (switchingOf_length ϕ))
  have hstable : DependencyAcyclic (Φ'.disjointUnion V) selectStable := by
    refine DependencyAcyclic.of_linkedRefs (fun a b v' w' ha hb hd => ?_) hCT
    rcases rayRef_raysRelated hrel a.1 a.2 with ⟨-, h⟩ | ⟨v, v₁, hv, hv₁, hrv⟩
    · rw [h] at ha; cases ha
    rcases rayRef_raysRelated hrel b.1 b.2 with ⟨-, h⟩ | ⟨w, w₁, hw, hw₁, hrw⟩
    · rw [h] at hb; cases hb
    rw [ha] at hv₁
    cases hv₁
    rw [hb] at hw₁
    cases hw₁
    exact ⟨v, w, hv, hw, (RayStable.dual_iff hwf hcut hnamed hrv hrw).mpr hd⟩
  exact (stable_contraction hwf hcut hty hΓ ϕ hΦ hΨ hΦ' hV).dependencyAcyclic_of_lifts
    (stable_lifts ϕ hΦ' hV) (stable_connected hwf hcut hty hΓ ϕ hΦ hΨ hΦ' hV) hstable

/-- **`CorrectMIX` exactly when acyclic with every located switching test**: for a well-formed,
well-typed, cut-free structure with conclusions `Γ` and stable vehicle `V`. With #314's
`ProofStructure.correctMIX_of_switchingTests`. -/
theorem correctMIX_iff_switchingTests (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) {V : RawConstellation signature}
    (hV : p.stableVehicle? = some V) :
    p.CorrectMIX = true ↔
      ∀ ϕ : Switching, DependencyAcyclic (V.disjointUnion (switchingTest Γ ϕ)) selectStable :=
  ⟨fun hc => switchingTest_acyclic_of_correctMIX hwf hcut hty hΓ hV hc,
    correctMIX_of_switchingTests hwf hcut hty hΓ hV⟩

/-- **Passing every located switching test**: for a well-formed, well-typed, cut-free structure
with conclusions `Γ` and stable vehicle `V`, if `V` and every `Test(⊢ Γ)^ϕ` lie in `𝒰_L` and each
union has at most one partner for each ray, the structure is `CorrectMIX` exactly when
`V ⊎ Test(⊢ Γ)^ϕ` lies in `𝒰_L` (#292's `O_L`) for every `ϕ`. Linearity of the union, not
membership of `V` in an interpretation. -/
theorem correctMIX_iff_orthogonalLinearAt (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) {V : RawConstellation signature}
    (hV : p.stableVehicle? = some V) {L : StableSite → Prop}
    (hVL : stableLocations.LinearAt selectStable L V)
    (hTL : ∀ ϕ, stableLocations.LinearAt selectStable L (switchingTest Γ ϕ))
    (hone : ∀ ϕ, (V.disjointUnion (switchingTest Γ ϕ)).AtMostOnePartner selectStable) :
    p.CorrectMIX = true ↔
      ∀ ϕ : Switching, stableLocations.OrthogonalLinearAt selectStable L V (switchingTest Γ ϕ) := by
  rw [correctMIX_iff_switchingTests hwf hcut hty hΓ hV]
  exact forall_congr' fun ϕ =>
    ⟨fun h => (Locations.orthogonalLinearAt_iff_dependencyAcyclic (hVL) (hTL ϕ)).mpr ⟨hone ϕ, h⟩,
      fun h => ((Locations.orthogonalLinearAt_iff_dependencyAcyclic hVL (hTL ϕ)).mp h).2⟩

end ProofStructure

end TranscendentalSyntax.MLL
