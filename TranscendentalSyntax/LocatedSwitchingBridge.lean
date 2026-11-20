import TranscendentalSyntax.DependencyContraction
import TranscendentalSyntax.LocatedStructuralCompleteness

/-!
# Acyclicity with the located switching tests gives the library's switching correctness

The bridge that #310's review (section 2) and #307's (section 1) asked for in #58's C3 programme:
from acyclicity of a structure's vehicle with every one of #307's located switching tests to the
library's Danos–Regnier criterion `ProofStructure.CorrectMIX`, and so, with #310, from membership
of the vehicle in `⟦⊢ Γ⟧` to `CorrectMIX`. This module is a reconstruction (#58's evidence label
6), on the library's ray-injective execution, which ES2022 Def 2.16 does not ask for, at the
stable sites (`stableLocations`, `selectStable`), in #292's linear base (`linearBase`: finite
support, at most one partner for each ray, finitely many correct saturated classes; the
counting-classes reading), with #307's located tests and atomic test condition, over #302's
located bases. It is not the sources' semantics, and not an instance of a printed result.

**The source.** ES2022 Thm 6.11's proof (rendered page 56) places a proof-like `Φ ∈ ⟦⊢ Γ⟧_Ω`
(Def 6.9: binary stars linking the atoms of `Γ`) on the syntax tree `ST(⊢ Γ)` to get a
structure `S`, uses Lemma 6.8 to get `Test(⊢ Γ)^ϕ ⊥ Φ` for every switching `ϕ`, and concludes by
Cor 4.32 that `S` is acyclic. The step proved here is the last one, for #307's tests: from
acyclicity with every located test to acyclicity of every switching graph.

**Fusion is not presentation, and is not identified with execution here.** #307's located test has one star for each component
of the switched syntax forest, with leaf rays `−s_v(X)` only and no roots; #294's stable test
`stableTest? ϕ` keeps one star for each link of the forest, joined by rays at position sites,
and the roots. The two are not related by an equivalence of presentations: the number and
shape of the stars differ. What is proved is the statement about acyclicity, through a
contraction (`DependencyContraction`), in the direction that reflects it. The contraction is purely
combinatorial: no equality, presentation equivalence or simulation is proved between the execution
of `stableTest?` (with adapters or roots) and `switchingTest`. "Contracting the switched syntax forest
reflects acyclicity" is the result, not "the source test executes to the located test", which is a
separate gate.

**The contraction** (`ProofStructure.stable_contraction`). In `stableTest? ⊎ stableVehicle?`, the
links at position sites (`selectPosition`) are internal; they make no cycle
(`ProofStructure.stableUnion_positionAcyclic`, from the library's
`ProofStructure.test?_dependencyAcyclic` read ray for ray through #294's `RayStable`). Each
component goes to the star of `Test(⊢ Γ)^ϕ` holding its vertices (`testStar`, `seqStar`): a
tensor's premises (`seqStar_tensor`) and a par's kept premise (`seqStar_par`) are in its
conclusion's star. Each atom's address ray `−s_x(X)` goes to the leaf ray `−s_x(X)` of that star
(`testPos`, `seqPos`, `switchingTest_rayRef`), and each vehicle star to itself (`bridgeRef`,
`bridgeStar`). Distinct address rays with partners go to distinct rays, as the stable union has
at most one partner for each ray (#294's `stable_linearPair`).

**The four parts of the bridge.**
- **(a) Acyclicity** (`ProofStructure.not_hasCycle_of_switchingTest`): for a well-formed,
  well-typed, cut-free structure with conclusions `Γ` and stable vehicle `V`, if
  `V ⊎ Test(⊢ Γ)^ϕ` is acyclic then the switching graph of the structure's choices for `ϕ` has no
  cycle. By the contraction, then #294's `RayStable.dual_iff` back to the library's test and
  vehicle, and Lemma 4.28 (`ProofStructure.dependencyAcyclic_iff_not_hasCycle`). One direction
  only.
- **(b) Switchings**: the structure's choice at a par link is `ϕ` at the link's name
  (`ProofStructure.switchingOf`), and every list of choices is one of these
  (`ProofStructure.exists_switchingOf`).
- **(c) Conclusions**: the conclusions are labelled by `Γ`; each live position names a vertex of
  `⊢ Γ` with its formula (`ProofStructure.nameOf_isVertex`), and premises extend their link's name
  (`ProofStructure.nameOf_premise`).
- **(d) Axiom-only structures**: a well-formed, well-typed, cut-free structure is the syntax forest
  of `Γ` with axioms on its leaves; its stable vehicle is the binary link stars on the leaves'
  address sites (`ProofStructure.stableVehicle_ray`).

**The results.**
- `ProofStructure.correctMIX_of_switchingTests`: acyclic with every located test gives
  `CorrectMIX`.
- `LocatedBasis.correctMIX_of_mem`, `LocatedBasis.correctMIX_of_mem_of_condition`: under the
  atomic test condition at the leaves of `Γ`, a structure whose stable vehicle lies in `⟦⊢ Γ⟧` is
  `CorrectMIX` (with #310's `vehicle_switchingTest_acyclic`).
- **Blind to labels** (`Formula.skeleton`, `switchingTest_skeleton`,
  `LocatedBasis.correctMIX_of_mem_skeleton`, `LocatedBasis.not_mem_of_not_correctMIX`): the
  tests see only the connectives, so `⊢ Γ` need only have the skeleton of the structure's
  conclusions. This is MLL+MIX structural correctness of the linking (acyclicity, not
  connectedness), not typed completeness, as #58's decision has it: the typing is used only to
  name positions.

**What is not proved.**
- The converse: for a `CorrectMIX` structure, acyclicity with every located test. It needs a
  closed walk of `V ⊎ Test(⊢ Γ)^ϕ` lifted through the components, which needs each component
  connected and every leaf of `Γ` an atom of the structure.
- Building the structure from a proof-like `Φ` (Def 6.9): the results here start from a structure; #315's `ProofLikeStructure` and `LocatedProofLikeCompleteness` build it and apply this bridge.
- ES2022 Thm 6.11 as printed: it asks for an MLL+MIX proof-net of vehicle `Φ`, and the library
  does not prove Thms 4.25 and 4.26, which identify `CorrectMIX` with certifiability.
- Typed completeness, MLL (connectedness), the normalising bases, `⊥^1`, `⊥^R`, sets of entries.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## Where a vertex sits in the located test -/

section Place

/-- **The star of the located test of `A` at `w` holding the vertex at the route `π`** below `w`:
the star of its component of the switched syntax tree (`locatedTest`'s indexing, through
`RawConstellation.disjointUnion`). -/
def testStar (ϕ : Switching) : Formula → SequentVertex → List Branch → Nat
  | .tensor a _, w, .left :: π =>
      if testStar ϕ a (child w .left) π = 0 then 0 else 4 * (testStar ϕ a (child w .left) π / 2) + 1
  | .tensor _ b, w, .right :: π =>
      if testStar ϕ b (child w .right) π = 0 then 0
      else 4 * (testStar ϕ b (child w .right) π / 2) + 3
  | .par a _, w, .left :: π =>
      if ϕ w then 4 * testStar ϕ a (child w .left) π + 1
      else if testStar ϕ a (child w .left) π = 0 then 0
      else 4 * (testStar ϕ a (child w .left) π / 2) + 1
  | .par _ b, w, .right :: π =>
      if ϕ w then
        (if testStar ϕ b (child w .right) π = 0 then 0
          else 4 * (testStar ϕ b (child w .right) π / 2) + 3)
      else 4 * testStar ϕ b (child w .right) π + 3
  | _, _, _ => 0

/-- **The position of a leaf's ray** in its star of the located test. -/
def testPos (ϕ : Switching) : Formula → SequentVertex → List Branch → Nat
  | .tensor a _, w, .left :: π => testPos ϕ a (child w .left) π
  | .tensor a b, w, .right :: π =>
      if testStar ϕ b (child w .right) π = 0 then
        (testRoot ϕ a (child w .left)).length + testPos ϕ b (child w .right) π
      else testPos ϕ b (child w .right) π
  | .par a _, w, .left :: π => testPos ϕ a (child w .left) π
  | .par _ b, w, .right :: π => testPos ϕ b (child w .right) π
  | _, _, _ => 0

theorem testStar_nil (ϕ : Switching) (A : Formula) (w : SequentVertex) : testStar ϕ A w [] = 0 := by
  cases A <;> rfl

theorem child_append (w : SequentVertex) (b : Branch) (π : List Branch) :
    ((child w b).1, (child w b).2 ++ π) = (w.1, w.2 ++ b :: π) := by
  simp [child]

/-- **A leaf's ray, in the root star or in another.** -/
def LeafAt (ϕ : Switching) (A : Formula) (w : SequentVertex) (π : List Branch) : Prop :=
  (testStar ϕ A w π = 0 ∧ (testRoot ϕ A w)[testPos ϕ A w π]? = some (leafRay (w.1, w.2 ++ π))) ∨
    ∃ r, testStar ϕ A w π = 2 * r + 1 ∧
      (testRest ϕ A w).rayRef r (testPos ϕ A w π) = some (leafRay (w.1, w.2 ++ π))

theorem rayRef_ofList_listStar_zero (l : List (Term signature)) (t : Nat) :
    (RawConstellation.ofList [listStar l]).rayRef 0 t = l[t]? := by
  rw [rayRef_ofList_listStar]
  rfl

theorem locatedTest_rayRef_of_leafAt {ϕ : Switching} {A : Formula} {w : SequentVertex}
    {π : List Branch} (h : LeafAt ϕ A w π) :
    (locatedTest ϕ A w).rayRef (testStar ϕ A w π) (testPos ϕ A w π) =
      some (leafRay (w.1, w.2 ++ π)) := by
  unfold locatedTest
  rcases h with ⟨h₀, h⟩ | ⟨r, h₀, h⟩
  · rw [h₀, RawConstellation.rayRef_disjointUnion]
    simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div]
    rw [rayRef_ofList_listStar_zero]
    exact h
  · rw [h₀, RawConstellation.rayRef_disjointUnion]
    have e₁ : (2 * r + 1) % 2 = 1 := by omega
    have e₂ : (2 * r + 1) / 2 = r := by omega
    simp only [e₁, e₂, Nat.one_ne_zero, ↓reduceIte]
    exact h

/-- **Every leaf's ray is where `testStar` and `testPos` put it.** -/
theorem leafAt (ϕ : Switching) : ∀ (π : List Branch) (A : Formula) (w : SequentVertex)
    {C : Formula}, A.at? π = some C → C.IsAtomic = true → LeafAt ϕ A w π
  | [], A, w, C, hA, hC => by
      simp only [Formula.at?_nil, Option.some.injEq] at hA
      subst hA
      left
      cases A with
      | atom => exact ⟨rfl, by simp [testRoot, testPos]⟩
      | negAtom => exact ⟨rfl, by simp [testRoot, testPos]⟩
      | tensor => cases hC
      | par => cases hC
  | b :: π, A, w, C, hA, hC => by
      cases A with
      | atom => cases hA
      | negAtom => cases hA
      | tensor a a' =>
          cases b with
          | left =>
              have ih := leafAt ϕ π a (child w .left) hA hC
              unfold LeafAt at ih
              rw [child_append] at ih
              rcases ih with ⟨h₀, h⟩ | ⟨r, h₀, h⟩
              · left
                refine ⟨by simp [testStar, h₀], ?_⟩
                simp only [testRoot, testPos]
                rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
                exact h
              · right
                refine ⟨2 * r, by simp [testStar, h₀]; omega, ?_⟩
                simp only [testRest, testPos]
                rw [RawConstellation.rayRef_disjointUnion]
                simp only [show 2 * r % 2 = 0 by omega, show 2 * r / 2 = r by omega, ↓reduceIte]
                exact h
          | right =>
              have ih := leafAt ϕ π a' (child w .right) hA hC
              unfold LeafAt at ih
              rw [child_append] at ih
              rcases ih with ⟨h₀, h⟩ | ⟨r, h₀, h⟩
              · left
                refine ⟨by simp [testStar, h₀], ?_⟩
                simp only [testRoot, testPos, h₀, ↓reduceIte]
                rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
                exact h
              · right
                refine ⟨2 * r + 1, by simp [testStar, h₀]; omega, ?_⟩
                simp only [testRest, testPos, h₀, show 2 * r + 1 ≠ 0 by omega, ↓reduceIte]
                rw [RawConstellation.rayRef_disjointUnion]
                simp only [show (2 * r + 1) % 2 = 1 by omega, show (2 * r + 1) / 2 = r by omega,
                  Nat.one_ne_zero, ↓reduceIte]
                exact h
      | par a a' =>
          cases b with
          | left =>
              have ih := leafAt ϕ π a (child w .left) hA hC
              unfold LeafAt at ih
              rw [child_append] at ih
              by_cases hϕ : ϕ w
              · right
                refine ⟨2 * testStar ϕ a (child w .left) π, by simp [testStar, hϕ]; omega, ?_⟩
                simp only [testRest, testPos, hϕ, ↓reduceIte]
                rw [RawConstellation.rayRef_disjointUnion]
                simp only [show 2 * testStar ϕ a (child w .left) π % 2 = 0 by omega,
                  show 2 * testStar ϕ a (child w .left) π / 2 = testStar ϕ a (child w .left) π by
                    omega, ↓reduceIte]
                have := locatedTest_rayRef_of_leafAt (leafAt ϕ π a (child w .left) hA hC)
                rw [child_append] at this
                exact this
              · rcases ih with ⟨h₀, h⟩ | ⟨r, h₀, h⟩
                · left
                  refine ⟨by simp [testStar, hϕ, h₀], ?_⟩
                  simp only [testRoot, testPos, hϕ, Bool.false_eq_true, ↓reduceIte]
                  exact h
                · right
                  refine ⟨2 * r, by simp [testStar, hϕ, h₀]; omega, ?_⟩
                  simp only [testRest, testPos, hϕ, Bool.false_eq_true, ↓reduceIte]
                  rw [RawConstellation.rayRef_disjointUnion]
                  simp only [show 2 * r % 2 = 0 by omega, show 2 * r / 2 = r by omega, ↓reduceIte]
                  exact h
          | right =>
              have ih := leafAt ϕ π a' (child w .right) hA hC
              unfold LeafAt at ih
              rw [child_append] at ih
              by_cases hϕ : ϕ w
              · rcases ih with ⟨h₀, h⟩ | ⟨r, h₀, h⟩
                · left
                  refine ⟨by simp [testStar, hϕ, h₀], ?_⟩
                  simp only [testRoot, testPos, hϕ, ↓reduceIte]
                  exact h
                · right
                  refine ⟨2 * r + 1, by simp [testStar, hϕ, h₀]; omega, ?_⟩
                  simp only [testRest, testPos, hϕ, ↓reduceIte]
                  rw [RawConstellation.rayRef_disjointUnion]
                  simp only [show (2 * r + 1) % 2 = 1 by omega,
                    show (2 * r + 1) / 2 = r by omega, Nat.one_ne_zero, ↓reduceIte]
                  exact h
              · right
                refine ⟨2 * testStar ϕ a' (child w .right) π + 1,
                  by simp [testStar, hϕ]; omega, ?_⟩
                simp only [testRest, testPos, hϕ, Bool.false_eq_true, ↓reduceIte]
                rw [RawConstellation.rayRef_disjointUnion]
                simp only [show (2 * testStar ϕ a' (child w .right) π + 1) % 2 = 1 by omega,
                  show (2 * testStar ϕ a' (child w .right) π + 1) / 2 =
                    testStar ϕ a' (child w .right) π by omega, Nat.one_ne_zero, ↓reduceIte]
                have := locatedTest_rayRef_of_leafAt (leafAt ϕ π a' (child w .right) hA hC)
                rw [child_append] at this
                exact this

/-- **A tensor's premises sit in its star.** -/
theorem testStar_tensor (ϕ : Switching) : ∀ (π : List Branch) (A : Formula) (w : SequentVertex)
    {a b : Formula}, A.at? π = some (.tensor a b) → ∀ d : Branch,
      testStar ϕ A w (π ++ [d]) = testStar ϕ A w π
  | [], A, w, a, b, hA, d => by
      simp only [Formula.at?_nil, Option.some.injEq] at hA
      subst hA
      cases d <;> simp [testStar, testStar_nil]
  | b₀ :: π, A, w, a, b, hA, d => by
      cases A with
      | atom => cases hA
      | negAtom => cases hA
      | tensor a₁ a₂ =>
          cases b₀ with
          | left => simp only [List.cons_append, testStar, testStar_tensor ϕ π a₁ _ hA d]
          | right => simp only [List.cons_append, testStar, testStar_tensor ϕ π a₂ _ hA d]
      | par a₁ a₂ =>
          cases b₀ with
          | left => simp only [List.cons_append, testStar, testStar_tensor ϕ π a₁ _ hA d]
          | right => simp only [List.cons_append, testStar, testStar_tensor ϕ π a₂ _ hA d]

/-- **The branch a switching keeps at a par.** -/
def kept (ϕ : Switching) (w : SequentVertex) : Branch := if ϕ w then .right else .left

/-- **A par's kept premise sits in its star.** -/
theorem testStar_par (ϕ : Switching) : ∀ (π : List Branch) (A : Formula) (w : SequentVertex)
    {a b : Formula}, A.at? π = some (.par a b) →
      testStar ϕ A w (π ++ [kept ϕ (w.1, w.2 ++ π)]) = testStar ϕ A w π
  | [], A, w, a, b, hA => by
      simp only [Formula.at?_nil, Option.some.injEq] at hA
      subst hA
      simp only [List.append_nil, List.nil_append, kept]
      by_cases hϕ : ϕ w <;> simp [testStar, testStar_nil, hϕ]
  | b₀ :: π, A, w, a, b, hA => by
      cases A with
      | atom => cases hA
      | negAtom => cases hA
      | tensor a₁ a₂ =>
          cases b₀ with
          | left =>
              have ih := testStar_par ϕ π a₁ (child w .left) hA
              rw [child_append] at ih
              simp only [List.cons_append, testStar, ih]
          | right =>
              have ih := testStar_par ϕ π a₂ (child w .right) hA
              rw [child_append] at ih
              simp only [List.cons_append, testStar, ih]
      | par a₁ a₂ =>
          cases b₀ with
          | left =>
              have ih := testStar_par ϕ π a₁ (child w .left) hA
              rw [child_append] at ih
              simp only [List.cons_append, testStar, ih]
          | right =>
              have ih := testStar_par ϕ π a₂ (child w .right) hA
              rw [child_append] at ih
              simp only [List.cons_append, testStar, ih]

/-- **The star of the located test of a sequent holding the vertex `x`.** -/
def seqStar (ϕ : Switching) : List (Formula × Nat) → SequentVertex → Nat
  | [], _ => 0
  | (C, k) :: L, x => if x.1 = k then 2 * testStar ϕ C (k, []) x.2 else 2 * seqStar ϕ L x + 1

/-- **The position of a leaf's ray** in its star of the located test of a sequent. -/
def seqPos (ϕ : Switching) : List (Formula × Nat) → SequentVertex → Nat
  | [], _ => 0
  | (C, k) :: L, x => if x.1 = k then testPos ϕ C (k, []) x.2 else seqPos ϕ L x

/-- **Every leaf's ray of a sequent's located test is where `seqStar` and `seqPos` put it.** -/
theorem conclusionsTest_rayRef (ϕ : Switching) : ∀ (Γ : List Formula) (m : Nat)
    (x : SequentVertex) {B C : Formula}, m ≤ x.1 → Γ[x.1 - m]? = some B → B.at? x.2 = some C →
      C.IsAtomic = true →
      (conclusionsTest ϕ (LocatedBasis.indexed Γ m)).rayRef
        (seqStar ϕ (LocatedBasis.indexed Γ m) x) (seqPos ϕ (LocatedBasis.indexed Γ m) x) =
          some (leafRay x)
  | [], _, _, _, _, _, h, _, _ => by simp at h
  | B' :: Γ, m, x, B, C, hm, hB, hx, hC => by
      simp only [LocatedBasis.indexed, conclusionsTest, seqStar, seqPos]
      rw [RawConstellation.rayRef_disjointUnion]
      by_cases hk : x.1 = m
      · have e : x.1 - m = 0 := by omega
        rw [e, List.getElem?_cons_zero, Option.some.injEq] at hB
        subst hB
        simp only [hk, ↓reduceIte, show 2 * testStar ϕ B' (m, []) x.2 % 2 = 0 by omega,
          show 2 * testStar ϕ B' (m, []) x.2 / 2 = testStar ϕ B' (m, []) x.2 by omega]
        have := locatedTest_rayRef_of_leafAt (leafAt ϕ x.2 B' (m, []) hx hC)
        have e₂ : leafRay x = leafRay ((m, ([] : List Branch)).1, [] ++ x.2) := by
          rw [List.nil_append]
          exact congrArg leafRay (Prod.ext hk rfl)
        rw [e₂]
        exact this
      · have e : x.1 - m = (x.1 - (m + 1)) + 1 := by omega
        rw [e, List.getElem?_cons_succ] at hB
        simp only [hk, ↓reduceIte, show (2 * seqStar ϕ (LocatedBasis.indexed Γ (m + 1)) x + 1) % 2 = 1
          by omega, show (2 * seqStar ϕ (LocatedBasis.indexed Γ (m + 1)) x + 1) / 2 =
            seqStar ϕ (LocatedBasis.indexed Γ (m + 1)) x by omega, Nat.one_ne_zero]
        exact conclusionsTest_rayRef ϕ Γ (m + 1) x (by omega) hB hx hC

/-- **A leaf of `⊢ Γ`**: a vertex of its syntax trees with an atomic formula. -/
def IsLeaf (Γ : List Formula) (x : SequentVertex) : Prop :=
  ∃ C, IsVertex Γ x C ∧ C.IsAtomic = true

/-- **Every leaf's ray of `Test(⊢ Γ)^ϕ` is where `seqStar` and `seqPos` put it.** -/
theorem switchingTest_rayRef (ϕ : Switching) {Γ : List Formula} {x : SequentVertex}
    (h : IsLeaf Γ x) :
    (switchingTest Γ ϕ).rayRef (seqStar ϕ (LocatedBasis.indexed Γ 0) x)
      (seqPos ϕ (LocatedBasis.indexed Γ 0) x) = some (leafRay x) := by
  obtain ⟨C, ⟨B, hB, hx⟩, hC⟩ := h
  exact conclusionsTest_rayRef ϕ Γ 0 x (Nat.zero_le _) (by rw [Nat.sub_zero]; exact hB) hx hC

theorem seqStar_of (ϕ : Switching) (P : Formula → Prop) (g : SequentVertex → SequentVertex)
    (hg : ∀ x, (g x).1 = x.1)
    (hstep : ∀ (B : Formula) (k : Nat) (x : SequentVertex), x.1 = k → (∃ C, B.at? x.2 = some C ∧ P C) →
      testStar ϕ B (k, []) (g x).2 = testStar ϕ B (k, []) x.2) :
    ∀ (Γ : List Formula) (m : Nat) (x : SequentVertex) {B C : Formula}, m ≤ x.1 →
      Γ[x.1 - m]? = some B → B.at? x.2 = some C → P C →
      seqStar ϕ (LocatedBasis.indexed Γ m) (g x) = seqStar ϕ (LocatedBasis.indexed Γ m) x
  | [], _, _, _, _, _, h, _, _ => by simp at h
  | B' :: Γ, m, x, B, C, hm, hB, hx, hC => by
      simp only [LocatedBasis.indexed, seqStar, hg]
      by_cases hk : x.1 = m
      · have e : x.1 - m = 0 := by omega
        rw [e, List.getElem?_cons_zero, Option.some.injEq] at hB
        subst hB
        simp only [hk, ↓reduceIte, hstep B' m x hk ⟨C, hx, hC⟩]
      · have e : x.1 - m = (x.1 - (m + 1)) + 1 := by omega
        rw [e, List.getElem?_cons_succ] at hB
        simp only [hk, ↓reduceIte, seqStar_of ϕ P g hg hstep Γ (m + 1) x (by omega) hB hx hC]

/-- **A tensor's premises sit in its star**, in the located test of a sequent. -/
theorem seqStar_tensor (ϕ : Switching) {Γ : List Formula} {x : SequentVertex} {a b : Formula}
    (h : IsVertex Γ x (.tensor a b)) (d : Branch) :
    seqStar ϕ (LocatedBasis.indexed Γ 0) (x.1, x.2 ++ [d]) =
      seqStar ϕ (LocatedBasis.indexed Γ 0) x := by
  obtain ⟨B, hB, hx⟩ := h
  refine seqStar_of ϕ (fun C => ∃ a b, C = .tensor a b) (fun x => (x.1, x.2 ++ [d])) (fun _ => rfl)
    ?_ Γ 0 x (Nat.zero_le _) (by rw [Nat.sub_zero]; exact hB) hx ⟨a, b, rfl⟩
  rintro B k y - ⟨C, hy, a', b', rfl⟩
  exact testStar_tensor ϕ y.2 B (k, []) hy d

/-- **A par's kept premise sits in its star**, in the located test of a sequent. -/
theorem seqStar_par (ϕ : Switching) {Γ : List Formula} {x : SequentVertex} {a b : Formula}
    (h : IsVertex Γ x (.par a b)) :
    seqStar ϕ (LocatedBasis.indexed Γ 0) (x.1, x.2 ++ [kept ϕ x]) =
      seqStar ϕ (LocatedBasis.indexed Γ 0) x := by
  obtain ⟨B, hB, hx⟩ := h
  refine seqStar_of ϕ (fun C => ∃ a b, C = .par a b) (fun x => (x.1, x.2 ++ [kept ϕ x]))
    (fun _ => rfl) ?_ Γ 0 x (Nat.zero_le _) (by rw [Nat.sub_zero]; exact hB) hx ⟨a, b, rfl⟩
  rintro B k y hk ⟨C, hy, a', b', rfl⟩
  have := testStar_par ϕ y.2 B (k, []) hy
  have e : kept ϕ y = kept ϕ ((k, ([] : List Branch)).1, [] ++ y.2) := by
    rw [List.nil_append]
    exact congrArg _ (Prod.ext hk rfl)
  show testStar ϕ B (k, []) (y.2 ++ [kept ϕ y]) = _
  rw [e]
  exact this

end Place

/-! ## The rays of the stable test and vehicle -/

section Sites

/-- **The sequent vertex naming a site.** -/
def StableSite.vertex : StableSite → SequentVertex
  | .address w => w
  | .position w => w

/-- **The position-site colours**: the internal links of the stable test. -/
def selectPosition : Bool → Nat → Prop := fun _ f => ∃ w, f = (StableSite.position w).colour

theorem stableRay_inj {b b' : Bool} {ℓ ℓ' : StableSite} (h : stableRay b ℓ = stableRay b' ℓ') :
    b = b' ∧ ℓ = ℓ' := by
  unfold stableRay colouredBy at h
  injection h with h₁
  injection h₁ with hb hc
  exact ⟨hb, StableSite.colour_injective hc⟩

open Classical in
/-- **The vertex of a ray's site**, `(0, ε)` for a ray at no site. -/
noncomputable def siteVertex (t : Term signature) : SequentVertex :=
  if h : ∃ b ℓ, t = stableRay b ℓ then (Classical.choose (Classical.choose_spec h)).vertex
  else (0, [])

theorem siteVertex_stableRay (b : Bool) (ℓ : StableSite) : siteVertex (stableRay b ℓ) = ℓ.vertex := by
  have h : ∃ b' ℓ', stableRay b ℓ = stableRay b' ℓ' := ⟨b, ℓ, rfl⟩
  unfold siteVertex
  simp only [h, ↓reduceDIte]
  rw [← (stableRay_inj (Classical.choose_spec (Classical.choose_spec h))).2]

theorem hasSelectedColour_stableRay {A : Bool → Nat → Prop} {b : Bool} {ℓ : StableSite} :
    HasSelectedColour A (stableRay b ℓ) ↔ A b ℓ.colour := by
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact h
    · exact h.elim
  · exact Or.inl

theorem selectPosition_colour {b : Bool} {ℓ : StableSite} :
    selectPosition b ℓ.colour ↔ ∃ w, ℓ = .position w :=
  ⟨fun ⟨w, h⟩ => ⟨w, StableSite.colour_injective h⟩, fun ⟨w, h⟩ => ⟨w, by rw [h]⟩⟩

theorem selectPosition_le : ∀ b f, selectPosition b f → selectStable b f :=
  fun _ _ ⟨_, h⟩ => ⟨_, h⟩

theorem rayRef_some {R : RawConstellation signature} {i t : Nat} {v : Term signature}
    (h : R.rayRef i t = some v) : ∃ s, R i = some s ∧ ∃ k : Fin s.1, k.val = t ∧ s.2 k = v := by
  unfold RawConstellation.rayRef at h
  split at h
  · rename_i s hs
    split at h
    · rename_i ht
      exact ⟨s, hs, ⟨t, ht⟩, rfl, Option.some.inj h⟩
    · cases h
  · cases h

/-- **A ray of the stable test**: `−s_x(X)` at a leaf's address site, a ray at a position site, or a
ray with no site colour. -/
def TestRayClass (Γ : List Formula) (t : Term signature) : Prop :=
  (∃ x, t = stableRay false (.address x) ∧ IsLeaf Γ x) ∨ (∃ b u, t = stableRay b (.position u)) ∨
    ¬ HasSelectedColour selectStable t

/-- **A star whose selected rays all sit in one star of the located test**, `j`. -/
def StarIn (ϕ : Switching) (Γ : List Formula) (j : Nat) (s : RawStar signature) : Prop :=
  ∀ k : Fin s.1, HasSelectedColour selectStable (s.2 k) →
    seqStar ϕ (LocatedBasis.indexed Γ 0) (siteVertex (s.2 k)) = j

theorem mem_zip_map {α β : Type} (g : α → β) :
    ∀ (l : List α) {x : α} {y : β}, (x, y) ∈ l.zip (l.map g) → y = g x
  | [], _, _, h => by simp at h
  | a :: l, x, y, h => by
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · rfl
      · exact mem_zip_map g l h

theorem not_selected_vertexTerm (w : SequentVertex) :
    ¬ HasSelectedColour selectStable (vertexTerm w X) :=
  PlainTerm.not_hasSelectedColour (.app _ _ fun _ => plainTerm_X)

end Sites

namespace ProofStructure

variable {n : Nat} {p : ProofStructure n}

section Stars

variable (hwf : p.WellFormed = true) (hcut : p.cuts = []) {label : Fin n → Formula}
  (hty : p.WellTyped label = true) {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)
  (ϕ : Switching)
include hwf hcut hty hΓ

/-- **The vertex of a live position**: it names a vertex of `⊢ Γ` with the position's formula. -/
theorem nameOf_isVertex {v : Fin n} (hv : v ∈ p.live) : IsVertex Γ (p.nameOf v) (label v) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (name?_isSome hwf hty hv)
  rw [nameOf_eq hw]
  exact name?_isVertex hwf hcut hty hΓ hv hw

/-- **A premise is named by its link's conclusion, extended by its side.** -/
theorem nameOf_premise {l : BinaryLink n} (hl : l ∈ p.tensors ++ p.pars) (b : Branch) :
    p.nameOf (l.premise b) = ((p.nameOf l.principal).1, (p.nameOf l.principal).2 ++ [b]) := by
  have hlive : l.principal ∈ p.live := (((wellFormed_iff p).mp hwf).2.2.1 l hl).1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (name?_isSome hwf hty hlive)
  rw [nameOf_eq hw, nameOf_eq (name?_premise hwf hcut hty hΓ hl hw b)]

/-- **Every star of the stable test**: its rays are classified, and its selected rays sit in one
star of the located test. -/
theorem stableTest_star {Φ' : RawConstellation signature}
    (hΦ' : p.stableTest? (p.switchingOf ϕ) = some Φ') {i : Nat} {s : RawStar signature}
    (hs : Φ' i = some s) : (∀ k, TestRayClass Γ (s.2 k)) ∧ ∃ j, StarIn ϕ Γ j s := by
  have hlinks := ((wellFormed_iff p).mp hwf).2.2.1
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
    refine ⟨fun k => ?_, ⟨seqStar ϕ (LocatedBasis.indexed Γ 0) (p.conclusions.idxOf c, π),
      fun k _ => ?_⟩⟩
    · show TestRayClass Γ (if k.val = 0 then _ else _)
      split
      · exact .inl ⟨_, rfl, hleaf⟩
      · exact .inr (.inl ⟨_, _, rfl⟩)
    · show seqStar ϕ _ (siteVertex (if k.val = 0 then _ else _)) =
        seqStar ϕ _ (p.conclusions.idxOf c, π)
      split
      · rw [siteVertex_stableRay]
        rfl
      · rw [siteVertex_stableRay]
        show seqStar ϕ _ (p.nameOf v) = _
        rw [hname]
  · have hl' := hlinks l (List.mem_append_left _ hl)
    have hvx := nameOf_isVertex hwf hcut hty hΓ hl'.1
    have hlab : label l.principal = .tensor (label l.left) (label l.right) := by
      simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty
      exact hty.1.1.2 l hl
    rw [hlab] at hvx
    have e₁ := nameOf_premise hwf hcut hty hΓ (List.mem_append_left _ hl) .left
    have e₂ := nameOf_premise hwf hcut hty hΓ (List.mem_append_left _ hl) .right
    refine ⟨fun k => ?_, ⟨seqStar ϕ (LocatedBasis.indexed Γ 0) (p.nameOf l.principal),
      fun k _ => ?_⟩⟩
    · show TestRayClass Γ (if k.val = 0 then _ else if k.val = 1 then _ else _)
      split
      · exact .inr (.inl ⟨_, _, rfl⟩)
      · split
        · exact .inr (.inl ⟨_, _, rfl⟩)
        · exact .inr (.inl ⟨_, _, rfl⟩)
    · show seqStar ϕ _ (siteVertex (if k.val = 0 then _ else if k.val = 1 then _ else _)) = _
      split
      · rw [siteVertex_stableRay]
        show seqStar ϕ _ (p.nameOf (l.premise .left)) = _
        rw [e₁, seqStar_tensor ϕ hvx]
      · split
        · rw [siteVertex_stableRay]
          show seqStar ϕ _ (p.nameOf (l.premise .right)) = _
          rw [e₂, seqStar_tensor ϕ hvx]
        · rw [siteVertex_stableRay]
          rfl
  · have hl₀ := (List.of_mem_zip hl).1
    have hch : ch = ϕ (p.nameOf l.principal) := mem_zip_map _ p.pars hl
    have hl' := hlinks l (List.mem_append_right _ hl₀)
    have hvx := nameOf_isVertex hwf hcut hty hΓ hl'.1
    have hlab : label l.principal = .par (label l.left) (label l.right) := by
      simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty
      exact hty.1.2 l hl₀
    rw [hlab] at hvx
    have hk := seqStar_par ϕ hvx
    have e₁ := nameOf_premise hwf hcut hty hΓ (List.mem_append_right _ hl₀) .left
    have e₂ := nameOf_premise hwf hcut hty hΓ (List.mem_append_right _ hl₀) .right
    unfold stableParStars at hs
    unfold kept at hk
    cases hϕ : ϕ (p.nameOf l.principal) with
    | true =>
        rw [hch, hϕ] at hs
        simp only [hϕ, ↓reduceIte] at hk
        simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · refine ⟨fun _ => .inr (.inl ⟨_, _, rfl⟩),
            ⟨seqStar ϕ (LocatedBasis.indexed Γ 0) (p.nameOf l.left), fun k _ => ?_⟩⟩
          show seqStar ϕ _ (siteVertex (stableRay false (p.positionSite l.left))) = _
          rw [siteVertex_stableRay]
          rfl
        · refine ⟨fun k => ?_, ⟨seqStar ϕ (LocatedBasis.indexed Γ 0) (p.nameOf l.principal),
            fun k _ => ?_⟩⟩
          · show TestRayClass Γ (if k.val = 0 then _ else _)
            split
            · exact .inr (.inl ⟨_, _, rfl⟩)
            · exact .inr (.inl ⟨_, _, rfl⟩)
          · show seqStar ϕ _ (siteVertex (if k.val = 0 then _ else _)) = _
            split
            · rw [siteVertex_stableRay]
              show seqStar ϕ _ (p.nameOf (l.premise .right)) = _
              rw [e₂, hk]
            · rw [siteVertex_stableRay]
              rfl
    | false =>
        rw [hch, hϕ] at hs
        simp only [hϕ, Bool.false_eq_true, ↓reduceIte] at hk
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false] at hs
        rcases hs with rfl | rfl
        · refine ⟨fun k => ?_, ⟨seqStar ϕ (LocatedBasis.indexed Γ 0) (p.nameOf l.principal),
            fun k _ => ?_⟩⟩
          · show TestRayClass Γ (if k.val = 0 then _ else _)
            split
            · exact .inr (.inl ⟨_, _, rfl⟩)
            · exact .inr (.inl ⟨_, _, rfl⟩)
          · show seqStar ϕ _ (siteVertex (if k.val = 0 then _ else _)) = _
            split
            · rw [siteVertex_stableRay]
              show seqStar ϕ _ (p.nameOf (l.premise .left)) = _
              rw [e₁, hk]
            · rw [siteVertex_stableRay]
              rfl
        · refine ⟨fun _ => .inr (.inl ⟨_, _, rfl⟩),
            ⟨seqStar ϕ (LocatedBasis.indexed Γ 0) (p.nameOf l.right), fun k _ => ?_⟩⟩
          show seqStar ϕ _ (siteVertex (stableRay false (p.positionSite l.right))) = _
          rw [siteVertex_stableRay]
          rfl
  · refine ⟨fun k => ?_, ⟨seqStar ϕ (LocatedBasis.indexed Γ 0) (p.nameOf v), fun k hk => ?_⟩⟩
    · show TestRayClass Γ (if k.val = 0 then _ else _)
      split
      · exact .inr (.inl ⟨_, _, rfl⟩)
      · exact .inr (.inr (not_selected_vertexTerm _))
    · revert hk
      show HasSelectedColour selectStable (if k.val = 0 then _ else _) →
        seqStar ϕ _ (siteVertex (if k.val = 0 then _ else _)) = _
      split
      · intro _
        rw [siteVertex_stableRay]
        rfl
      · exact fun h => absurd h (not_selected_vertexTerm _)

end Stars

/-- **Every ray of the stable vehicle is `+s_x(X)` at an address site.** -/
theorem stableVehicle_ray {Ψ' : RawConstellation signature} (hΨ' : p.stableVehicle? = some Ψ')
    {i : Nat} {s : RawStar signature} (hs : Ψ' i = some s) (k : Fin s.1) :
    ∃ x, s.2 k = stableRay true (.address x) := by
  unfold stableVehicle? at hΨ'
  cases hm : p.axioms.mapM p.stableAxiomStar? with
  | none => rw [hm] at hΨ'; cases hΨ'
  | some L =>
  rw [hm] at hΨ'
  simp only [Option.map_some, Option.some.injEq] at hΨ'
  subst hΨ'
  obtain ⟨e, -, he⟩ := List.mem_of_mapM_some hm (List.mem_of_getElem? hs)
  unfold stableAxiomStar? at he
  cases h₁ : p.address? e.1 with
  | none => rw [h₁] at he; cases he
  | some cπ₁ =>
  cases h₂ : p.address? e.2 with
  | none => rw [h₁, h₂] at he; cases he
  | some cπ₂ =>
  rw [h₁, h₂] at he
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at he
  subst he
  show ∃ x, (if k.val = 0 then _ else _) = _
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end ProofStructure

/-! ## The contraction of the stable test into the located one -/

/-- **The star of `V ⊎ Test(⊢ Γ)^ϕ` a reference of `Φ' ⊎ V` goes to**: a vehicle star to itself,
and a star of the stable test to the star of the located test holding its vertices. -/
noncomputable def bridgeStar (ϕ : Switching) (Γ : List Formula) (R : RawConstellation signature)
    (a : Nat × Nat) : Nat :=
  if a.1 % 2 = 1 then a.1 - 1
  else 2 * seqStar ϕ (LocatedBasis.indexed Γ 0) (siteVertex ((R.rayRef a.1 a.2).getD X)) + 1

/-- **The reference of `V ⊎ Test(⊢ Γ)^ϕ` a ray of `Φ' ⊎ V` goes to**: a vehicle ray to itself, and
an atom's address ray `−s_x(X)` to the leaf ray `−s_x(X)` of the located test. -/
noncomputable def bridgeRef (ϕ : Switching) (Γ : List Formula) (R : RawConstellation signature)
    (a : Nat × Nat) : Nat × Nat :=
  if a.1 % 2 = 1 then (a.1 - 1, a.2)
  else (2 * seqStar ϕ (LocatedBasis.indexed Γ 0) (siteVertex ((R.rayRef a.1 a.2).getD X)) + 1,
    seqPos ϕ (LocatedBasis.indexed Γ 0) (siteVertex ((R.rayRef a.1 a.2).getD X)))

theorem rayRef_raysRelated {rel : Term signature → Term signature → Prop}
    {R R' : RawConstellation signature} (h : RawConstellation.RaysRelated rel R R') (i t : Nat) :
    (R.rayRef i t = none ∧ R'.rayRef i t = none) ∨
      ∃ v v', R.rayRef i t = some v ∧ R'.rayRef i t = some v' ∧ rel v v' := by
  unfold RawConstellation.rayRef
  rcases h i with ⟨hR, hR'⟩ | ⟨s, s', hR, hR', m, f, f', rfl, rfl, hff⟩
  · rw [hR, hR']
    exact .inl ⟨rfl, rfl⟩
  · rw [hR, hR']
    by_cases ht : t < m
    · simp only [ht, ↓reduceDIte]
      exact .inr ⟨_, _, rfl, rfl, hff _⟩
    · simp [ht]

namespace ProofStructure

variable {n : Nat} {p : ProofStructure n}

section Bridge

variable (hwf : p.WellFormed = true) (hcut : p.cuts = []) {label : Fin n → Formula}
  (hty : p.WellTyped label = true) {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)
  (ϕ : Switching) {Φ Ψ Φ' Ψ' : RawConstellation signature}
  (hΦ : p.test? (p.switchingOf ϕ) = some Φ) (hΨ : p.testVehicle? = some Ψ)
  (hΦ' : p.stableTest? (p.switchingOf ϕ) = some Φ') (hΨ' : p.stableVehicle? = some Ψ')

include hwf hcut hty hΓ hΦ' hΨ' in
/-- **A ray of the stable test and vehicle**, by side. -/
theorem stableUnion_ray {a : Nat × Nat} {v : Term signature}
    (h : (Φ'.disjointUnion Ψ').rayRef a.1 a.2 = some v) :
    (a.1 % 2 = 0 ∧ TestRayClass Γ v ∧ ∃ s, Φ' (a.1 / 2) = some s ∧ (∃ j, StarIn ϕ Γ j s) ∧
        ∃ k : Fin s.1, s.2 k = v) ∨
      (a.1 % 2 = 1 ∧ ∃ x, v = stableRay true (.address x)) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases ha : a.1 % 2 = 0
  · simp only [ha, ↓reduceIte] at h
    obtain ⟨s, hs, k, -, rfl⟩ := rayRef_some h
    have hst := stableTest_star hwf hcut hty hΓ ϕ hΦ' hs
    exact .inl ⟨ha, hst.1 k, s, hs, hst.2, k, rfl⟩
  · simp only [ha, ↓reduceIte] at h
    obtain ⟨s, hs, k, -, rfl⟩ := rayRef_some h
    exact .inr ⟨by omega, stableVehicle_ray hΨ' hs k⟩

include hwf hcut hty hΓ hΦ' hΨ' in
/-- **A selected ray of the stable test and vehicle is at a site.** -/
theorem stableUnion_site {a : Nat × Nat} {v : Term signature}
    (h : (Φ'.disjointUnion Ψ').rayRef a.1 a.2 = some v) (hv : HasSelectedColour selectStable v) :
    ∃ b ℓ, v = stableRay b ℓ := by
  rcases stableUnion_ray hwf hcut hty hΓ ϕ hΦ' hΨ' h with
    ⟨-, (⟨x, rfl, -⟩ | ⟨b, u, rfl⟩ | hn), -⟩ | ⟨-, x, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact absurd hv hn
  · exact ⟨_, _, rfl⟩

include hwf hcut hty hΓ hΦ' hΨ' in
/-- **An external ray goes to itself**, in `V ⊎ Test(⊢ Γ)^ϕ`. -/
theorem bridgeRef_rayRef {a : Nat × Nat} {v : Term signature}
    (h : (Φ'.disjointUnion Ψ').rayRef a.1 a.2 = some v) (hv : HasSelectedColour selectStable v)
    (hI : ¬ HasSelectedColour selectPosition v) :
    (Ψ'.disjointUnion (switchingTest Γ ϕ)).rayRef (bridgeRef ϕ Γ (Φ'.disjointUnion Ψ') a).1
      (bridgeRef ϕ Γ (Φ'.disjointUnion Ψ') a).2 = some v := by
  have h' := h
  rcases stableUnion_ray hwf hcut hty hΓ ϕ hΦ' hΨ' h with
    ⟨ha, (⟨x, rfl, hx⟩ | ⟨b, u, rfl⟩ | hn), -⟩ | ⟨ha, x, rfl⟩
  · have e : a.1 % 2 ≠ 1 := by omega
    simp only [bridgeRef, e, ↓reduceIte, h', Option.getD_some, siteVertex_stableRay,
      StableSite.vertex]
    rw [RawConstellation.rayRef_disjointUnion]
    simp only [show (2 * seqStar ϕ (LocatedBasis.indexed Γ 0) x + 1) % 2 = 1 by omega,
      show (2 * seqStar ϕ (LocatedBasis.indexed Γ 0) x + 1) / 2 =
        seqStar ϕ (LocatedBasis.indexed Γ 0) x by omega, Nat.one_ne_zero, ↓reduceIte]
    exact switchingTest_rayRef ϕ hx
  · exact absurd (hasSelectedColour_stableRay.mpr (selectPosition_colour.mpr ⟨u, rfl⟩)) hI
  · exact absurd hv hn
  · simp only [bridgeRef, ha, ↓reduceIte]
    rw [RawConstellation.rayRef_disjointUnion] at h' ⊢
    simp only [show (a.1 - 1) % 2 = 0 by omega, show (a.1 - 1) / 2 = a.1 / 2 by omega,
      ↓reduceIte]
    have hne : ¬ a.1 % 2 = 0 := by omega
    simp only [hne, ↓reduceIte] at h'
    exact h'

include hwf hcut hty hΦ hΨ hΦ' hΨ' in
/-- **The internal links of the stable test make no cycle**: they are the `c`-links of the
library's test (`ProofStructure.test?_dependencyAcyclic`), ray for ray. -/
theorem stableUnion_positionAcyclic :
    DependencyAcyclic (Φ'.disjointUnion Ψ') selectPosition := by
  have hnamed := named_of_wellTyped hwf hty
  have hrel := (stable_union hwf hcut hΦ hΨ hΦ' hΨ').2.2
  have side : ∀ (c : Nat × Nat) (u : Term signature), (Φ.disjointUnion Ψ).rayRef c.1 c.2 = some u →
      HasSelectedColour selectC u → c.1 % 2 = 0 := fun c u hc hu => by
    by_cases hodd : c.1 % 2 = 0
    · exact hodd
    · rw [RawConstellation.rayRef_disjointUnion] at hc
      simp only [hodd, ↓reduceIte] at hc
      obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hc
      obtain ⟨t, ht, he⟩ := vehicleWith?_rays hΨ r
      rw [he] at hu
      rcases hu with hc | ⟨_, hi⟩
      · exact absurd (show Colour.t.symbol = Colour.c.symbol from hc) (by decide)
      · exact (PlainTerm.not_hasSelectedColour ht hi).elim
  have hC : DependencyAcyclic (Φ.disjointUnion Ψ) selectC := by
    refine RefMap.dependencyAcyclic (f := fun a => (a.1 / 2, a.2)) (g := fun i => i / 2)
      ⟨fun a v ha hv => ?_, fun _ _ _ _ => rfl, fun a b v w ha hv hb hw hab => ?_⟩
      (test?_dependencyAcyclic hwf hcut hΦ)
    · have hside := side a v ha hv
      rw [RawConstellation.rayRef_disjointUnion] at ha
      simp only [hside, ↓reduceIte] at ha
      exact ha
    · have h₁ := side a v ha hv
      have h₂ := side b w hb hw
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (by omega) hab.2
  refine DependencyAcyclic.of_linkedRefs (fun a b v' w' ha hb hd => ?_) hC
  rcases rayRef_raysRelated hrel a.1 a.2 with ⟨-, h⟩ | ⟨v, v₁, hv, hv₁, hrv⟩
  · rw [h] at ha; cases ha
  rcases rayRef_raysRelated hrel b.1 b.2 with ⟨-, h⟩ | ⟨w, w₁, hw, hw₁, hrw⟩
  · rw [h] at hb; cases hb
  rw [ha] at hv₁
  cases hv₁
  rw [hb] at hw₁
  cases hw₁
  have hd' : Dual selectCT v w :=
    (RayStable.dual_iff hwf hcut hnamed hrv hrw).mpr (hd.mono selectPosition_le)
  have hcray : ∀ {u u' : Term signature}, p.RayStable u u' →
      HasSelectedColour selectPosition u' → HasSelectedColour selectC u := by
    intro u u' hr hu
    cases hr with
    | address b v c π _ =>
        obtain ⟨w, hw⟩ := selectPosition_colour.mp (hasSelectedColour_stableRay.mp hu)
        cases hw
    | position b w _ => exact Or.inl rfl
    | root w _ => exact absurd (hu.mono selectPosition_le) (not_selected_vertexTerm _)
  exact ⟨v, w, hv, hw, hcray hrv hd.1, hcray hrw hd.2.1, hd'.2.2⟩

include hwf hcut hty hΓ hΦ hΨ hΦ' hΨ' in
/-- **The stable test and vehicle contract into the vehicle and the located test**: each
component of the switched syntax forest, a tree of position links, goes to its star of
`Test(⊢ Γ)^ϕ`, and each atom's address ray `−s_x(X)` to that star's leaf ray `−s_x(X)`. -/
theorem stable_contraction :
    Contraction (Φ'.disjointUnion Ψ') selectStable selectPosition
      (Ψ'.disjointUnion (switchingTest Γ ϕ)) selectStable (bridgeRef ϕ Γ (Φ'.disjointUnion Ψ'))
      (bridgeStar ϕ Γ (Φ'.disjointUnion Ψ')) := by
  have hnamed := named_of_wellTyped hwf hty
  have hsite := fun {a} {v} => @stableUnion_site _ _ hwf hcut _ hty _ hΓ ϕ _ _ hΦ' hΨ' a v
  have hray := fun {a} {v} => @stableUnion_ray _ _ hwf hcut _ hty _ hΓ ϕ _ _ hΦ' hΨ' a v
  -- the vertex star of an even reference
  have hstar_even : ∀ (a : Nat × Nat) (v : Term signature),
      (Φ'.disjointUnion Ψ').rayRef a.1 a.2 = some v → a.1 % 2 = 0 →
        bridgeStar ϕ Γ (Φ'.disjointUnion Ψ') a =
          2 * seqStar ϕ (LocatedBasis.indexed Γ 0) (siteVertex v) + 1 := by
    intro a v ha he
    simp only [bridgeStar, show a.1 % 2 ≠ 1 by omega, ↓reduceIte, ha, Option.getD_some]
  refine
    { closed := fun a b v w ha hb hd hv => ?_
      internal_acyclic := stableUnion_positionAcyclic hwf hcut hty ϕ hΦ hΨ hΦ' hΨ'
      link := fun a b v w ha hb hd hv => ⟨v, w, ?_, ?_, hd⟩
      star := fun a _ _ _ _ => by unfold bridgeRef bridgeStar; split <;> rfl
      same := fun a b v w ha hb hv hw hab => ?_
      inside := fun a b v w ha hb hd hv => ?_
      inj := fun a b a₀ b₀ v w v₀ w₀ ha hb ha₀ hb₀ hda hdb hva hwb hab => ?_ }
  · obtain ⟨b₁, ℓ, rfl⟩ := hsite ha hd.1
    obtain ⟨b₂, ℓ', rfl⟩ := hsite hb hd.2.1
    obtain ⟨-, -, -, rfl⟩ := dual_stableRay_iff.mp hd
    exact hasSelectedColour_stableRay.mpr (hasSelectedColour_stableRay.mp hv)
  · exact bridgeRef_rayRef hwf hcut hty hΓ ϕ hΦ' hΨ' ha hd.1 hv
  · obtain ⟨b₁, ℓ, rfl⟩ := hsite ha hd.1
    obtain ⟨b₂, ℓ', rfl⟩ := hsite hb hd.2.1
    obtain ⟨-, -, -, rfl⟩ := dual_stableRay_iff.mp hd
    exact bridgeRef_rayRef hwf hcut hty hΓ ϕ hΦ' hΨ' hb hd.2.1 hv
  · rcases hray ha with ⟨hae, -, s, hs, ⟨j, hj⟩, k, hk⟩ | ⟨hao, -⟩
    · rcases hray hb with ⟨hbe, -, s', hs', -, k', hk'⟩ | ⟨hbo, -⟩
      · rw [hab, hs'] at hs
        cases hs
        rw [hstar_even a v ha hae, hstar_even b w hb hbe, ← hk, ← hk', hj k (hk ▸ hv),
          hj k' (hk' ▸ hw)]
      · omega
    · simp only [bridgeStar, show b.1 % 2 = 1 by omega, ↓reduceIte, hab]
  · obtain ⟨b₁, ℓ, rfl⟩ := hsite ha hd.1
    obtain ⟨b₂, ℓ', rfl⟩ := hsite hb hd.2.1
    obtain ⟨-, -, -, rfl⟩ := dual_stableRay_iff.mp hd
    obtain ⟨u, rfl⟩ := selectPosition_colour.mp (hasSelectedColour_stableRay.mp hv)
    have even : ∀ (c : Nat × Nat) (b : Bool),
        (Φ'.disjointUnion Ψ').rayRef c.1 c.2 = some (stableRay b (.position u)) → c.1 % 2 = 0 :=
      fun c b hc => by
        rcases hray hc with ⟨he, -⟩ | ⟨-, x, hx⟩
        · exact he
        · cases (stableRay_inj hx).2
    rw [hstar_even a _ ha (even a _ ha), hstar_even b _ hb (even b _ hb), siteVertex_stableRay,
      siteVertex_stableRay]
  · have hext : ∀ (c : Nat × Nat) (u : Term signature),
        (Φ'.disjointUnion Ψ').rayRef c.1 c.2 = some u → HasSelectedColour selectStable u →
          ¬ HasSelectedColour selectPosition u →
            (Ψ'.disjointUnion (switchingTest Γ ϕ)).rayRef (bridgeRef ϕ Γ (Φ'.disjointUnion Ψ') c).1
              (bridgeRef ϕ Γ (Φ'.disjointUnion Ψ') c).2 = some u :=
      fun c u hc hu hI => bridgeRef_rayRef hwf hcut hty hΓ ϕ hΦ' hΨ' hc hu hI
    have hwb' : ¬ HasSelectedColour selectPosition w := hwb
    by_cases hao : a.1 % 2 = 1
    · by_cases hbo : b.1 % 2 = 1
      · simp only [bridgeRef, hao, hbo, ↓reduceIte, Prod.mk.injEq] at hab
        exact Prod.ext (by omega) hab.2
      · simp only [bridgeRef, hao, hbo, ↓reduceIte, Prod.mk.injEq] at hab
        omega
    · by_cases hbo : b.1 % 2 = 1
      · simp only [bridgeRef, hao, hbo, ↓reduceIte, Prod.mk.injEq] at hab
        omega
      · have e := (hext a v ha hda.1 hva).symm.trans (hab ▸ hext b w hb hdb.1 hwb')
        cases e
        have hlin : (Φ'.disjointUnion Ψ').AtMostOnePartner selectStable :=
          (stable_linearPair hwf hcut hnamed hΦ hΨ hΦ' hΨ').linear
        rw [RawConstellation.atMostOnePartner_iff_refs] at hlin
        exact hlin a₀ a b v₀ v v ha₀ ha hb hda.symm hda.symm

include hwf hcut hty hΓ in
/-- **Acyclicity with a located switching test gives a switching graph without cycle**: for a
well-formed, well-typed, cut-free structure with conclusions `Γ` and stable vehicle `V`, if
`V ⊎ Test(⊢ Γ)^ϕ` is acyclic, then the switching graph of the structure's par links that `ϕ`
gives (`ProofStructure.switchingOf`) has no cycle. -/
theorem not_hasCycle_of_switchingTest {V : RawConstellation signature}
    (hV : p.stableVehicle? = some V)
    (hacyc : DependencyAcyclic (V.disjointUnion (switchingTest Γ ϕ)) selectStable) :
    ¬ (p.switching (p.switchingOf ϕ)).HasCycle := by
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  obtain ⟨Φ', hΦ', -⟩ := stableTest?_of_test? hwf hcut hΦ
  have hnamed := named_of_wellTyped hwf hty
  have hstable := (stable_contraction hwf hcut hty hΓ ϕ hΦ hΨ hΦ' hV).dependencyAcyclic hacyc
  have hrel := (stable_union hwf hcut hΦ hΨ hΦ' hV).2.2
  have hCT : DependencyAcyclic (Φ.disjointUnion Ψ) selectCT := by
    refine DependencyAcyclic.of_linkedRefs (fun a b v w ha hb hd => ?_) hstable
    rcases rayRef_raysRelated hrel a.1 a.2 with ⟨h, -⟩ | ⟨v₁, v', hv₁, hv', hrv⟩
    · rw [h] at ha; cases ha
    rcases rayRef_raysRelated hrel b.1 b.2 with ⟨h, -⟩ | ⟨w₁, w', hw₁, hw', hrw⟩
    · rw [h] at hb; cases hb
    rw [ha] at hv₁
    cases hv₁
    rw [hb] at hw₁
    cases hw₁
    exact ⟨v', w', hv', hw', (RayStable.dual_iff hwf hcut hnamed hrv hrw).mp hd⟩
  exact (dependencyAcyclic_iff_not_hasCycle hwf hcut hΦ hΨ).mp hCT

include hwf hcut hty hΓ in
/-- **Acyclicity with every located switching test gives `CorrectMIX`**: the bridge from #307's
tests to the library's Danos–Regnier criterion, for a well-formed, well-typed, cut-free
structure with conclusions `Γ` and stable vehicle `V`. -/
theorem correctMIX_of_switchingTests {V : RawConstellation signature}
    (hV : p.stableVehicle? = some V)
    (hacyc : ∀ ϕ : Switching, DependencyAcyclic (V.disjointUnion (switchingTest Γ ϕ)) selectStable) :
    p.CorrectMIX = true := by
  refine correctMIX_iff.mpr ⟨hwf, fun c hc => ?_⟩
  obtain ⟨ϕ, rfl⟩ := exists_switchingOf hwf hcut hty hc
  exact not_hasCycle_of_switchingTest hwf hcut hty hΓ ϕ hV (hacyc ϕ)

end Bridge

end ProofStructure

/-! ## Blind to labels: the skeleton of a formula -/

/-- **The connective skeleton of a formula**: every atom and negated atom becomes `X₀`. -/
def Formula.skeleton : Formula → Formula
  | .atom _ => .atom 0
  | .negAtom _ => .atom 0
  | .tensor a b => .tensor a.skeleton b.skeleton
  | .par a b => .par a.skeleton b.skeleton

theorem testRoot_skeleton (ϕ : Switching) :
    ∀ (A : Formula) (w : SequentVertex), testRoot ϕ A.skeleton w = testRoot ϕ A w
  | .atom _, _ => rfl
  | .negAtom _, _ => rfl
  | .tensor a b, w => by
      simp only [Formula.skeleton, testRoot, testRoot_skeleton ϕ a, testRoot_skeleton ϕ b]
  | .par a b, w => by
      simp only [Formula.skeleton, testRoot, testRoot_skeleton ϕ a, testRoot_skeleton ϕ b]

theorem testRest_skeleton (ϕ : Switching) :
    ∀ (A : Formula) (w : SequentVertex), testRest ϕ A.skeleton w = testRest ϕ A w
  | .atom _, _ => rfl
  | .negAtom _, _ => rfl
  | .tensor a b, w => by
      simp only [Formula.skeleton, testRest, testRest_skeleton ϕ a, testRest_skeleton ϕ b]
  | .par a b, w => by
      simp only [Formula.skeleton, testRest, testRoot_skeleton ϕ a, testRoot_skeleton ϕ b,
        testRest_skeleton ϕ a, testRest_skeleton ϕ b]

theorem conclusionsTest_skeleton (ϕ : Switching) :
    ∀ (Γ : List Formula) (k : Nat),
      conclusionsTest ϕ (LocatedBasis.indexed (Γ.map Formula.skeleton) k) =
        conclusionsTest ϕ (LocatedBasis.indexed Γ k)
  | [], _ => rfl
  | C :: Γ, k => by
      simp only [List.map_cons, LocatedBasis.indexed, conclusionsTest, locatedTest,
        testRoot_skeleton, testRest_skeleton, conclusionsTest_skeleton ϕ Γ (k + 1)]

/-- **The located tests of two sequents with one skeleton are equal**: the tests see neither atoms
nor their polarities. -/
theorem switchingTest_skeleton (ϕ : Switching) {Γ Δ : List Formula}
    (h : Γ.map Formula.skeleton = Δ.map Formula.skeleton) : switchingTest Γ ϕ = switchingTest Δ ϕ := by
  unfold switchingTest
  rw [← conclusionsTest_skeleton ϕ Γ, h, conclusionsTest_skeleton]

/-! ## Membership gives `CorrectMIX` -/

namespace LocatedBasis

variable (Ω : LocatedBasis linearBase)

/-- **Located structural correctness** (a reconstruction toward the structural half of ES2022 Thm
6.11; not that theorem): for a well-formed, well-typed, cut-free proof-structure with conclusions
`Γ` and stable vehicle `V`, under the atomic test condition at the leaves of `Γ`, if `V` lies in
`⟦⊢ Γ⟧` then the structure is `CorrectMIX`. By #310's `vehicle_switchingTest_acyclic` and the
contraction `ProofStructure.correctMIX_of_switchingTests`. -/
theorem correctMIX_of_mem {n : Nat} {p : ProofStructure n} (hwf : p.WellFormed = true)
    (hcut : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)
    (h : ∀ c ∈ indexed Γ 0, Ω.AtomicTests c.1 (c.2, [])) {V : RawConstellation signature}
    (hV : p.stableVehicle? = some V) (hmem : (Ω.sequent Γ).carrier V) : p.CorrectMIX = true :=
  ProofStructure.correctMIX_of_switchingTests hwf hcut hty hΓ hV
    (Ω.vehicle_switchingTest_acyclic Γ h hmem)

/-- **For a basis with the atomic test condition**, membership of the stable vehicle gives
`CorrectMIX`. -/
theorem correctMIX_of_mem_of_condition (hΩ : Ω.AtomicTestCondition) {n : Nat}
    {p : ProofStructure n} (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) {V : RawConstellation signature}
    (hV : p.stableVehicle? = some V) (hmem : (Ω.sequent Γ).carrier V) : p.CorrectMIX = true :=
  ProofStructure.correctMIX_of_switchingTests hwf hcut hty hΓ hV
    (Ω.vehicle_switchingTest_acyclic_of_condition hΩ Γ hmem)

/-- **Blind to labels**: for a basis with the atomic test condition, a stable vehicle in the
interpretation of any sequent `⊢ Γ` with the skeleton of the structure's conclusions `Δ` gives
`CorrectMIX`, whatever the atoms of `Γ` and `Δ` and their polarities. So this is MLL+MIX
structural correctness of the linking, not typed completeness: it does not ask the axioms to
match atoms. -/
theorem correctMIX_of_mem_skeleton (hΩ : Ω.AtomicTestCondition) {n : Nat}
    {p : ProofStructure n} (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ Δ : List Formula}
    (hΔ : p.conclusions.map label = Δ)
    (hsk : Γ.map Formula.skeleton = Δ.map Formula.skeleton) {V : RawConstellation signature}
    (hV : p.stableVehicle? = some V) (hmem : (Ω.sequent Γ).carrier V) : p.CorrectMIX = true :=
  ProofStructure.correctMIX_of_switchingTests hwf hcut hty hΔ hV fun ϕ =>
    switchingTest_skeleton ϕ hsk ▸ Ω.vehicle_switchingTest_acyclic_of_condition hΩ Γ hmem ϕ

/-- **The contrapositive**: the stable vehicle of a structure that is not `CorrectMIX` lies in
no interpretation `⟦⊢ Γ⟧` of a sequent with its conclusions' skeleton, over a basis with the
atomic test condition. -/
theorem not_mem_of_not_correctMIX (hΩ : Ω.AtomicTestCondition) {n : Nat}
    {p : ProofStructure n} (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ Δ : List Formula}
    (hΔ : p.conclusions.map label = Δ)
    (hsk : Γ.map Formula.skeleton = Δ.map Formula.skeleton) {V : RawConstellation signature}
    (hV : p.stableVehicle? = some V) (hc : p.CorrectMIX = false) : ¬ (Ω.sequent Γ).carrier V :=
  fun hmem => by
    rw [Ω.correctMIX_of_mem_skeleton hΩ hwf hcut hty hΔ hsk hV hmem] at hc
    cases hc

end LocatedBasis

end TranscendentalSyntax.MLL
