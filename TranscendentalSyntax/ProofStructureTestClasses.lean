import TranscendentalSyntax.Behaviours
import TranscendentalSyntax.PartialExecutionTrees
import TranscendentalSyntax.ProofStructureTestCuts
import TranscendentalSyntax.ProofStructureTestTrees
import TranscendentalSyntax.SequentTestCorrespondence

/-!
# Lemma 5.2 and Lemma 5.12 for the tests, counting classes

The thesis's §69.4 reads `Φ₁ ⊥¹ Φ₂` as `|AEx_C(Φ₁ ⊎ Φ₂)| = 1` with an execution that keeps
one entry for each producing class (§52.3): it counts classes (`OrthogonalOneClasses`,
`OrthogonalFinClasses`, #204). Its Lemma 69.8, ES2022's Lemma 5.2, says that orthogonality is
invariant under execution, and ES2022's Lemma 5.12, that a constellation is in a behaviour
exactly when its execution is. Counting classes both fail in general: the repaired Lemma 3.17
loses multiplicities (#192). #220 shows that it keeps them when every component for the
executed colours is a tree with unique partners, and #221 that the components of a test are
trees. This module puts the two together for the tests of well-formed proof-structures, with
or without cuts (#135, comment 6361688848, PR (c)).

- **Beside a constellation with no ray for `B`** (general). When `Ψ` has no ray with a
  colour in `B`, every link of `Φ ⊎ Ψ` for `B` is a link of `Φ`, at even indices. So bounded
  support, unique partners, renaming links and acyclicity pass from `Φ` to `Φ ⊎ Ψ`
  (`RawConstellation.SupportBelow.disjointUnion`,
  `RawConstellation.UniquePartners.disjointUnion`,
  `RawConstellation.RenamingLinked.disjointUnion`, `DependencyAcyclic.disjointUnion`), and
  with acyclicity every component of the union is a tree (#207). These are the hypotheses
  that #220 asks of the union.
- **Counting classes through the execution** (general). The correct saturated classes are
  the occurrences of the execution (`rayInjectiveExecutionRaw_occurrences`), so equivalent
  executions give corresponding classes (`classBijection_of_executionEquiv`), and the
  readings that count classes agree (`RawConstellation.FiniteClasses.iff_of_executionEquivalent`,
  `RawConstellation.SingleClass.iff_of_executionEquivalent`). Hence Lemma 5.12 counting
  classes, under Lemma 5.2's identity as equivalent executions
  (`lemma5_12_orthogonalFinClasses_of_executions`, `lemma5_12_orthogonalOneClasses_of_tests`,
  and the like), through #218's behaviours.
- **Lemma 5.2's instance (ii), counting classes**
  (`ProofStructure.test_vehicle_executionRaw_presentationEquivalent_withCuts`): for a
  well-formed structure, its test `Φ` for a switching and the vehicle `Ψ = +t.Φ^ax_S`,
  `Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` are equivalent presentations, multiplicities included,
  `Ex` executing for `{±c} ∪ {±t}`. It is #220's union theorem for correct diagrams, for
  `B = {±c}` and `A = {±t}`: the union has bounded support and unique partners for `{±c}`,
  its diagrams are correct by the absorbed links (`ProofStructureTestCuts`), and its
  components are trees, since the test's are (#203, #221) and the vehicle has no `c`-ray
  (#198). So `Φ ⊥ Ψ` exactly when `Ex(Φ) ⊥ Ψ`, either way round, for `⊥^fin` and `⊥^1`
  counting classes (`ProofStructure.test_vehicle_orthogonalFinClasses_iff_withCuts`,
  `ProofStructure.vehicle_test_orthogonalOneClasses_iff_withCuts`, and the like). #224's
  statements without cuts (`ProofStructure.test_vehicle_executionRaw_presentationEquivalent`,
  and the like) are their case `p.cuts = []`.
- **Instance (i) against instance (ii), counting classes**
  (`ProofStructure.sequentTest_test_orthogonalFinClasses_iff`,
  `ProofStructure.sequentTest_test_orthogonalOneClasses_iff`): for a cut-free well-typed
  structure whose conclusions are labelled by `Γ`, `Test(⊢ Γ)^ϕ ⊎ Φ_adapters` is orthogonal
  to the vehicle exactly when the structure's test is. #217's recolouring up to the
  renaming of roots gives a bijection of the classes (#205's `acrossBijection`), and #217's
  equivalence of presentations matches the renamed test with the sequent's.
- **Lemma 5.12 counting classes, for the tests**
  (`ProofStructure.test_lemma5_12_orthogonalFinClasses_withCuts`,
  `ProofStructure.test_lemma5_12_orthogonalOneClasses_withCuts`): the behaviour `{Ψ}^⊥` of
  the vehicle contains the test exactly when it contains its execution.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`, for well-formed
proof-structures; instance (i) also needs the typing, and no cuts. ES2022's Lemma 5.2 and
Lemma 5.12, read counting classes as the thesis's §69.4 and Lemma 69.8 do, hold for these
tests, though not in general (#192): the tests' components are trees. The sequent's test
against its own execution counting classes, through the renamed test's acyclicity, is in
`SequentTestClasses`; `⊥^R`'s transfer and Prop 5.9 itself are in `LogicalCorrectness`.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Beside a constellation with no ray for `B` -/

section Union

variable {Φ Ψ : RawConstellation σ} {B : Bool → Nat → Prop}

/-- A ray of `Φ ⊎ Ψ` at an even index, as a ray of `Φ`. -/
private def rayOfEven {k : Nat} (r : IndexedRay (Φ.disjointUnion Ψ) k) (hk : k % 2 = 0) :
    IndexedRay Φ (k / 2) :=
  r.relabel (RawConstellation.disjointUnion_of_even Φ Ψ hk).symm

/-- **A ray of the union with a colour in `B` is at an even index**, when `Ψ` has none. -/
private theorem even_of_selected (h' : Ψ.NoSelectedRay B) {k : Nat}
    (r : IndexedRay (Φ.disjointUnion Ψ) k) (hr : HasSelectedColour B r.value) : k % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · exact hk
  · exact (h' (r.relabel (RawConstellation.disjointUnion_of_odd Φ Ψ hk).symm) hr).elim

/-- **Bounded support passes to the union.** -/
theorem RawConstellation.SupportBelow.disjointUnion {N M : Nat} (hΦ : Φ.SupportBelow N)
    (hΨ : Ψ.SupportBelow M) : (Φ.disjointUnion Ψ).SupportBelow (2 * N + 2 * M + 1) := by
  intro k hk
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have := hΦ (k / 2) (by rw [← RawConstellation.disjointUnion_of_even Φ Ψ h]; exact hk)
    omega
  · have := hΨ (k / 2) (by rw [← RawConstellation.disjointUnion_of_odd Φ Ψ h]; exact hk)
    omega

/-- **Unique partners pass to the union** when `Ψ` has no ray for `B`: a ray for `B` and its
partners are all rays of `Φ`. -/
theorem RawConstellation.UniquePartners.disjointUnion (hup : Φ.UniquePartners B)
    (h' : Ψ.NoSelectedRay B) : (Φ.disjointUnion Ψ).UniquePartners B := by
  intro k r hr
  obtain ⟨j, s, hd, huniq⟩ := hup (rayOfEven r (even_of_selected h' r hr)) hr
  refine ⟨2 * j, s.inLeft Ψ, hd, fun j' s' hd' => ?_⟩
  have hj' := even_of_selected h' s' hd'.2.1
  obtain ⟨hj, hidx⟩ := huniq (j' / 2) (rayOfEven s' hj') hd'
  exact ⟨by omega, hidx⟩

/-- **Renaming links pass to the union** when `Ψ` has no ray for `B`. -/
theorem RawConstellation.RenamingLinked.disjointUnion (hlink : Φ.RenamingLinked B)
    (h' : Ψ.NoSelectedRay B) : (Φ.disjointUnion Ψ).RenamingLinked B :=
  fun s s' hd => hlink (rayOfEven s (even_of_selected h' s hd.1))
    (rayOfEven s' (even_of_selected h' s' hd.2.1)) hd

/-- A link of the union for `B`, as a link of `Φ`. -/
private def edgeOfEven (h' : Ψ.NoSelectedRay B) (d : DependencyEdge (Φ.disjointUnion Ψ) B) :
    DependencyEdge Φ B where
  source := d.source / 2
  target := d.target / 2
  left := rayOfEven d.left (even_of_selected h' d.left d.dual.1)
  right := rayOfEven d.right (even_of_selected h' d.right d.dual.2.1)
  dual := d.dual

/-- A traversal of a link of the union, as one of `Φ`. -/
private def dartOfEven (h' : Ψ.NoSelectedRay B) (t : DependencyDart (Φ.disjointUnion Ψ) B) :
    DependencyDart Φ B :=
  ⟨edgeOfEven h' t.link, t.reverse⟩

private theorem dartOfEven_tail (h' : Ψ.NoSelectedRay B)
    (t : DependencyDart (Φ.disjointUnion Ψ) B) : (dartOfEven h' t).tail = t.tail / 2 := by
  unfold dartOfEven DependencyDart.tail
  cases t.reverse <;> rfl

private theorem dartOfEven_head (h' : Ψ.NoSelectedRay B)
    (t : DependencyDart (Φ.disjointUnion Ψ) B) : (dartOfEven h' t).head = t.head / 2 := by
  unfold dartOfEven DependencyDart.head
  cases t.reverse <;> rfl

private theorem dartOfEven_tailPosition (h' : Ψ.NoSelectedRay B)
    (t : DependencyDart (Φ.disjointUnion Ψ) B) :
    (dartOfEven h' t).tailPosition = t.tailPosition := by
  unfold dartOfEven DependencyDart.tailPosition
  cases t.reverse <;> rfl

private theorem dartOfEven_headPosition (h' : Ψ.NoSelectedRay B)
    (t : DependencyDart (Φ.disjointUnion Ψ) B) :
    (dartOfEven h' t).headPosition = t.headPosition := by
  unfold dartOfEven DependencyDart.headPosition
  cases t.reverse <;> rfl

private theorem dart_tail_even (h' : Ψ.NoSelectedRay B)
    (t : DependencyDart (Φ.disjointUnion Ψ) B) : t.tail % 2 = 0 := by
  unfold DependencyDart.tail
  cases t.reverse
  · exact even_of_selected h' t.link.left t.link.dual.1
  · exact even_of_selected h' t.link.right t.link.dual.2.1

private theorem dart_head_even (h' : Ψ.NoSelectedRay B)
    (t : DependencyDart (Φ.disjointUnion Ψ) B) : t.head % 2 = 0 := by
  unfold DependencyDart.head
  cases t.reverse
  · exact even_of_selected h' t.link.right t.link.dual.2.1
  · exact even_of_selected h' t.link.left t.link.dual.1

/-- **A non-backtracking walk in the union is one in `Φ`.** -/
private theorem walkOfEven (h' : Ψ.NoSelectedRay B) {t l : DependencyDart (Φ.disjointUnion Ψ) B}
    (w : DependencyWalk t l) : DependencyWalk (dartOfEven h' t) (dartOfEven h' l) := by
  induction w with
  | single t => exact .single _
  | @cons t u l chain forward _ ih =>
      refine .cons ?_ ?_ ih
      · rw [dartOfEven_tail, dartOfEven_head, chain]
      · rintro ⟨h₁, h₂, h₃, h₄⟩
        apply forward
        rw [dartOfEven_tail, dartOfEven_head] at h₁ h₃
        rw [dartOfEven_tailPosition, dartOfEven_headPosition] at h₂ h₄
        have := dart_tail_even h' u
        have := dart_head_even h' t
        have := dart_head_even h' u
        have := dart_tail_even h' t
        exact ⟨by omega, h₂, by omega, h₄⟩

/-- **Acyclicity passes to the union** when `Ψ` has no ray for `B`: a closed
non-backtracking walk in the union would be one in `Φ`. -/
theorem DependencyAcyclic.disjointUnion (hacyc : DependencyAcyclic Φ B)
    (h' : Ψ.NoSelectedRay B) : DependencyAcyclic (Φ.disjointUnion Ψ) B := by
  intro t l w heq
  apply hacyc _ _ (walkOfEven h' w)
  rw [dartOfEven_head, dartOfEven_tail, heq]

end Union

/-! ## Counting classes through the execution -/

section Classes

variable {Φ Φ' : RawConstellation σ} {A A' : Bool → Nat → Prop}

/-- **Finitely many classes, along a bijection of the classes.** -/
theorem RawConstellation.FiniteClasses.of_classBijection
    (b : IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A)
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ') A'))
    (h : Φ.FiniteClasses A) : Φ'.FiniteClasses A' := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L.map b.forward, fun d => ?_⟩
  rw [← b.rightInv d]
  exact List.mem_map_of_mem (hL (b.backward d))

/-- **Exactly one class, along a bijection of the classes.** -/
theorem RawConstellation.SingleClass.of_classBijection
    (b : IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A)
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ') A'))
    (h : Φ.SingleClass A) : Φ'.SingleClass A' := by
  obtain ⟨d, hd⟩ := h
  refine ⟨b.forward d, fun d' => ?_⟩
  rw [← b.rightInv d', hd (b.backward d')]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **Equivalent executions have corresponding classes**: the classes are the occurrences of
the execution (`rayInjectiveExecutionRaw_occurrences`). -/
noncomputable def classBijection_of_executionEquiv
    (e : (rayInjectiveExecutionRaw hMGU Φ A).PresentationEquiv
      (rayInjectiveExecutionRaw hMGU Φ' A')) :
    IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A)
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ') A') :=
  (rayInjectiveExecutionRaw_occurrences hMGU (Φ := Φ) (A := A)).symm.trans
    (e.occurrence.trans (rayInjectiveExecutionRaw_occurrences hMGU (Φ := Φ') (A := A')))

/-- **Finitely many classes together**, when the executions are equivalent presentations. -/
theorem RawConstellation.FiniteClasses.iff_of_executionEquivalent
    (h : (rayInjectiveExecutionRaw hMGU Φ A).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU Φ' A')) :
    Φ.FiniteClasses A ↔ Φ'.FiniteClasses A' := by
  obtain ⟨e⟩ := h
  exact ⟨RawConstellation.FiniteClasses.of_classBijection (classBijection_of_executionEquiv hMGU e),
    RawConstellation.FiniteClasses.of_classBijection
      (classBijection_of_executionEquiv hMGU e).symm⟩

/-- **Exactly one class together**, when the executions are equivalent presentations. -/
theorem RawConstellation.SingleClass.iff_of_executionEquivalent
    (h : (rayInjectiveExecutionRaw hMGU Φ A).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU Φ' A')) :
    Φ.SingleClass A ↔ Φ'.SingleClass A' := by
  obtain ⟨e⟩ := h
  exact ⟨RawConstellation.SingleClass.of_classBijection (classBijection_of_executionEquiv hMGU e),
    RawConstellation.SingleClass.of_classBijection
      (classBijection_of_executionEquiv hMGU e).symm⟩

end Classes

/-! ## Lemma 5.12, counting classes -/

section Behaviours

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {S : Bool → Nat → Prop}

/-- **Lemma 5.2's identity, as equivalent executions, makes a test see `Φ` and `Ψ` alike**,
for `⊥^fin` counting classes. -/
theorem orthogonalFinClasses_iff_of_executions {Φ Ψ Φ' : RawConstellation σ}
    (h : (rayInjectiveExecutionRaw hMGU (Ψ.disjointUnion Φ') S).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Φ') S)) :
    OrthogonalFinClasses S Φ' Φ ↔ OrthogonalFinClasses S Φ' Ψ := by
  rw [orthogonalFinClasses_comm S Φ' Φ, orthogonalFinClasses_comm S Φ' Ψ]
  exact (RawConstellation.FiniteClasses.iff_of_executionEquivalent hMGU h).symm

/-- **The same for `⊥^1` counting classes.** -/
theorem orthogonalOneClasses_iff_of_executions {Φ Ψ Φ' : RawConstellation σ}
    (h : (rayInjectiveExecutionRaw hMGU (Ψ.disjointUnion Φ') S).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Φ') S)) :
    OrthogonalOneClasses S Φ' Φ ↔ OrthogonalOneClasses S Φ' Ψ := by
  rw [orthogonalOneClasses_comm S Φ' Φ, orthogonalOneClasses_comm S Φ' Ψ]
  exact (RawConstellation.SingleClass.iff_of_executionEquivalent hMGU h).symm

/-- **Lemma 5.12 for `⊥^fin` counting classes, under Lemma 5.2's identity**: if `Ex(Ψ ⊎ Φ′)`
and `Ex(Φ ⊎ Φ′)` are equivalent presentations for every test `Φ′` of `T`, `Φ` is in the
behaviour `T^⊥` exactly when `Ψ` is. -/
theorem lemma5_12_orthogonalFinClasses_of_executions {T : PreBehaviour σ}
    {Φ Ψ : RawConstellation σ}
    (h : ∀ Φ', T Φ' → (rayInjectiveExecutionRaw hMGU (Ψ.disjointUnion Φ') S).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Φ') S)) :
    PreBehaviour.orthogonal (OrthogonalFinClasses S) T Φ ↔
      PreBehaviour.orthogonal (OrthogonalFinClasses S) T Ψ :=
  PreBehaviour.mem_orthogonal_iff fun Φ' hΦ' =>
    orthogonalFinClasses_iff_of_executions hMGU (h Φ' hΦ')

/-- **Lemma 5.12 for `⊥^1` counting classes, under Lemma 5.2's identity.** -/
theorem lemma5_12_orthogonalOneClasses_of_executions {T : PreBehaviour σ}
    {Φ Ψ : RawConstellation σ}
    (h : ∀ Φ', T Φ' → (rayInjectiveExecutionRaw hMGU (Ψ.disjointUnion Φ') S).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Φ') S)) :
    PreBehaviour.orthogonal (OrthogonalOneClasses S) T Φ ↔
      PreBehaviour.orthogonal (OrthogonalOneClasses S) T Ψ :=
  PreBehaviour.mem_orthogonal_iff fun Φ' hΦ' =>
    orthogonalOneClasses_iff_of_executions hMGU (h Φ' hΦ')

/-- **Lemma 5.12 for `⊥^fin` counting classes, in ES2022's form**: for a behaviour `A`, under
Lemma 5.2's identity for every test of `A`, every member of `A^⊥`. -/
theorem lemma5_12_orthogonalFinClasses_of_tests {A : PreBehaviour σ}
    (hA : PreBehaviour.IsBehaviour (OrthogonalFinClasses S) A) {Φ Ψ : RawConstellation σ}
    (h : ∀ Φ', PreBehaviour.orthogonal (OrthogonalFinClasses S) A Φ' →
      (rayInjectiveExecutionRaw hMGU (Ψ.disjointUnion Φ') S).PresentationEquivalent
        (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Φ') S)) :
    A Φ ↔ A Ψ :=
  PreBehaviour.mem_iff_of_tests (fun Φ₁ Φ₂ h₁₂ => (orthogonalFinClasses_comm S Φ₁ Φ₂).mp h₁₂) hA
    fun Φ' hΦ' => orthogonalFinClasses_iff_of_executions hMGU (h Φ' hΦ')

/-- **Lemma 5.12 for `⊥^1` counting classes, in ES2022's form.** -/
theorem lemma5_12_orthogonalOneClasses_of_tests {A : PreBehaviour σ}
    (hA : PreBehaviour.IsBehaviour (OrthogonalOneClasses S) A) {Φ Ψ : RawConstellation σ}
    (h : ∀ Φ', PreBehaviour.orthogonal (OrthogonalOneClasses S) A Φ' →
      (rayInjectiveExecutionRaw hMGU (Ψ.disjointUnion Φ') S).PresentationEquivalent
        (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Φ') S)) :
    A Φ ↔ A Ψ :=
  PreBehaviour.mem_iff_of_tests (fun Φ₁ Φ₂ h₁₂ => (orthogonalOneClasses_comm S Φ₁ Φ₂).mp h₁₂) hA
    fun Φ' hΦ' => orthogonalOneClasses_iff_of_executions hMGU (h Φ' hΦ')

end Behaviours

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat} {p : ProofStructure n}

namespace ProofStructure

/-- **The vehicle has bounded support**: it is the constellation of a list of stars. -/
theorem vehicleWith?_supportBelow {k : Colour} {Ψ : RawConstellation signature}
    (h : p.vehicleWith? k = some Ψ) : ∃ N, Ψ.SupportBelow N := by
  unfold vehicleWith? at h
  cases hm : p.axioms.mapM (p.axiomStarWith? k) with
  | none =>
      rw [hm] at h
      cases h
  | some L =>
      rw [hm] at h
      cases h
      refine ⟨L.length, fun i hi => Nat.lt_of_not_le fun hle => ?_⟩
      change (L[i]?).isSome = true at hi
      rw [List.getElem?_eq_none hle] at hi
      exact absurd hi (by decide)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Lemma 5.2's instance (ii), counting classes, cuts allowed**: for a well-formed
proof-structure, its test `Φ` for a switching and the vehicle `Ψ = +t.Φ^ax_S`,
`Ex(Ex(Φ) ⊎ Ψ)` and `Ex(Φ ⊎ Ψ)` are equivalent presentations, multiplicities included, `Ex`
executing for `{±c} ∪ {±t}`. #224's route, through #220's union theorem for correct
diagrams: the union's diagrams are correct by the absorbed links, and its components are
trees since the test's are. -/
theorem test_vehicle_executionRaw_presentationEquivalent_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {Φ Ψ : RawConstellation signature}
    (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ) :
    (rayInjectiveExecutionRaw hMGU ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ)
        selectCT).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Ψ) selectCT) := by
  have h' : Ψ.NoSelectedRay selectC := testVehicle?_noSelectedRay hΨ
  obtain ⟨N, hN⟩ := test?_supportBelow hΦ
  obtain ⟨M, hM⟩ := vehicleWith?_supportBelow hΨ
  have h220 := rayInjectiveExecutionRaw_expansion_disjointUnion_ofTrees_of_diagramsCorrect hMGU
    (test?_objective hΦ) (vehicleWith?_objective hΨ) selectT_opClosed selectC_opClosed
    (fun b f ht hc => selectC_selectT_disjoint b f hc ht) (test?_renamesSelected_withCuts hΦ) h'
    (hN.disjointUnion hM)
    (RawConstellation.UniquePartners.disjointUnion (test?_uniquePartners_withCuts hwf hΦ) h')
    ((test?_absorbedLinked hΦ).disjointUnion h' (testVehicle?_not_cutRay hΨ)).diagramsCorrect
    (fun o => ((test?_dependencyAcyclic_withCuts hwf hΦ).disjointUnion h').treeComponent _ o.val)
  have hswap : (fun b f => selectT b f ∨ selectC b f) = selectCT :=
    funext fun _ => funext fun _ => propext or_comm
  rw [hswap] at h220
  obtain ⟨e₁⟩ := h220
  obtain ⟨e₀⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectCT)
    ((rayInjectiveExecutionRaw_reselect hMGU (test?_sameLinks hΦ)).disjointUnion
      (RawConstellation.PresentationEquiv.refl Ψ))
  exact ⟨e₀.trans e₁⟩

/-- **Lemma 5.2's instance (ii), counting classes, without cuts**: the case `p.cuts = []` of
`test_vehicle_executionRaw_presentationEquivalent_withCuts`. -/
theorem test_vehicle_executionRaw_presentationEquivalent (hwf : p.WellFormed = true)
    (_hcut : p.cuts = []) {choices : List Bool} {Φ Ψ : RawConstellation signature}
    (hΦ : p.test? choices = some Φ) (hΨ : p.testVehicle? = some Ψ) :
    (rayInjectiveExecutionRaw hMGU ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ)
        selectCT).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (Φ.disjointUnion Ψ) selectCT) :=
  test_vehicle_executionRaw_presentationEquivalent_withCuts hMGU hwf hΦ hΨ

/-- **So the test beside the vehicle and its execution beside the vehicle have finitely many
classes together**, cuts allowed. -/
theorem test_vehicle_finiteClasses_iff_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ).FiniteClasses selectCT ↔
      (Φ.disjointUnion Ψ).FiniteClasses selectCT :=
  RawConstellation.FiniteClasses.iff_of_executionEquivalent hMGU
    (test_vehicle_executionRaw_presentationEquivalent_withCuts hMGU hwf hΦ hΨ)

/-- **Finitely many classes together**, without cuts. -/
theorem test_vehicle_finiteClasses_iff (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ).FiniteClasses selectCT ↔
      (Φ.disjointUnion Ψ).FiniteClasses selectCT :=
  test_vehicle_finiteClasses_iff_withCuts hMGU hwf hΦ hΨ

/-- **And exactly one class together**, cuts allowed. -/
theorem test_vehicle_singleClass_iff_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ).SingleClass selectCT ↔
      (Φ.disjointUnion Ψ).SingleClass selectCT :=
  RawConstellation.SingleClass.iff_of_executionEquivalent hMGU
    (test_vehicle_executionRaw_presentationEquivalent_withCuts hMGU hwf hΦ hΨ)

/-- **Exactly one class together**, without cuts. -/
theorem test_vehicle_singleClass_iff (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    ((rayInjectiveExecutionRaw hMGU Φ selectCT).disjointUnion Ψ).SingleClass selectCT ↔
      (Φ.disjointUnion Ψ).SingleClass selectCT :=
  test_vehicle_singleClass_iff_withCuts hMGU hwf hΦ hΨ

/-- **Lemma 5.2 for `⊥^fin` counting classes, for a test against its vehicle**, cuts
allowed. -/
theorem test_vehicle_orthogonalFinClasses_iff_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalFinClasses selectCT Φ Ψ ↔
      OrthogonalFinClasses selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT) Ψ :=
  (test_vehicle_finiteClasses_iff_withCuts hMGU hwf hΦ hΨ).symm

/-- **Lemma 5.2 for `⊥^fin` counting classes, for a test against its vehicle**, without
cuts: `Φ ⊥^fin Ψ` exactly when `Ex(Φ) ⊥^fin Ψ`. -/
theorem test_vehicle_orthogonalFinClasses_iff (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalFinClasses selectCT Φ Ψ ↔
      OrthogonalFinClasses selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT) Ψ :=
  test_vehicle_orthogonalFinClasses_iff_withCuts hMGU hwf hΦ hΨ

/-- **Lemma 5.2 for `⊥^1` counting classes, for a test against its vehicle**, cuts
allowed. -/
theorem test_vehicle_orthogonalOneClasses_iff_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalOneClasses selectCT Φ Ψ ↔
      OrthogonalOneClasses selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT) Ψ :=
  (test_vehicle_singleClass_iff_withCuts hMGU hwf hΦ hΨ).symm

/-- **Lemma 5.2 for `⊥^1` counting classes, for a test against its vehicle**, without
cuts. -/
theorem test_vehicle_orthogonalOneClasses_iff (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalOneClasses selectCT Φ Ψ ↔
      OrthogonalOneClasses selectCT (rayInjectiveExecutionRaw hMGU Φ selectCT) Ψ :=
  test_vehicle_orthogonalOneClasses_iff_withCuts hMGU hwf hΦ hΨ

/-- **The same for the vehicle against the test**, by symmetry, for `⊥^fin` counting
classes, cuts allowed. -/
theorem vehicle_test_orthogonalFinClasses_iff_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalFinClasses selectCT Ψ Φ ↔
      OrthogonalFinClasses selectCT Ψ (rayInjectiveExecutionRaw hMGU Φ selectCT) := by
  rw [orthogonalFinClasses_comm selectCT Ψ Φ,
    orthogonalFinClasses_comm selectCT Ψ (rayInjectiveExecutionRaw hMGU Φ selectCT)]
  exact test_vehicle_orthogonalFinClasses_iff_withCuts hMGU hwf hΦ hΨ

/-- **The same for the vehicle against the test**, for `⊥^fin` counting classes, without
cuts. -/
theorem vehicle_test_orthogonalFinClasses_iff (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalFinClasses selectCT Ψ Φ ↔
      OrthogonalFinClasses selectCT Ψ (rayInjectiveExecutionRaw hMGU Φ selectCT) :=
  vehicle_test_orthogonalFinClasses_iff_withCuts hMGU hwf hΦ hΨ

/-- **The same for the vehicle against the test**, by symmetry, for `⊥^1` counting classes,
cuts allowed. -/
theorem vehicle_test_orthogonalOneClasses_iff_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalOneClasses selectCT Ψ Φ ↔
      OrthogonalOneClasses selectCT Ψ (rayInjectiveExecutionRaw hMGU Φ selectCT) := by
  rw [orthogonalOneClasses_comm selectCT Ψ Φ,
    orthogonalOneClasses_comm selectCT Ψ (rayInjectiveExecutionRaw hMGU Φ selectCT)]
  exact test_vehicle_orthogonalOneClasses_iff_withCuts hMGU hwf hΦ hΨ

/-- **The same for the vehicle against the test**, for `⊥^1` counting classes, without
cuts. -/
theorem vehicle_test_orthogonalOneClasses_iff (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    OrthogonalOneClasses selectCT Ψ Φ ↔
      OrthogonalOneClasses selectCT Ψ (rayInjectiveExecutionRaw hMGU Φ selectCT) :=
  vehicle_test_orthogonalOneClasses_iff_withCuts hMGU hwf hΦ hΨ

/-- **Lemma 5.12 for `⊥^fin` counting classes, for the tests**, cuts allowed: the behaviour
`{Ψ}^⊥` of the vehicle contains the test `Φ` exactly when it contains `Ex(Φ)`. -/
theorem test_lemma5_12_orthogonalFinClasses_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = Ψ) Φ ↔
      PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = Ψ)
        (rayInjectiveExecutionRaw hMGU Φ selectCT) := by
  refine lemma5_12_orthogonalFinClasses_of_executions hMGU ?_
  rintro _ rfl
  exact test_vehicle_executionRaw_presentationEquivalent_withCuts hMGU hwf hΦ hΨ

/-- **Lemma 5.12 for `⊥^fin` counting classes, for the tests**, without cuts: the behaviour
`{Ψ}^⊥` of the vehicle contains the test `Φ` exactly when it contains `Ex(Φ)`. -/
theorem test_lemma5_12_orthogonalFinClasses (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = Ψ) Φ ↔
      PreBehaviour.orthogonal (OrthogonalFinClasses selectCT) (fun Φ' => Φ' = Ψ)
        (rayInjectiveExecutionRaw hMGU Φ selectCT) :=
  test_lemma5_12_orthogonalFinClasses_withCuts hMGU hwf hΦ hΨ

/-- **Lemma 5.12 for `⊥^1` counting classes, for the tests**, cuts allowed. -/
theorem test_lemma5_12_orthogonalOneClasses_withCuts (hwf : p.WellFormed = true)
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = Ψ) Φ ↔
      PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = Ψ)
        (rayInjectiveExecutionRaw hMGU Φ selectCT) := by
  refine lemma5_12_orthogonalOneClasses_of_executions hMGU ?_
  rintro _ rfl
  exact test_vehicle_executionRaw_presentationEquivalent_withCuts hMGU hwf hΦ hΨ

/-- **Lemma 5.12 for `⊥^1` counting classes, for the tests**, without cuts. -/
theorem test_lemma5_12_orthogonalOneClasses (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    {choices : List Bool} {Φ Ψ : RawConstellation signature} (hΦ : p.test? choices = some Φ)
    (hΨ : p.testVehicle? = some Ψ) :
    PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = Ψ) Φ ↔
      PreBehaviour.orthogonal (OrthogonalOneClasses selectCT) (fun Φ' => Φ' = Ψ)
        (rayInjectiveExecutionRaw hMGU Φ selectCT) :=
  test_lemma5_12_orthogonalOneClasses_withCuts hMGU hwf hΦ hΨ

/-- **Instance (i) against instance (ii), counting classes**: for a cut-free well-typed
structure whose conclusions are labelled by `Γ`, a switching `ϕ` of `ST(⊢ Γ)` and its switching
of the structure's par links, `Test(⊢ Γ)^ϕ ⊎ Φ_adapters` beside the vehicle and the structure's
test beside the vehicle have finitely many classes together. #217's recolouring up to the
renaming of roots gives a bijection of their classes (#205's `acrossBijection`), and #217's
equivalence of presentations matches the renamed test with the sequent's test and its
adapters. -/
theorem sequentTest_test_finiteClasses_iff (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    (((sequentTest Γ ϕ).disjointUnion A).disjointUnion V).FiniteClasses selectCT ↔
      (R.disjointUnion V).FiniteClasses selectCT := by
  obtain ⟨e⟩ := renamedTest_presentationEquivalent hwf hcf hty hΓ ϕ hR hA
  have e' := e.disjointUnion (RawConstellation.PresentationEquiv.refl V)
  have b := RayInjectiveCorrectSaturatedDiagram.acrossBijection
    (testVehicle_recolouringUpTo hwf hcf hty hR hV).toLinkCorrespondence
  rw [testVehicle_mapRays hwf hcf hV] at b
  exact ⟨fun h => RawConstellation.FiniteClasses.of_classBijection b.symm
      (RawConstellation.FiniteClasses.of_presentationEquiv e'.symm h),
    fun h => RawConstellation.FiniteClasses.of_presentationEquiv e'
      (RawConstellation.FiniteClasses.of_classBijection b h)⟩

/-- **And exactly one class together.** -/
theorem sequentTest_test_singleClass_iff (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    (((sequentTest Γ ϕ).disjointUnion A).disjointUnion V).SingleClass selectCT ↔
      (R.disjointUnion V).SingleClass selectCT := by
  obtain ⟨e⟩ := renamedTest_presentationEquivalent hwf hcf hty hΓ ϕ hR hA
  have e' := e.disjointUnion (RawConstellation.PresentationEquiv.refl V)
  have b := RayInjectiveCorrectSaturatedDiagram.acrossBijection
    (testVehicle_recolouringUpTo hwf hcf hty hR hV).toLinkCorrespondence
  rw [testVehicle_mapRays hwf hcf hV] at b
  exact ⟨fun h => RawConstellation.SingleClass.of_classBijection b.symm
      (RawConstellation.SingleClass.of_presentationEquiv e'.symm h),
    fun h => RawConstellation.SingleClass.of_presentationEquiv e'
      (RawConstellation.SingleClass.of_classBijection b h)⟩

/-- **So the sequent's test with its adapters is `⊥^fin` to the vehicle exactly when the
structure's test is**, counting classes. -/
theorem sequentTest_test_orthogonalFinClasses_iff (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    OrthogonalFinClasses selectCT ((sequentTest Γ ϕ).disjointUnion A) V ↔
      OrthogonalFinClasses selectCT R V :=
  sequentTest_test_finiteClasses_iff hwf hcf hty hΓ ϕ hR hA hV

/-- **And `⊥^1` to the vehicle exactly when the structure's test is**, counting classes. -/
theorem sequentTest_test_orthogonalOneClasses_iff (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) (ϕ : SequentVertex → Bool)
    {R A V : RawConstellation signature} (hR : p.test? (p.switchingOf ϕ) = some R)
    (hA : p.adapters? = some A) (hV : p.testVehicle? = some V) :
    OrthogonalOneClasses selectCT ((sequentTest Γ ϕ).disjointUnion A) V ↔
      OrthogonalOneClasses selectCT R V :=
  sequentTest_test_singleClass_iff hwf hcf hty hΓ ϕ hR hA hV

end ProofStructure

end TranscendentalSyntax.MLL
