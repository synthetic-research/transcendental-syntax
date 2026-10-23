import Calibration.CorrectionGraphsExamples
import Calibration.ProofStructureTestExistenceExamples
import Calibration.ProofStructureTestUnionExamples
import TranscendentalSyntax.StellarCorrectness

/-!
# The stellar correctness criterion on five structures

Calibrations of `StellarCorrectness` (#135's T4: ES2022 Thm 4.31 and Cor 4.32).

- **`⊢ X⊥ ⅋ X` passes** (`parAxiom_passes`): from its MLL-correctness alone, each of its tests
  has one class, whose entry is the root. That is #225's hand computation, by the general
  theorem.
- **ES2022 Figure 29 fails** (`figure29_fails`, `figure29_fails_entries`): it is not MLL-correct.
- **Two axioms side by side** (#237's `mix`) are MLL+MIX-correct, so their test has finitely
  many classes (`mix_orthogonalFinClasses`), but not MLL-correct, so it fails
  (`mix_fails`).
- **`⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)` passes** (`tensorUnderPar_passes`), with `⊥^R` in both readings
  (`tensorUnderPar_orthogonalRoots`) and the vehicle's behaviour containing each test and its
  execution (`tensorUnderPar_mem`). That is the positive executed nested fixture #230's review
  asked for.
- **In this reconstruction, Cor 4.32's first point fails on sets of entries, without cuts**
  (`cor4_32_first_point_fails_on_sets`). This is the ray-injective execution; for ES2022's
  execution over every correct saturated diagram (Def 2.27) it is not shown.
  `detached`, labelled `⊢ Y⊥, Y ⅋ (X ⊗ X⊥)`, has the
  axioms `(0, 1)` and `(2, 3)`, the tensor `4 = 0 ⊗ 1` and the par `5 = 2 ⅋ 4`. Switched to keep
  `2`, its switching graph has the cycle `0, 1, 4`, detached from the conclusions
  (`detached_not_forest`). So its test has infinitely many classes
  (`detached_not_orthogonalFinClasses`), yet finitely many entries (`detached_orthogonalFin`):
  the cycle's component is closed (`bad_closed`), so its classes all have the entry `[]`, and
  the conclusions' component is a tree (`good_tree`).
  - The components are found by finite checks. The union's stars fall in two sets closed under
    links (`closed_of_ok`, `occ_cases`), read through each ray's shape (`shape`): linked rays
    differ only in the polarity of their head colour (`det_dual`).
  - The conclusions' component is acyclic by #221's oriented criterion on its stars alone
    (`good_acyclic`), each link's positive end being its negative ray (`detPos`).

Scope: the ray-injective reconstruction of ES2022's execution, with entries under `hMGU`.
-/

namespace TranscendentalSyntax.MLL.StellarCorrectnessExamples

open SourceStellar ProofStructure

/-! ## Shapes of rays -/

/-- **A term's heads, read depth first**: `(some b, f)` for a colour of polarity `b` and symbol
`f`, `(none, f)` for a plain symbol, and `none` for a variable. The rays of a test and its
vehicle have the one variable `X`, so a ray is determined by its shape. -/
def shape : Term signature → List (Option (Option Bool × Nat))
  | .var _ => [none]
  | .app (.plain f) args => some (none, f) :: (List.finRange _).flatMap fun i => shape (args i)
  | .app (.colour b f _) args =>
      some (some b, f) :: (List.finRange _).flatMap fun i => shape (args i)

/-- The shape of the ray with the opposite polarity at its head. -/
def flipShape : List (Option (Option Bool × Nat)) → List (Option (Option Bool × Nat))
  | some (some b, f) :: rest => some (some (!b), f) :: rest
  | l => l

/-- The shape starts with the colour `c` or `t`: the ray has a colour in `{±c, ±t}`. -/
def selectedShape : List (Option (Option Bool × Nat)) → Bool
  | some (some _, f) :: _ => f == 0 || f == 4
  | _ => false

/-- The shape starts with a negative colour. -/
def negShape : List (Option (Option Bool × Nat)) → Bool
  | some (some false, _) :: _ => true
  | _ => false

theorem shape_colouredWith (k : Colour) (b : Bool) (t : Term signature) :
    shape (colouredWith k b t) = some (some b, k.symbol) :: shape t := by
  cases k <;> simp [shape, colouredWith, Colour.symbol, Head.arity, Head.underlying, signature,
    List.finRange]

theorem negShape_flip {l : List (Option (Option Bool × Nat))} (h : selectedShape l = true) :
    negShape (flipShape l) = !negShape l := by
  match l, h with
  | some (some b, _) :: _, _ => cases b <;> rfl

theorem selected_of_shape {t : Term signature} (h : selectedShape (shape t) = true) :
    HasSelectedColour selectCT t := by
  match t, h with
  | .app (.colour b f _) args, h =>
      left
      simp only [shape, selectedShape, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr h
  | .app (.plain f) args, h => simp [shape, selectedShape] at h
  | .var _, h => simp [shape, selectedShape] at h

/-! ## A sub-net with a cycle, detached by a par -/

/-- **`⊢ Y⊥, Y ⅋ (X ⊗ X⊥)`**: the axioms `(0, 1)` and `(2, 3)`, the tensor `4 = 0 ⊗ 1` and the
par `5 = 2 ⅋ 4`, with no cut. The tensor of an axiom's two ends is a cycle `0, 1, 4`. Switched to
keep the par's left premise `2`, the par detaches the cycle from the conclusions. -/
def detached : ProofStructure 6 where
  live := [0, 1, 2, 3, 4, 5]
  axioms := [(0, 1), (2, 3)]
  tensors := [⟨4, 0, 1⟩]
  pars := [⟨5, 2, 4⟩]
  cuts := []

theorem detached_wellFormed : detached.WellFormed = true := by decide

theorem detached_cutFree : detached.cuts = [] := rfl

/-- The labels `X`, `X⊥`, `Y`, `Y⊥`, `X ⊗ X⊥` and `Y ⅋ (X ⊗ X⊥)`. -/
def detachedLabel (v : Fin 6) : Formula :=
  if v.val = 0 then .atom 0 else if v.val = 1 then .negAtom 0 else if v.val = 2 then .atom 1
  else if v.val = 3 then .negAtom 1 else if v.val = 4 then .tensor (.atom 0) (.negAtom 0)
  else .par (.atom 1) (.tensor (.atom 0) (.negAtom 0))

theorem detached_wellTyped : detached.WellTyped detachedLabel = true := by decide

theorem detached_conclusions : detached.conclusions = [3, 5] := by decide

/-- **The switching graph that keeps `2` has the cycle**, so it is no forest; the structure is
not MLL+MIX-correct. -/
theorem detached_not_forest : (detached.switching [false]).forest = false := by decide

theorem detached_not_correctMIX : detached.CorrectMIX = false := by decide

/-- The atoms' stars of the test. -/
def detAtoms : List (RawStar signature) :=
  (detached.axiomEnds.mapM detached.atomTestStar?).getD []

/-- The test's stars, for the switching that keeps `2`. -/
def detTestStars : List (RawStar signature) := detached.testStars [false] detAtoms

/-- The vehicle's stars. -/
def detVehicleStars : List (RawStar signature) :=
  (detached.axioms.mapM (detached.axiomStarWith? .t)).getD []

theorem detached_test : detached.test? [false] = some (RawConstellation.ofList detTestStars) :=
  rfl

theorem detached_vehicle :
    detached.testVehicle? = some (RawConstellation.ofList detVehicleStars) :=
  rfl

/-- The union: the test's stars at `0, 2, …, 16`, the vehicle's at `1` and `3`. -/
abbrev detU : RawConstellation signature :=
  (RawConstellation.ofList detTestStars).disjointUnion (RawConstellation.ofList detVehicleStars)

theorem detU_supportBelow : detU.SupportBelow 24 := union_supportBelow

/-- **Linked rays of the union have one shape, but for the polarity of their head colour, which
is `c` or `t`** (#237's `union_dual`). -/
theorem det_dual {i j : Nat} (r : IndexedRay detU i) (s : IndexedRay detU j)
    (h : Dual selectCT r.value s.value) :
    selectedShape (shape r.value) = true ∧ shape s.value = flipShape (shape r.value) := by
  rcases union_dual detached_wellFormed detached_cutFree detached_test detached_vehicle r s h with
      ⟨b, w, hr, hs, -, -⟩ | ⟨b, v, c, π, -, hr, hs, -, -⟩
  · rw [hr, hs, coloured, coloured, shape_colouredWith, shape_colouredWith]
    exact ⟨rfl, rfl⟩
  · rw [hr, hs, shape_colouredWith, shape_colouredWith]
    exact ⟨rfl, rfl⟩

/-- The stars of the conclusions' component: the atoms `2` and `3`, the second vehicle star,
the par's main star, and the conclusions' stars. -/
def good : List Nat := [3, 4, 6, 10, 14, 16]

/-- The stars of the detached component: the atoms `0` and `1`, the first vehicle star, the
tensor's star, and the par's detached star. -/
def bad : List Nat := [0, 1, 2, 8, 12]

/-- Links from a star of `K` stay in `K`, ray by ray. -/
def closedOK (K : List Nat) (j k : Nat) : Bool :=
  match detU j, detU k with
  | some st, some st' => (List.finRange st.1).all fun a => (List.finRange st'.1).all fun b =>
      !(selectedShape (shape (st.2 a)) && shape (st'.2 b) == flipShape (shape (st.2 a))) ||
        K.contains k
  | _, _ => true

theorem closedOK_good : ∀ j ∈ good, ∀ k < 24, closedOK good j k = true := by decide +kernel

theorem closedOK_bad : ∀ j ∈ bad, ∀ k < 24, closedOK bad j k = true := by decide +kernel

/-- **`good` and `bad` are closed under links.** -/
theorem closed_of_ok {K : List Nat} (hK : ∀ j ∈ K, ∀ k < 24, closedOK K j k = true) :
    ∀ {i j : Nat}, i ∈ K → detU.Linked selectCT i j → j ∈ K := by
  intro i j hi ⟨r, s, hd⟩
  obtain ⟨hsel, hflip⟩ := det_dual r s hd
  have hok := hK i hi j (detU_supportBelow j s.isSome)
  obtain ⟨st, hst⟩ : ∃ st, detU i = some st := Option.isSome_iff_exists.mp r.isSome
  obtain ⟨st', hst'⟩ : ∃ st', detU j = some st' := Option.isSome_iff_exists.mp s.isSome
  obtain ⟨a, ha, -⟩ := r.value_of_found hst
  obtain ⟨b, hb, -⟩ := s.value_of_found hst'
  unfold closedOK at hok
  rw [hst, hst'] at hok
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, List.contains_iff_mem, beq_eq_false_iff_ne, ne_eq] at hok
  rw [ha] at hsel
  rw [ha, hb] at hflip
  rcases hok a b with (h | h) | h
  · rw [hsel] at h
    cases h
  · exact absurd hflip h
  · exact h

/-- Every star of the union is in `good` or in `bad`. -/
def occOK (i : Nat) : Bool :=
  match detU i with
  | some _ => good.contains i || bad.contains i
  | none => true

theorem occOK_all : ∀ i < 24, occOK i = true := by decide +kernel

theorem occ_cases {i : Nat} (hi : (detU i).isSome) : i ∈ good ∨ i ∈ bad := by
  have hok := occOK_all i (detU_supportBelow i hi)
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hi
  unfold occOK at hok
  rw [hst] at hok
  simpa only [Bool.or_eq_true, List.contains_iff_mem] using hok

/-- **The positive end of a link**: the ray with the negative colour. -/
def detPos (r : Term signature) : Prop := negShape (shape r) = true

theorem good_oriented : (detU.restrict good).Oriented selectCT detPos := by
  intro i j r s h
  obtain ⟨hsel, hflip⟩ := det_dual r.unrestrict s.unrestrict h
  change negShape (shape r.unrestrict.value) = true ↔ ¬ negShape (shape s.unrestrict.value) = true
  rw [hflip, negShape_flip hsel]
  cases negShape (shape r.unrestrict.value) <;> simp

/-- Every star of `good` has at most one negative ray. -/
def onePosOK (i : Nat) : Bool :=
  match detU i with
  | some st => (List.finRange st.1).all fun a => (List.finRange st.1).all fun b =>
      !(negShape (shape (st.2 a)) && negShape (shape (st.2 b))) || decide (a = b)
  | none => true

theorem onePosOK_good : ∀ i ∈ good, onePosOK i = true := by decide +kernel

theorem good_atMostOnePositive : (detU.restrict good).AtMostOnePositive selectCT detPos := by
  intro i r s _ _ hr hs
  have hok := onePosOK_good i r.mem_of_restrict
  obtain ⟨st, hst⟩ : ∃ st, detU i = some st := Option.isSome_iff_exists.mp r.unrestrict.isSome
  obtain ⟨a, ha, hai⟩ := r.unrestrict.value_of_found hst
  obtain ⟨b, hb, hbi⟩ := s.unrestrict.value_of_found hst
  unfold onePosOK at hok
  rw [hst] at hok
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_true_eq] at hok
  have hr' : negShape (shape (st.2 a)) = true := by
    rw [← ha]
    exact hr
  have hs' : negShape (shape (st.2 b)) = true := by
    rw [← hb]
    exact hs
  rcases hok a b with (h | h) | h
  · rw [hr'] at h
    cases h
  · rw [hs'] at h
    cases h
  · exact hai.symm.trans ((congrArg Fin.val h).trans hbi)

/-- Each star of `good`, by its distance from the vehicle's star along the steps up. -/
def detRank : Nat → Nat
  | 16 => 3 | 10 => 2 | 14 => 2 | 4 => 1 | 6 => 1
  | _ => 0

/-- A step up from a negative ray of a star of `good` lowers the rank. -/
def rankOK (i j : Nat) : Bool :=
  match detU i, detU j with
  | some st, some st' => (List.finRange st.1).all fun a => (List.finRange st'.1).all fun b =>
      !(negShape (shape (st.2 a)) && selectedShape (shape (st.2 a)) &&
          shape (st'.2 b) == flipShape (shape (st.2 a))) || decide (detRank j < detRank i)
  | _, _ => true

theorem rankOK_good : ∀ i ∈ good, ∀ j ∈ good, rankOK i j = true := by decide +kernel

theorem good_upAcyclic : (detU.restrict good).UpAcyclic selectCT detPos := by
  refine RawConstellation.upAcyclic_of_rank detRank fun {x y k} hstep => ?_
  obtain ⟨r, s, hr, hd, -⟩ := hstep
  obtain ⟨hsel, hflip⟩ := det_dual r.unrestrict s.unrestrict hd
  have hok := rankOK_good x r.mem_of_restrict y s.mem_of_restrict
  obtain ⟨st, hst⟩ : ∃ st, detU x = some st := Option.isSome_iff_exists.mp r.unrestrict.isSome
  obtain ⟨st', hst'⟩ : ∃ st', detU y = some st' := Option.isSome_iff_exists.mp s.unrestrict.isSome
  obtain ⟨a, ha, -⟩ := r.unrestrict.value_of_found hst
  obtain ⟨b, hb, -⟩ := s.unrestrict.value_of_found hst'
  unfold rankOK at hok
  rw [hst, hst'] at hok
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq] at hok
  have hr' : negShape (shape (st.2 a)) = true := by
    rw [← ha]
    exact hr
  rw [ha] at hsel
  rw [ha, hb] at hflip
  rcases hok a b with ((h | h) | h) | h
  · rw [hr'] at h
    cases h
  · rw [hsel] at h
    cases h
  · exact absurd hflip h
  · exact h

/-- **The conclusions' component is acyclic**, by #221's oriented criterion on the stars of
`good`, with unique partners there since `good` is closed under links. -/
theorem good_acyclic : DependencyAcyclic (detU.restrict good) selectCT :=
  RawConstellation.UniquePartners.dependencyAcyclic_of_oriented
    (RawConstellation.UniquePartners.restrict_of_closed
      (test_vehicle_uniquePartners detached_wellFormed detached_cutFree detached_test
        detached_vehicle) (closed_of_ok closedOK_good))
    good_oriented good_atMostOnePositive good_upAcyclic

/-- **A component at a star of `good` is a tree.** -/
theorem good_tree {o : Nat} (ho : o ∈ good) : detU.TreeComponent selectCT 24 o :=
  RawConstellation.treeComponent_of_subset good_acyclic
    (RawConstellation.component_subset_of_closed (closed_of_ok closedOK_good) ho)

/-- Every ray of a star of `bad` has the colour `c` or `t`. -/
def selOK (i : Nat) : Bool :=
  match detU i with
  | some st => (List.finRange st.1).all fun a => selectedShape (shape (st.2 a))
  | none => true

theorem selOK_bad : ∀ i ∈ bad, selOK i = true := by decide +kernel

/-- **A component at a star of `bad` is closed**: no free ray. -/
theorem bad_closed {o : Nat} (ho : o ∈ bad) : detU.ClosedComponent selectCT 24 o := by
  intro j hj r
  have hok := selOK_bad j
    (RawConstellation.component_subset_of_closed (closed_of_ok closedOK_bad) ho j hj)
  obtain ⟨st, hst⟩ : ∃ st, detU j = some st := Option.isSome_iff_exists.mp r.isSome
  obtain ⟨a, ha, -⟩ := r.value_of_found hst
  unfold selOK at hok
  rw [hst] at hok
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hok
  rw [ha]
  exact selected_of_shape (hok a)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Finitely many entries, counted as a set**: every component that is not a tree is closed
(`orthogonalFin_iff_closedComponents`). The detached cycle's classes, infinitely many, all have
the entry `[]`. -/
theorem detached_orthogonalFin :
    OrthogonalFin hMGU selectCT (RawConstellation.ofList detTestStars)
      (RawConstellation.ofList detVehicleStars) :=
  (orthogonalFin_iff_closedComponents hMGU detached_wellFormed detached_cutFree detached_test
    detached_vehicle detU_supportBelow).mpr fun o hnt => by
      rcases occ_cases o.property with hg | hb
      · exact absurd (good_tree hg) hnt
      · exact bad_closed hb

/-- **But the dependency graph is not acyclic** (#234's Lemma 4.28) ... -/
theorem detached_not_acyclic : ¬ DependencyAcyclic detU selectCT := fun h => by
  have := (dependencyAcyclic_iff_forest detached_wellFormed detached_cutFree detached_test
    detached_vehicle).mp h
  rw [detached_not_forest] at this
  exact Bool.false_ne_true this

/-- **... and the classes are infinitely many** (Cor 4.32's first point counting classes). -/
theorem detached_not_orthogonalFinClasses :
    ¬ OrthogonalFinClasses selectCT (RawConstellation.ofList detTestStars)
      (RawConstellation.ofList detVehicleStars) := fun h => by
  have := (forest_iff_orthogonalFinClasses detached_wellFormed detached_cutFree detached_test
    detached_vehicle).mpr h
  rw [detached_not_forest] at this
  exact Bool.false_ne_true this

/-- **ES2022 Cor 4.32's first point fails on sets of entries, without cuts**: a well-formed,
well-typed, cut-free structure and a switching whose graph `S^ϕ` has a cycle, while the
execution of the test beside its vehicle has finitely many entries. It holds counting classes. -/
theorem cor4_32_first_point_fails_on_sets :
    ∃ (choices : List Bool) (R V : RawConstellation signature),
      detached.test? choices = some R ∧ detached.testVehicle? = some V ∧
        (detached.switching choices).forest = false ∧ OrthogonalFin hMGU selectCT R V ∧
          ¬ OrthogonalFinClasses selectCT R V :=
  ⟨[false], _, _, detached_test, detached_vehicle, detached_not_forest,
    detached_orthogonalFin hMGU, detached_not_orthogonalFinClasses⟩

/-! ## `⊢ X⊥ ⅋ X` passes its tests; Figure 29 does not -/

open ProofStructureTestExecutionExamples in
/-- **`⊢ X⊥ ⅋ X` passes Thm 4.31's test for each switching**, counting classes, from its
MLL-correctness alone (#234's `parAxiom_correctMLL`): #225's hand computation, from the general
theorem. -/
theorem parAxiom_passes {choices : List Bool} {R V : RawConstellation signature}
    (hR : parAxiom.test? choices = some R) (hV : parAxiom.testVehicle? = some V) :
    PassesTest hMGU parAxiom R V :=
  ((correctMLL_iff_passesTest hMGU SequentTestsExamples.parAxiom_wellFormed parAxiom_cutFree
    SequentTestsExamples.parAxiom_wellTyped.1).mp CorrectionGraphsExamples.parAxiom_correctMLL).2
      choices R V hR hV

/-- The labels `X`, `X⊥` and `X ⊗ X⊥` of Figure 29's positions `1`, `2` and `3`. -/
def figure29Label (v : Fin 4) : Formula :=
  if v.val = 1 then .atom 0 else if v.val = 2 then .negAtom 0 else .tensor (.atom 0) (.negAtom 0)

open ProofStructureTestExamples in
theorem figure29_wellTyped : figure29.WellTyped figure29Label = true := by decide

open ProofStructureTestExamples in
/-- **ES2022 Figure 29 fails Thm 4.31's test**, counting classes: it is not MLL-correct
(#234's `figure29_not_correctMLL`). -/
theorem figure29_fails : ¬ (figure29.live ≠ [] ∧
    ∀ (choices : List Bool) (R V : RawConstellation signature),
      figure29.test? choices = some R → figure29.testVehicle? = some V →
        PassesTest hMGU figure29 R V) := fun h =>
  absurd ((correctMLL_iff_passesTest hMGU CorrectionGraphsExamples.figure29_wellFormed rfl
    figure29_wellTyped).mpr h)
    (by rw [CorrectionGraphsExamples.figure29_not_correctMLL]; exact Bool.false_ne_true)

open ProofStructureTestExamples in
/-- **And on sets of entries**: its one conclusion makes the reading on sets decide too. -/
theorem figure29_fails_entries : ¬ ∀ (choices : List Bool) (R V : RawConstellation signature),
    figure29.test? choices = some R → figure29.testVehicle? = some V →
      PassesTestEntries hMGU figure29 R V := fun h =>
  absurd ((correctMLL_iff_passesTestEntries hMGU CorrectionGraphsExamples.figure29_wellFormed rfl
    figure29_wellTyped (by decide)).mpr h)
    (by rw [CorrectionGraphsExamples.figure29_not_correctMLL]; exact Bool.false_ne_true)

/-! ## Two axioms side by side: MLL+MIX-correct, not MLL-correct -/

open ProofStructureTestUnionExamples

/-- The labels `X⊥`, `X`, `Y⊥` and `Y` of #237's `mix`. -/
def mixLabel (v : Fin 4) : Formula :=
  if v.val = 0 then .negAtom 0 else if v.val = 1 then .atom 0 else if v.val = 2 then .negAtom 1
  else .atom 1

theorem mix_wellTyped : mix.WellTyped mixLabel = true := by decide

theorem mix_correctMIX : mix.CorrectMIX = true := by decide

theorem mix_not_correctMLL : mix.CorrectMLL = false := by decide

/-- **Two axioms side by side are MLL+MIX-correct, so their test has finitely many classes**
(`correctMIX_iff_orthogonalFinClasses`) ... -/
theorem mix_orthogonalFinClasses {choices : List Bool} {R V : RawConstellation signature}
    (hR : mix.test? choices = some R) (hV : mix.testVehicle? = some V) :
    OrthogonalFinClasses selectCT R V :=
  (correctMIX_iff_orthogonalFinClasses mix_wellFormed mix_cutFree mix_wellTyped).mp mix_correctMIX
    choices R V hR hV

/-- **... but they are not MLL-correct, so they fail Thm 4.31's test**, on sets of entries as
counting classes. -/
theorem mix_fails : ¬ ∀ (choices : List Bool) (R V : RawConstellation signature),
    mix.test? choices = some R → mix.testVehicle? = some V → PassesTestEntries hMGU mix R V :=
  fun h => absurd ((correctMLL_iff_passesTestEntries hMGU mix_wellFormed mix_cutFree mix_wellTyped
    (by decide)).mpr h) (by rw [mix_not_correctMLL]; exact Bool.false_ne_true)

/-! ## A nested fixture passes: `⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)` -/

open ProofStructureTestExistenceExamples

theorem tensorUnderPar_correctMLL : tensorUnderPar.CorrectMLL = true := by decide

/-- **`⊢ Y⊥, X⊥ ⅋ (X ⊗ Y)` passes Thm 4.31's test for each switching**: exactly one class,
whose entry is `[p₃(X), p₅(X)]`. This is the positive executed nested fixture #230's review
asked for, from the general theorem. -/
theorem tensorUnderPar_passes {choices : List Bool} {R V : RawConstellation signature}
    (hR : tensorUnderPar.test? choices = some R) (hV : tensorUnderPar.testVehicle? = some V) :
    PassesTest hMGU tensorUnderPar R V :=
  ((correctMLL_iff_passesTest hMGU tensorUnderPar_facts.1 tensorUnderPar_cutFree
    tensorUnderPar_facts.2.1).mp tensorUnderPar_correctMLL).2 choices R V hR hV

/-- **Its test and vehicle are orthogonal for `⊥^R`**, on sets and counting classes. -/
theorem tensorUnderPar_orthogonalRoots {choices : List Bool} {R V : RawConstellation signature}
    (hR : tensorUnderPar.test? choices = some R) (hV : tensorUnderPar.testVehicle? = some V) :
    OrthogonalRoots hMGU selectCT R V ∧ OrthogonalRootsClasses hMGU selectCT R V :=
  ⟨(correctMLL_iff_orthogonalRoots hMGU tensorUnderPar_facts.1 tensorUnderPar_cutFree
      tensorUnderPar_facts.2.1 (by decide)).mp tensorUnderPar_correctMLL choices R V hR hV,
    ((correctMLL_iff_orthogonalRootsClasses hMGU tensorUnderPar_facts.1 tensorUnderPar_cutFree
      tensorUnderPar_facts.2.1).mp tensorUnderPar_correctMLL).2 choices R V hR hV⟩

/-- **The behaviour of its vehicle contains each test and its execution**, for `⊥^fin` and
`⊥^1`, on sets and counting classes. -/
theorem tensorUnderPar_mem {choices : List Bool} {R V : RawConstellation signature}
    (hR : tensorUnderPar.test? choices = some R) (hV : tensorUnderPar.testVehicle? = some V) :
    ∀ O ∈ [OrthogonalFin hMGU selectCT, OrthogonalOne hMGU selectCT,
        OrthogonalFinClasses selectCT, OrthogonalOneClasses selectCT],
      PreBehaviour.orthogonal O (fun Φ' => Φ' = V) R ∧
        PreBehaviour.orthogonal O (fun Φ' => Φ' = V) (rayInjectiveExecutionRaw hMGU R selectCT) :=
  mem_of_correctMLL hMGU tensorUnderPar_facts.1 tensorUnderPar_cutFree tensorUnderPar_facts.2.1
    tensorUnderPar_correctMLL hR hV

end TranscendentalSyntax.MLL.StellarCorrectnessExamples
