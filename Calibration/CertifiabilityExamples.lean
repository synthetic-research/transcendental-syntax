import TranscendentalSyntax.ProofStructureTestUnionCuts

/-!
# Certifiability and typing

ES2022 states its correctness criterion for proof-structures, which Def 4.1 leaves
unlabelled: Thms 4.25 and 4.26 (cited) characterise MLL+MIX- and MLL-certifiability (Def
4.24) by the switching graphs, and Thm 4.31 by the tests. These calibrations show where that
needs a typing (#250). Where the library's typing (`ProofStructure.WellTyped`) restricts proofs
to atomic axioms is calibrated in `CompoundAxiomExamples`.

- **Correct without a typing** (`untypedCorrect`). Def 4.1 lets a cut join any par
  conclusion to any tensor conclusion. `untypedCorrect` has the axioms `(0, 1)`, `(2, 3)`,
  `(6, 7)`, `(8, 9)` and `(10, 11)`, the tensors `4 = 0 ⊗ 2`, `12 = 6 ⊗ 8` and
  `13 = 12 ⊗ 10`, the par `5 = 4 ⅋ 1`, and the cut `(5, 13)`; its conclusions are `3`, `7`,
  `9` and `11`. It is well formed and correct for MLL (`untypedCorrect_correctMLL`), its
  tests and vehicle exist (`untypedCorrect_test`, `untypedCorrect_vehicle`), and for each
  switching its test beside its vehicle has exactly one correct saturated class, whose entry
  is the star of its uncoloured rays (`untypedCorrect_passes`; on sets of entries,
  `untypedCorrect_passes_entries`). But no labelling meets even the tensor, par and cut
  constraints (`untypedCorrect_no_labelling`): the cut would make the tensor `12` dual to the
  tensor `4`. So the structure translates no sequent proof and is not MLL-certifiable. Read
  for unlabelled structures, Thms 4.25 and 4.26 and the (⇐) of Thm 4.31 fail, so with cuts
  they need at least a typing. The library's criterion theorems assume one; they do not prove
  Thms 4.25 and 4.26, which ES2022 cites. By hand, not formalised: without cuts, a structure
  whose tests exist is typable, by labelling each axiom with a fresh atom.
- **ES2022 Prop 4.30 fails** (`noConclusion`). Prop 4.30 says that a connected correctness
  hypergraph with no conclusion is cyclic. `noConclusion` has the pars `6 = 0 ⅋ 1`,
  `7 = 2 ⅋ 3` and `8 = 6 ⅋ 7`, the tensor `9 = 4 ⊗ 5`, the axioms `(0, 4)`, `(2, 5)` and
  `(1, 3)`, and the cut `(8, 9)`. It is well formed with no conclusion, and the switching that
  keeps the premises `1`, `2` and `6` gives a tree (`noConclusion_connected_acyclic`): the
  printed proof's "all vertices have a degree at least 2" forgets the premise a switching
  removes (thesis §68.14 repeats it). The structure has no typing
  (`noConclusion_no_labelling`). By hand, not formalised: on well-typed structures the
  proposition holds in a stronger form. With no conclusion, a typing gives as many tensors as
  pars, so every switching graph has as many edges as vertices, and so a cycle.
- **The empty structure** (`emptyStructure`) is well formed, well typed with no positions to
  label, and correct for MLL+MIX but not for MLL (`emptyStructure_correct`,
  `emptyStructure_wellTyped`). The MIX rule (Figure 23) is binary and proves no empty sequent,
  so the structure is not MLL+MIX-certifiable: read for typed structures, Thm 4.25 also needs
  a nonempty structure.
-/

namespace TranscendentalSyntax.MLL.CertifiabilityExamples

open SourceStellar ProofStructure

/-! ## Correct without a typing -/

/-- A Def 4.1 structure whose cut joins the par `5 = (0 ⊗ 2) ⅋ 1` to the tensor
`13 = (6 ⊗ 8) ⊗ 10`. -/
def untypedCorrect : ProofStructure 14 where
  live := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  axioms := [(0, 1), (2, 3), (6, 7), (8, 9), (10, 11)]
  tensors := [⟨4, 0, 2⟩, ⟨12, 6, 8⟩, ⟨13, 12, 10⟩]
  pars := [⟨5, 4, 1⟩]
  cuts := [(5, 13)]

theorem untypedCorrect_wellFormed : untypedCorrect.WellFormed = true := by decide

theorem untypedCorrect_conclusions : untypedCorrect.conclusions = [3, 7, 9, 11] := by decide

theorem untypedCorrect_tree_left : (untypedCorrect.switching [false]).tree = true := by
  decide +kernel

theorem untypedCorrect_tree_right : (untypedCorrect.switching [true]).tree = true := by
  decide +kernel

theorem untypedCorrect_tree (b : Bool) : (untypedCorrect.switching [b]).tree = true := by
  cases b
  · exact untypedCorrect_tree_left
  · exact untypedCorrect_tree_right

theorem untypedCorrect_forest (b : Bool) : (untypedCorrect.switching [b]).forest = true :=
  ((untypedCorrect.switching [b]).tree_eq_true_iff
    ((wellFormed_iff untypedCorrect).mp untypedCorrect_wellFormed).1 |>.mp
      (untypedCorrect_tree b)).1

theorem untypedCorrect_connected (b : Bool) :
    (untypedCorrect.switching [b]).connected = true :=
  ((untypedCorrect.switching [b]).tree_eq_true_iff
    ((wellFormed_iff untypedCorrect).mp untypedCorrect_wellFormed).1 |>.mp
      (untypedCorrect_tree b)).2.1

/-- **Correct for MLL**: both switching graphs are trees. -/
theorem untypedCorrect_correctMLL : untypedCorrect.CorrectMLL = true := by
  have hc : allChoices untypedCorrect.pars.length = [[false], [true]] := rfl
  simp only [CorrectMLL, hc, untypedCorrect_wellFormed, List.all_cons, List.all_nil,
    untypedCorrect_tree, Bool.and_true]

/-- **No labelling types it**, even with compound axioms: the cut would make the tensor
`12 = 6 ⊗ 8`, the left premise of `13`, dual to the tensor `4 = 0 ⊗ 2`, the left premise of
`5`. -/
theorem untypedCorrect_no_labelling (label : Fin 14 → Formula)
    (hten : ∀ l ∈ untypedCorrect.tensors,
      label l.principal = .tensor (label l.left) (label l.right))
    (hpar : ∀ l ∈ untypedCorrect.pars, label l.principal = .par (label l.left) (label l.right))
    (hcut : ∀ e ∈ untypedCorrect.cuts, label e.2 = (label e.1).dual) : False := by
  have h4 : label 4 = .tensor (label 0) (label 2) := hten ⟨4, 0, 2⟩ (by decide)
  have h12 : label 12 = .tensor (label 6) (label 8) := hten ⟨12, 6, 8⟩ (by decide)
  have h13 : label 13 = .tensor (label 12) (label 10) := hten ⟨13, 12, 10⟩ (by decide)
  have h5 : label 5 = .par (label 4) (label 1) := hpar ⟨5, 4, 1⟩ (by decide)
  have hc : label 13 = (label 5).dual := hcut (5, 13) (by decide)
  rw [h13, h5] at hc
  simp only [Formula.dual] at hc
  injection hc with h12' _
  rw [h12, h4] at h12'
  simp only [Formula.dual] at h12'
  cases h12'

/-- So it is not well typed. -/
theorem untypedCorrect_not_wellTyped (label : Fin 14 → Formula) :
    untypedCorrect.WellTyped label = false := by
  cases h : untypedCorrect.WellTyped label with
  | false => rfl
  | true =>
      obtain ⟨-, hten, hpar, hcut⟩ := (wellTyped_iff untypedCorrect label).mp h
      exact (untypedCorrect_no_labelling label hten hpar hcut).elim

/-- Its two tests exist. -/
theorem untypedCorrect_test (b : Bool) : (untypedCorrect.test? [b]).isSome = true := by
  cases b <;> decide

/-- Its vehicle exists. -/
theorem untypedCorrect_vehicle : untypedCorrect.testVehicle?.isSome = true := by decide

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **It passes every test** (ES2022 Thm 4.31's condition, through `⊥^R`, counting classes): for
each switching, its test beside its vehicle has exactly one correct saturated class, whose
entry is the star of its uncoloured rays. -/
theorem untypedCorrect_passes (choices : List Bool) (R V : RawConstellation signature)
    (hR : untypedCorrect.test? choices = some R) (hV : untypedCorrect.testVehicle? = some V) :
    OrthogonalRootsClasses hMGU selectCT R V := by
  obtain ⟨hlen, -⟩ := test?_stars hR
  have hlen' : choices.length = 1 := hlen
  match choices, hlen' with
  | [b], _ =>
    exact (test_vehicle_tree_iff_orthogonalRootsClasses_withCuts hMGU untypedCorrect_wellFormed
      hR hV (by decide)).mp ⟨untypedCorrect_forest b, untypedCorrect_connected b⟩

/-- **It passes every test on sets of entries**: the execution's one entry is the star of its
uncoloured rays. -/
theorem untypedCorrect_passes_entries (choices : List Bool) (R V : RawConstellation signature)
    (hR : untypedCorrect.test? choices = some R) (hV : untypedCorrect.testVehicle? = some V) :
    OrthogonalRoots hMGU selectCT R V :=
  (untypedCorrect_passes hMGU choices R V hR hV).orthogonalRoots

/-! ## ES2022 Prop 4.30 -/

/-- A Def 4.1 structure with no conclusion: the par `8 = (0 ⅋ 1) ⅋ (2 ⅋ 3)` cut against the
tensor `9 = 4 ⊗ 5`. -/
def noConclusion : ProofStructure 10 where
  live := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  axioms := [(0, 4), (2, 5), (1, 3)]
  tensors := [⟨9, 4, 5⟩]
  pars := [⟨6, 0, 1⟩, ⟨7, 2, 3⟩, ⟨8, 6, 7⟩]
  cuts := [(8, 9)]

theorem noConclusion_wellFormed : noConclusion.WellFormed = true := by decide

theorem noConclusion_conclusions : noConclusion.conclusions = [] := by decide

theorem noConclusion_tree : (noConclusion.switching [true, false, false]).tree = true := by
  decide +kernel

/-- **ES2022 Prop 4.30 fails**: with no conclusion, the switching that keeps the premises `1`,
`2` and `6` gives a connected graph with no cycle. -/
theorem noConclusion_connected_acyclic :
    (noConclusion.switching [true, false, false]).connected = true ∧
      ¬ (noConclusion.switching [true, false, false]).HasCycle := by
  have h := ((noConclusion.switching [true, false, false]).tree_eq_true_iff
    ((wellFormed_iff noConclusion).mp noConclusion_wellFormed).1).mp noConclusion_tree
  exact ⟨h.2.1, ((noConclusion.switching [true, false, false]).forest_eq_true_iff.mp h.1).2⟩

/-- **It has no typing**, even with compound axioms: the cut and the pars would make the axiom
end `4` the tensor of the duals of `0` and `1`, while the axiom `(0, 4)` makes it the dual of
`0`. -/
theorem noConclusion_no_labelling (label : Fin 10 → Formula)
    (hax : ∀ e ∈ noConclusion.axioms, label e.2 = (label e.1).dual)
    (hten : ∀ l ∈ noConclusion.tensors,
      label l.principal = .tensor (label l.left) (label l.right))
    (hpar : ∀ l ∈ noConclusion.pars, label l.principal = .par (label l.left) (label l.right))
    (hcut : ∀ e ∈ noConclusion.cuts, label e.2 = (label e.1).dual) : False := by
  have h4 : label 4 = (label 0).dual := hax (0, 4) (by decide)
  have h9 : label 9 = .tensor (label 4) (label 5) := hten ⟨9, 4, 5⟩ (by decide)
  have h6 : label 6 = .par (label 0) (label 1) := hpar ⟨6, 0, 1⟩ (by decide)
  have h8 : label 8 = .par (label 6) (label 7) := hpar ⟨8, 6, 7⟩ (by decide)
  have hc : label 9 = (label 8).dual := hcut (8, 9) (by decide)
  rw [h9, h8, h6] at hc
  simp only [Formula.dual] at hc
  injection hc with h4' _
  rw [h4] at h4'
  have := congrArg sizeOf h4'
  simp at this
  omega

/-! ## The empty structure -/

/-- The proof-structure with no position. -/
def emptyStructure : ProofStructure 0 := ⟨[], [], [], [], []⟩

/-- **Correct for MLL+MIX, not for MLL**: its one switching graph is empty, a forest but not
connected. -/
theorem emptyStructure_correct :
    emptyStructure.WellFormed = true ∧ emptyStructure.CorrectMIX = true ∧
      emptyStructure.CorrectMLL = false := by
  decide

/-- **Well typed**: there is no position to label. -/
theorem emptyStructure_wellTyped (label : Fin 0 → Formula) :
    emptyStructure.WellTyped label = true :=
  rfl

end TranscendentalSyntax.MLL.CertifiabilityExamples
