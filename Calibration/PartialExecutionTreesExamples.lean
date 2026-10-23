import Calibration.MultiplicityCounterexample
import Calibration.TreeComponentsExamples
import TranscendentalSyntax.PartialExecutionTrees

/-!
# Partial execution over tree components: a path, and #192's loop

Calibrations of `PartialExecutionTrees` (#135, comment 6361688848).
- **A path and a lone star.** In #199's `Φ = [+a(X), +b(X)] + [−b(Y)] + [−a(Z)]`, with
  `A = {±a}` and `B = {±b}`, every component for `B` is a tree (#207's `shared_trees`),
  with unique partners and renaming links (#202, #199), and the support is bounded. So
  the expansion on classes is injective (`shared_expansionClass_injective`), and
  Lemma 3.17 with `Φ′ = ∅` holds counting classes: `Ex_{A∪B}(Ex_B(Φ))` and
  `Ex_{A∪B}(Φ)` are equivalent presentations (`shared_executions`), and so are
  `Ex_A(Ex_B(Φ))` and `Ex_{A∪B}(Φ)` (`shared_stages`).
- **#192's loop.** In `Φ = [+b(x), −b(x), +a(y)] + [−a(z), d(z)] + [−a(z), e(z)]`, with
  `A = {±a}` and `B = {±b}` (`MultiplicityCounterexample`), the expansion on classes is
  not injective (`MultiplicityCounterexample.expansionClass_not_injective`).
  - The component of `[+b(x), −b(x), +a(y)]` for `B` is not a tree: its link `+b(x)` to
    `−b(x)` leaves the star and returns to it (`multiplicity_not_tree`).
  - Formally, by `expansionClass_injective`: under a bound on the support, unique
    partners and renaming links, not every component can be a tree there
    (`multiplicity_not_trees`). By hand, not formalised: those three do hold, as `+b(x)`
    and `−b(x)` are each other's one partner and erase to one term, so the tree is the
    hypothesis that fails.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`. The stars of
the executions are not computed.
-/

namespace TranscendentalSyntax.SourceStellar.PartialExecutionTreesExamples

/-! ## A path and a lone star -/

section Path

open PreExecutionCounterexample RenamingSeparationExamples TreeComponentsExamples

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists PreExecutionCounterexample.σ (Fin n))

/-- **The expansion on classes is injective** for `[+a(X), +b(X)] + [−b(Y)] + [−a(Z)]` and
`B = {±b}`: its components for `B` are trees. -/
theorem shared_expansionClass_injective :
    Function.Injective (expansionClass hMGU shared_objective (fun _ _ h => h) (fun _ _ h => h)
      sharedPath_hypotheses.disjoint renamesSelected_ab normalising.2) :=
  expansionClass_injective hMGU shared_objective (fun _ _ h => h) (fun _ _ h => h)
    sharedPath_hypotheses.disjoint renamesSelected_ab normalising.2 shared_supportBelow
    uniquePartners_b renamingLinked_b shared_trees

/-- **Lemma 3.17 with `Φ′ = ∅`, counting classes**: `Ex_{A∪B}(Ex_B(Φ))` and `Ex_{A∪B}(Φ)`
are equivalent presentations, multiplicities included. -/
noncomputable def shared_executions :
    (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φshared Sb)
        (fun p f => SA p f ∨ Sb p f)).PresentationEquiv
      (rayInjectiveExecutionRaw hMGU Φshared (fun p f => SA p f ∨ Sb p f)) :=
  rayInjectiveExecutionRaw_expansion_ofTrees hMGU shared_objective (fun _ _ h => h)
    (fun _ _ h => h) sharedPath_hypotheses.disjoint renamesSelected_ab shared_supportBelow
    uniquePartners_b renamingLinked_b shared_trees

/-- **The step of Thm 3.18, counting classes**: `Ex_A(Ex_B(Φ))` and `Ex_{A∪B}(Φ)` are
equivalent presentations. -/
noncomputable def shared_stages :
    (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φshared Sb) SA).PresentationEquiv
      (rayInjectiveExecutionRaw hMGU Φshared (fun p f => SA p f ∨ Sb p f)) :=
  rayInjectiveExecutionRaw_stages_ofTrees hMGU shared_objective (fun _ _ h => h)
    (fun _ _ h => h) sharedPath_hypotheses.disjoint renamesSelected_ab shared_supportBelow
    uniquePartners_b renamingLinked_b shared_trees

end Path

/-! ## #192's loop -/

section Loop

open MultiplicityCounterexample

/-- #192's constellation has three stars. -/
theorem multiplicity_supportBelow : Φ.SupportBelow 3 := by
  intro i hi
  by_cases h : i < 3
  · exact h
  · simp [Φ, h] at hi

/-- **The component of `[+b(x), −b(x), +a(y)]` for `B` is not a tree**: its link `+b(x)`
to `−b(x)` leaves the star and returns to it. -/
theorem multiplicity_not_tree : ¬ Φ.TreeComponent SB 3 0 := by
  have h0 : (0 : Nat) ∈ Φ.component SB 3 0 := Φ.self_mem_component multiplicity_supportBelow rfl
  intro h
  exact h ⟨⟨0, 0, (bLink SB fun _ => rfl).left.restrict h0, (bLink SB fun _ => rfl).right.restrict h0,
    (bLink SB fun _ => rfl).dual⟩, false⟩ _ (.single _) rfl

/-- **So the hypotheses of `expansionClass_injective` fail together there**: #192's
expansion on classes is not injective, so under a bound on the support, unique partners
and renaming links, not every component for `B` is a tree. -/
theorem multiplicity_not_trees
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists MultiplicityCounterexample.σ (Fin n))
    {N : Nat} (hN : Φ.SupportBelow N) (hup : Φ.UniquePartners SB) (hlink : Φ.RenamingLinked SB) :
    ¬ ∀ o : Φ.Occurrence, Φ.TreeComponent SB N o.val := by
  intro htree
  obtain ⟨hne, heq⟩ := expansionClass_not_injective hMGU
  exact hne (expansionClass_injective hMGU objective SA_opClosed SB_opClosed SA_SB_disjoint
    renamesSelected normalising hN hup hlink htree heq)

end Loop

end TranscendentalSyntax.SourceStellar.PartialExecutionTreesExamples
