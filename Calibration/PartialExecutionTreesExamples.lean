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
    (`multiplicity_not_trees`).
  - Those three hold (#220's review). `+b(x)` and `−b(x)` are each other's one partner
    (`multiplicity_uniquePartners`), and they erase to one term, so the identity renames
    either end of the link to the other (`multiplicity_renamingLinked`). With #192's
    fragment, H1′ and the failure of Lemma 3.17 counting classes, the tree is the
    hypothesis of `rayInjectiveExecutionRaw_expansion_ofTrees` that fails
    (`multiplicity_tree_fails`).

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

/-! ### The other hypotheses hold -/

/-- The seven rays, by position. -/
private theorem kind_cases {i k : Nat} (h : RayKind i k) :
    (i = 0 ∧ k = 0) ∨ (i = 0 ∧ k = 1) ∨ (i = 0 ∧ k = 2) ∨ (i = 1 ∧ k = 0) ∨
      (i = 1 ∧ k = 1) ∨ (i = 2 ∧ k = 0) ∨ (i = 2 ∧ k = 1) := by
  obtain ⟨hi, hk⟩ := h
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi' with rfl | rfl | rfl
  · change k < 3 at hk
    omega
  · change k < 2 at hk
    omega
  · change k < 2 at hk
    omega

/-- Every ray of `Φ` is one of the seven. -/
private theorem ray_kind {i : Nat} (r : IndexedRay Φ i) :
    RayKind i r.index.val ∧ r.value = baseRay i r.index.val := by
  by_cases hi : i < 3
  · have hs : Φ i = some ⟨size i, fun j => baseRay i j.val⟩ := by simp [Φ, hi]
    have hc : r.count = size i := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < size i := hc ▸ r.index.isLt
    exact ⟨⟨hi, hb⟩,
      IndexedRay.value_eq_of_position r (phiRay i hi ⟨r.index.val, hb⟩) rfl⟩
  · have hf := r.found
    simp [Φ, hi] at hf

/-- The rays with a colour in `B` are the two `b`-rays. -/
private theorem selected_b {i k : Nat} (hk : RayKind i k)
    (h : HasSelectedColour SB (baseRay i k)) : i = 0 ∧ k < 2 := by
  rcases kind_cases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact ⟨rfl, by decide⟩
    | exact absurd h (PlainTerm.not_hasSelectedColour (.app _ _ fun _ => .var 0))
    | (rcases h with h | ⟨_, h⟩
       · exact absurd h Nat.zero_ne_one
       · exact h.elim)

/-- **Dual rays have opposite polarities of one colour at their heads.** -/
private theorem dual_heads {p q : Bool} {k k' : Nat}
    {hk : MultiplicityCounterexample.σ.colourable k}
    {hk' : MultiplicityCounterexample.σ.colourable k'}
    {f : Fin (Head.arity (Head.colour p k hk : Head MultiplicityCounterexample.σ)) →
      Term MultiplicityCounterexample.σ}
    {g : Fin (Head.arity (Head.colour q k' hk' : Head MultiplicityCounterexample.σ)) →
      Term MultiplicityCounterexample.σ}
    (h : Dual SB (.app (.colour p k hk) f) (.app (.colour q k' hk') g)) : p = !q ∧ k = k' := by
  obtain ⟨-, -, θ, hθ⟩ := h
  have hh := congrArg headOf hθ
  change some (Head.colour p k hk) = some (Head.colour (!q) k' hk') at hh
  injection hh with hh
  injection hh with hp hk
  exact ⟨hp, hk⟩

/-- `+b(x)` and `−b(x)` are dual for `B`. -/
private theorem dual_b_01 : Dual SB (baseRay 0 0) (baseRay 0 1) :=
  ⟨Or.inl rfl, Or.inl rfl, fun _ => .var 0, rfl⟩

/-- `−b(x)` and `+b(x)` are dual for `B`. -/
private theorem dual_b_10 : Dual SB (baseRay 0 1) (baseRay 0 0) :=
  ⟨Or.inl rfl, Or.inl rfl, fun _ => .var 0, rfl⟩

/-- **The rays dual for `B` are the two `b`-rays, at different positions.** -/
private theorem dual_b_cases {i j : Nat} (r : IndexedRay Φ i) (s : IndexedRay Φ j)
    (h : Dual SB r.value s.value) :
    i = 0 ∧ j = 0 ∧ r.index.val < 2 ∧ s.index.val < 2 ∧ s.index.val ≠ r.index.val := by
  obtain ⟨hk, hv⟩ := ray_kind r
  obtain ⟨hk', hv'⟩ := ray_kind s
  rw [hv, hv'] at h
  obtain ⟨rfl, hlt⟩ := selected_b hk h.1
  obtain ⟨rfl, hlt'⟩ := selected_b hk' h.2.1
  refine ⟨rfl, rfl, hlt, hlt', fun heq => ?_⟩
  rw [heq] at h
  rcases (show r.index.val = 0 ∨ r.index.val = 1 by omega) with h₀ | h₀ <;> rw [h₀] at h <;>
    exact absurd (dual_heads h) (by decide)

/-- **`+b(x)` and `−b(x)` are each other's one partner for `B`.** -/
theorem multiplicity_uniquePartners : Φ.UniquePartners SB := by
  intro i r hr
  obtain ⟨hk, hv⟩ := ray_kind r
  rw [hv] at hr
  obtain ⟨rfl, hlt⟩ := selected_b hk hr
  rcases (show r.index.val = 0 ∨ r.index.val = 1 by omega) with h | h
  · refine ⟨0, phiRay 0 (by decide) ⟨1, by decide⟩, ?_, fun j' s' hs' => ?_⟩
    · rw [hv, h]
      exact dual_b_01
    · obtain ⟨-, rfl, -, hlt', hne⟩ := dual_b_cases r s' hs'
      refine ⟨rfl, ?_⟩
      change s'.index.val = 1
      omega
  · refine ⟨0, phiRay 0 (by decide) ⟨0, by decide⟩, ?_, fun j' s' hs' => ?_⟩
    · rw [hv, h]
      exact dual_b_10
    · obtain ⟨-, rfl, -, hlt', hne⟩ := dual_b_cases r s' hs'
      refine ⟨rfl, ?_⟩
      change s'.index.val = 0
      omega

/-- `+b(x)` and `−b(x)` erase to one term, `b(x)`. -/
private theorem underlying_eq {i j : Nat} (s : IndexedRay Φ i) (s' : IndexedRay Φ j)
    (hd : Dual SB s.value s'.value) : Term.underlying s.value = Term.underlying s'.value := by
  obtain ⟨rfl, rfl, hlt, hlt', -⟩ := dual_b_cases s s' hd
  rw [(ray_kind s).2, (ray_kind s').2]
  rcases (show s.index.val = 0 ∨ s.index.val = 1 by omega) with h | h <;>
    rcases (show s'.index.val = 0 ∨ s'.index.val = 1 by omega) with h' | h' <;>
    rw [h, h'] <;> rfl

/-- **Renaming links, by the identity**: `+b(x)` and `−b(x)` erase to one term, `b(x)`. -/
theorem multiplicity_renamingLinked : Φ.RenamingLinked SB := fun s s' hd =>
  ⟨VariablePermutation.identity,
    (underlying_eq s s' hd).symm.trans (Term.rename_id (Term.underlying s.value)).symm⟩

/-- **The tree is the hypothesis that fails.** #192's constellation is in #184's fragment
and meets H1′ (#192), its support is bounded, and its rays for `B` have unique partners and
renaming links. Lemma 3.17 with `Φ′ = ∅`, counting classes, fails for it (#192's
`lemma3_17_fails`), so by `rayInjectiveExecutionRaw_expansion_ofTrees` not every component
for `B` is a tree. -/
theorem multiplicity_tree_fails (hMGU : ∀ n : Nat,
      ScopedEquation.SingleEquationMGUExists MultiplicityCounterexample.σ (Fin n)) :
    Φ.SupportBelow 3 ∧ Φ.UniquePartners SB ∧ Φ.RenamingLinked SB ∧
      ¬ RawConstellation.PresentationEquivalent
        (rayInjectiveExecutionRaw hMGU (rayInjectiveExecutionRaw hMGU Φ SB) SAB)
        (rayInjectiveExecutionRaw hMGU Φ SAB) ∧
      ¬ ∀ o : Φ.Occurrence, Φ.TreeComponent SB 3 o.val :=
  ⟨multiplicity_supportBelow, multiplicity_uniquePartners, multiplicity_renamingLinked,
    lemma3_17_fails hMGU, fun htree => lemma3_17_fails hMGU
      ⟨rayInjectiveExecutionRaw_expansion_ofTrees hMGU objective SA_opClosed SB_opClosed
        SA_SB_disjoint renamesSelected multiplicity_supportBelow multiplicity_uniquePartners
        multiplicity_renamingLinked htree⟩⟩

end Loop

end TranscendentalSyntax.SourceStellar.PartialExecutionTreesExamples
