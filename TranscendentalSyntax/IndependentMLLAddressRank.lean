import TranscendentalSyntax.IndependentMLLAddress

/-!
# Formula-size progress along MLL connective links (Track C2)

This file establishes a semantic progress invariant independent of
occurrence numbering: the principal formula of a correctly labelled
tensor/par link is strictly deeper than each of its premises.

This is the first ingredient in removing the explicit IndexRanked
condition from address termination. The finite parent-chain bound
has to be established separately; increasing depth is not itself a
finite fuel bound without a finite-live-carrier argument.

No stellar calculus or execution predicate is used.
-/

namespace TranscendentalSyntax.IndependentMLL

namespace Formula

theorem height_lt_tensor_left (a b : Formula) :
    a.height < (Formula.tensor a b).height := by
  simp only [height]
  exact Nat.lt_succ_of_le (Nat.le_max_left _ _)

theorem height_lt_tensor_right (a b : Formula) :
    b.height < (Formula.tensor a b).height := by
  simp only [height]
  exact Nat.lt_succ_of_le (Nat.le_max_right _ _)

theorem height_lt_par_left (a b : Formula) :
    a.height < (Formula.par a b).height := by
  simp only [height]
  exact Nat.lt_succ_of_le (Nat.le_max_left _ _)

theorem height_lt_par_right (a b : Formula) :
    b.height < (Formula.par a b).height := by
  simp only [height]
  exact Nat.lt_succ_of_le (Nat.le_max_right _ _)

end Formula

namespace ProofStructure

variable {n : Nat}

/-- A labelled tensor principal is deeper than its left premise. -/
theorem tensor_left_height_progress (p : ProofStructure n)
    (l : BinaryLink n)
    (h : p.label l.principal =
      .tensor (p.label l.left) (p.label l.right)) :
    (p.label l.left).height < (p.label l.principal).height := by
  rw [h]
  exact Formula.height_lt_tensor_left _ _

theorem tensor_right_height_progress (p : ProofStructure n)
    (l : BinaryLink n)
    (h : p.label l.principal =
      .tensor (p.label l.left) (p.label l.right)) :
    (p.label l.right).height < (p.label l.principal).height := by
  rw [h]
  exact Formula.height_lt_tensor_right _ _

theorem par_left_height_progress (p : ProofStructure n)
    (l : BinaryLink n)
    (h : p.label l.principal =
      .par (p.label l.left) (p.label l.right)) :
    (p.label l.left).height < (p.label l.principal).height := by
  rw [h]
  exact Formula.height_lt_par_left _ _

theorem par_right_height_progress (p : ProofStructure n)
    (l : BinaryLink n)
    (h : p.label l.principal =
      .par (p.label l.left) (p.label l.right)) :
    (p.label l.right).height < (p.label l.principal).height := by
  rw [h]
  exact Formula.height_lt_par_right _ _


/-- Extract an element's Boolean check from a successful list-wide
check, retaining the exact indexed link occurrence. -/
private theorem all_member_true {α : Type}
    (xs : List α) (test : α → Bool) (x : α)
    (hx : x ∈ xs) (hall : xs.all test = true) :
    test x = true := by
  induction xs with
  | nil =>
      simp at hx
  | cons head tail ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      simp only [List.mem_cons] at hx
      rcases hx with heq | htail
      · subst x
        exact hall.1
      · exact ih htail hall.2

/-- The existing independent well-formedness check enforces the
tensor labelling used by the intrinsic height argument. -/
theorem tensor_label_of_wellFormed
    (p : ProofStructure n)
    (hWF : p.WellFormed = true)
    (l : BinaryLink n) (hl : l ∈ p.tensors) :
    p.label l.principal =
      .tensor (p.label l.left) (p.label l.right) := by
  have ht : p.tensors.all (fun k =>
      decide (k.principal ∈ p.live ∧ k.left ∈ p.live ∧
        k.right ∈ p.live ∧
        p.label k.principal =
          .tensor (p.label k.left) (p.label k.right))) = true := by
    simp only [WellFormed, wellFormedB, Bool.and_eq_true] at hWF
    simp_all only
  have hx := all_member_true p.tensors _ l hl ht
  exact (decide_eq_true_eq.mp hx).2.2.2

/-- A well-formed tensor link strictly increases syntactic depth
along both premise-to-principal edges. -/
theorem tensor_progress_of_wellFormed
    (p : ProofStructure n) (hWF : p.WellFormed = true)
    (l : BinaryLink n) (hl : l ∈ p.tensors) :
    (p.label l.left).height < (p.label l.principal).height ∧
    (p.label l.right).height < (p.label l.principal).height := by
  have hlabel := tensor_label_of_wellFormed p hWF l hl
  exact ⟨p.tensor_left_height_progress l hlabel,
         p.tensor_right_height_progress l hlabel⟩


/-- The independent link checker also enforces par principal labels. -/
theorem par_label_of_wellFormed
    (p : ProofStructure n)
    (hWF : p.WellFormed = true)
    (l : BinaryLink n) (hl : l ∈ p.pars) :
    p.label l.principal =
      .par (p.label l.left) (p.label l.right) := by
  have hp : p.pars.all (fun k =>
      decide (k.principal ∈ p.live ∧ k.left ∈ p.live ∧
        k.right ∈ p.live ∧
        p.label k.principal =
          .par (p.label k.left) (p.label k.right))) = true := by
    simp only [WellFormed, wellFormedB, Bool.and_eq_true] at hWF
    simp_all only
  have hx := all_member_true p.pars _ l hl hp
  exact (decide_eq_true_eq.mp hx).2.2.2

/-- Well-formed par premises are strictly smaller than the principal,
independently of occurrence numbering and MLL switching choices. -/
theorem par_progress_of_wellFormed
    (p : ProofStructure n) (hWF : p.WellFormed = true)
    (l : BinaryLink n) (hl : l ∈ p.pars) :
    (p.label l.left).height < (p.label l.principal).height ∧
    (p.label l.right).height < (p.label l.principal).height := by
  have hlabel := par_label_of_wellFormed p hWF l hl
  exact ⟨p.par_left_height_progress l hlabel,
         p.par_right_height_progress l hlabel⟩


/-- Translate a selected tensor premise from the link list into a
strict formula-height increase. The selected list occurrence, not
its numeric identifier, supplies the label justification. -/
private theorem tensor_selected_height
    (p : ProofStructure n) (hWF : p.WellFormed = true)
    (v w : Fin n) (direction : Branch)
    (h : binaryParent? p.tensors v = some (w, direction)) :
    (p.label v).height < (p.label w).height := by
  unfold binaryParent? at h
  cases hfind : p.tensors.find? (fun l => l.left == v || l.right == v) with
  | none =>
      simp [hfind] at h
  | some l =>
      have hl : l ∈ p.tensors := List.mem_of_find?_eq_some hfind
      have hprogress := tensor_progress_of_wellFormed p hWF l hl
      by_cases hv : l.left == v
      · have hpair : (l.principal, Branch.left) = (w, direction) := by
          simpa [hfind, hv] using h
        have heq : l.left = v := by simpa using hv
        have hw : l.principal = w := congrArg Prod.fst hpair
        simpa [heq, hw] using hprogress.1
      · have hpair : (l.principal, Branch.right) = (w, direction) := by
          simpa [hfind, hv] using h
        have hfound := List.find?_some hfind
        have hright : l.right == v := by
          simp only [Bool.or_eq_true] at hfound
          rcases hfound with hleft | hright
          · exact False.elim (hv hleft)
          · exact hright
        have heq : l.right = v := by simpa using hright
        have hw : l.principal = w := congrArg Prod.fst hpair
        simpa [heq, hw] using hprogress.2

/-- The identical source-side reasoning applies to par links. -/
private theorem par_selected_height
    (p : ProofStructure n) (hWF : p.WellFormed = true)
    (v w : Fin n) (direction : Branch)
    (h : binaryParent? p.pars v = some (w, direction)) :
    (p.label v).height < (p.label w).height := by
  unfold binaryParent? at h
  cases hfind : p.pars.find? (fun l => l.left == v || l.right == v) with
  | none =>
      simp [hfind] at h
  | some l =>
      have hl : l ∈ p.pars := List.mem_of_find?_eq_some hfind
      have hprogress := par_progress_of_wellFormed p hWF l hl
      by_cases hv : l.left == v
      · have hpair : (l.principal, Branch.left) = (w, direction) := by
          simpa [hfind, hv] using h
        have heq : l.left = v := by simpa using hv
        have hw : l.principal = w := congrArg Prod.fst hpair
        simpa [heq, hw] using hprogress.1
      · have hpair : (l.principal, Branch.right) = (w, direction) := by
          simpa [hfind, hv] using h
        have hfound := List.find?_some hfind
        have hright : l.right == v := by
          simp only [Bool.or_eq_true] at hfound
          rcases hfound with hleft | hright
          · exact False.elim (hv hleft)
          · exact hright
        have heq : l.right = v := by simpa using hright
        have hw : l.principal = w := congrArg Prod.fst hpair
        simpa [heq, hw] using hprogress.2

/-- Intrinsic syntactic rank replaces the arbitrary occurrence-index
order as a local progress invariant. -/
theorem connectiveParent_height_progress
    (p : ProofStructure n) (hWF : p.WellFormed = true)
    (v w : Fin n) (direction : Branch)
    (h : p.connectiveParent? v = some (w, direction)) :
    (p.label v).height < (p.label w).height := by
  unfold connectiveParent? at h
  cases ht : binaryParent? p.tensors v with
  | none =>
      exact par_selected_height p hWF v w direction (by simpa [ht] using h)
  | some parent =>
      have hp : parent = (w, direction) := by simpa [ht] using h
      exact tensor_selected_height p hWF v w direction (by simpa [hp] using ht)


/-- Each listed natural-number summand is bounded by the list sum.
This is the only finite-carrier arithmetic needed for the fuel bound. -/
private theorem member_le_sum {α : Type} (xs : List α)
    (f : α → Nat) (x : α) (hx : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil =>
      simp at hx
  | cons a tail ih =>
      simp only [List.mem_cons] at hx
      simp only [List.map_cons, List.sum_cons]
      rcases hx with heq | htail
      · subst x
        omega
      · have h := ih htail
        omega

/-- Formula-derived fuel strictly exceeds the depth of *every*
occurrence, irrespective of index order or whether it is live. -/
theorem height_lt_heightBudget (p : ProofStructure n) (v : Fin n) :
    (p.label v).height < p.heightBudget := by
  have hv : v ∈ List.finRange n := by simp
  have h := member_le_sum (List.finRange n)
    (fun w : Fin n => (p.label w).height + 1) v hv
  unfold heightBudget
  omega

/-- Finite totality for any strictly height-increasing parent relation.
Unlike the former IndexRanked proof, the induction measure is intrinsic
formula depth below the finite source-label budget. -/
private theorem ascendAddress_some_of_heightProgress
    (p : ProofStructure n)
    (hProgress : ∀ v w direction,
      p.connectiveParent? v = some (w, direction) →
        (p.label v).height < (p.label w).height) :
    ∀ fuel (v : Fin n) (path : List Branch),
      p.heightBudget - (p.label v).height ≤ fuel →
      ∃ a, p.ascendAddress? fuel v path = some a := by
  intro fuel
  induction fuel with
  | zero =>
      intro v path hbound
      have hv := p.height_lt_heightBudget v
      omega
  | succ fuel ih =>
      intro v path hbound
      cases hp : p.connectiveParent? v with
      | none =>
          exact ⟨⟨v, path⟩, by simp [ascendAddress?, hp]⟩
      | some parent =>
          rcases parent with ⟨w, direction⟩
          have hlt := hProgress v w direction hp
          have hbudget := p.height_lt_heightBudget w
          have hbound' :
              p.heightBudget - (p.label w).height ≤ fuel := by
            omega
          obtain ⟨a, ha⟩ := ih w (direction :: path) hbound'
          exact ⟨a, by simpa [ascendAddress?, hp] using ha⟩

/-- **No occurrence-order hypothesis.**
For every *live atomic occurrence* in an independently well-formed
MLL proof structure, the formula-derived budget suffices for the
cut-free address traversal. The actual source MLL link labelling,
not a renamed index order, supplies its termination certificate. -/
theorem atomAddress_exists_of_wellFormed
    (p : ProofStructure n) (hWF : p.WellFormed = true)
    (v : Fin n) (hLive : v ∈ p.live)
    (hAtom : (p.label v).isAtom = true) :
    ∃ a, p.atomAddress? v = some a := by
  let p0 := p.withoutCuts
  have hProgress : ∀ u w direction,
      p0.connectiveParent? u = some (w, direction) →
        (p0.label u).height < (p0.label w).height := by
    intro u w direction hp
    exact connectiveParent_height_progress p hWF u w direction
      (by simpa [p0, withoutCuts, connectiveParent?] using hp)
  obtain ⟨a, ha⟩ :=
    ascendAddress_some_of_heightProgress p0 hProgress
      p0.heightBudget v [] (by
        have hv := p0.height_lt_heightBudget v
        omega)
  exact ⟨a, by simpa [atomAddress?, hLive, hAtom, p0, withoutCuts, heightBudget] using ha⟩

end ProofStructure

namespace RankExamples

example :
    (Formula.pos 0).height <
      (Formula.tensor (.pos 0) (.par (.neg 1) (.pos 2))).height := by
  decide

example :
    (Formula.neg 1).height <
      (Formula.par (.neg 1) (.pos 2)).height := by
  decide

end RankExamples

end TranscendentalSyntax.IndependentMLL
