import TranscendentalSyntax.ReinsertedChainDiagram

/-!
# Literal §49.52 current-stage source-star matchability gate

For the reported first output
  Ψ₁ = [+g(X)] + [-g(+g(X)),a],
only the original third reference template [-g(X),+f(X),a]
has a matchable top-level ray. The reference -f template becomes
matchable once a later intermediate +f ray has been exposed.

This proves source-inspired Dual-based selection, NOT the full
AEx recurrence, saturation or quantitative hyperexecution.
-/

namespace TranscendentalSyntax.SourceStellar.HyperexecutionSelectionGate

private def σ : Signature where
  arity := fun f => if f = 0 ∨ f = 1 then 1 else 0
  colourable := fun f => f = 0 ∨ f = 1

private def C : Bool → Nat → Prop := fun _ _ => True

private def posG : Term σ :=
  .app (.colour true 1 (Or.inr rfl)) (fun _ => .var 0)
private def negG : Term σ :=
  .app (.colour false 1 (Or.inr rfl)) (fun _ => .var 0)
private def negGposG : Term σ :=
  .app (.colour false 1 (Or.inr rfl)) (fun _ => posG)
private def posF : Term σ :=
  .app (.colour true 0 (Or.inl rfl)) (fun _ => .var 0)
private def negFposG : Term σ :=
  .app (.colour false 0 (Or.inl rfl)) (fun _ => posG)
private def a : Term σ := .app (.plain 2) Fin.elim0

/-- A ray is eligible against ANY top-level ray of the current
    reported Ψ₁ (including the neutral a, which cannot be dual). -/
def FirstStageMatch (r : Term σ) : Prop :=
  Dual C r posG ∨ Dual C r negGposG ∨ Dual C r a

private theorem variable_unmatchable :
    ¬ FirstStageMatch (.var 0 : Term σ) := by
  intro h
  rcases h with h | h | h
  all_goals
    rcases h with ⟨hc, _, _⟩
    exact hc

private theorem no_dual_a_right (r : Term σ) :
    ¬ Dual C r a := by
  rintro ⟨_, h, _⟩
  simp only [a, HasSelectedColour] at h
  rcases h with ⟨i, _⟩
  exact Fin.elim0 i

private theorem neg_f_not_pos_g : ¬ Dual C negFposG posG := by
  rintro ⟨_, _, θ, h⟩
  simp [negFposG, posG, Term.rename, Term.opposite,
    Term.subst] at h
  cases h.1

private theorem neg_f_not_neg_g : ¬ Dual C negFposG negGposG := by
  rintro ⟨_, _, θ, h⟩
  simp [negFposG, negGposG, posG,
    Term.rename, Term.opposite, Term.subst] at h
  cases h.1

private theorem pos_f_not_pos_g : ¬ Dual C posF posG := by
  rintro ⟨_, _, θ, h⟩
  simp [posF, posG, Term.rename, Term.opposite,
    Term.subst] at h
  cases h.1

private theorem pos_f_not_neg_g : ¬ Dual C posF negGposG := by
  rintro ⟨_, _, θ, h⟩
  simp [posF, negGposG, posG, Term.rename,
    Term.opposite, Term.subst] at h
  cases h.1

private theorem neg_g_not_neg_g : ¬ Dual C negG negGposG := by
  rintro ⟨_, _, θ, h⟩
  simp [negG, negGposG, posG, Term.rename,
    Term.opposite, Term.subst] at h
  cases h.1

private theorem neg_g_matches_pos_g : Dual C negG posG := by
  refine ⟨Or.inl trivial, Or.inl trivial,
    (fun _ => Term.var 4), ?_⟩
  rfl

theorem first_template_ray_excluded :
    ¬ FirstStageMatch negFposG := by
  intro h
  rcases h with h | h | h
  · exact neg_f_not_pos_g h
  · exact neg_f_not_neg_g h
  · exact no_dual_a_right _ h

theorem second_template_positive_f_excluded :
    ¬ FirstStageMatch posF := by
  intro h
  rcases h with h | h | h
  · exact pos_f_not_pos_g h
  · exact pos_f_not_neg_g h
  · exact no_dual_a_right _ h

theorem third_template_negative_g_selected :
    FirstStageMatch negG := by
  exact Or.inl neg_g_matches_pos_g

private def firstStar : Star σ 1 := fun _ => negFposG
private def secondStar : Star σ 2 :=
  fun i => if i.val = 0 then .var 0 else posF
private def thirdStar : Star σ 3 :=
  fun i => if i.val = 0 then negG
    else if i.val = 1 then posF else a

/-- Direct implementation of source-style star selection:
    there exists a currently-matchable ray of that source star. -/
def StarSelected {n : Nat} (s : Star σ n) : Prop :=
  ∃ j : Fin n, FirstStageMatch (s j)

theorem original_first_excluded :
    ¬ StarSelected firstStar := by
  rintro ⟨j, hj⟩
  have z : j = 0 := by
    apply Fin.ext
    have b := j.isLt
    omega
  subst j
  exact first_template_ray_excluded hj

theorem original_second_excluded :
    ¬ StarSelected secondStar := by
  rintro ⟨j, hj⟩
  have z : j = 0 ∨ j = 1 := by
    have b := j.isLt
    have v : j.val = 0 ∨ j.val = 1 := by omega
    rcases v with v | v
    · exact Or.inl (Fin.ext v)
    · exact Or.inr (Fin.ext v)
  rcases z with h | h
  · subst j
    exact variable_unmatchable hj
  · subst j
    exact second_template_positive_f_excluded hj

theorem original_third_selected :
    StarSelected thirdStar := by
  exact ⟨0, third_template_negative_g_selected⟩

/-- Reinserted -f is not matchable at stage 1, but is
    matchable after the other branch reveals a +f top-level ray. -/
private theorem neg_f_matches_exposed_pos_f :
    Dual C negFposG posF := by
  refine ⟨Or.inl trivial, Or.inl trivial,
    (fun n => if n = 1 then posG else .var n), ?_⟩
  rfl

theorem first_reference_delayed_until_pos_f :
    (¬ FirstStageMatch negFposG) ∧
      Dual C negFposG posF :=
  ⟨first_template_ray_excluded, neg_f_matches_exposed_pos_f⟩

end TranscendentalSyntax.SourceStellar.HyperexecutionSelectionGate
