import TranscendentalSyntax.SourceJointActualisationBehaviour

/-!
# Concrete open-variable obstruction in a genuine two-edge diagram

The connected correct ray-injective objective source diagram with
two repeated leaf templates has equations g(X0)=g(Y0) and
g(X2)=g(Y1). Its two free rays are actual occurrence-indexed
variables. Here we construct a SECOND principal whole-diagram
solution, reversing just the first equation's orientation.

Both are mathematical MGUs; they literally disagree on the value of
the SAME free port while accepting the same JOINT possible outputs.
This falsifies unquotiented principal-output equality as a proposed
B0 source execution/confluence invariant.
-/

namespace TranscendentalSyntax.SourceStellar.OpenVariableTwoEdge

private abbrev δ := RepeatedOccurrenceFreeRays.δ

private theorem every_solution_first
    (η : Fin 3 → Nat → ScopedTerm _ (Fin 3))
    (hη : ∀ e, ScopedEquation.Satisfied η (δ.underlyingEquation e)) :
    η 0 0 = η 1 0 := by
  have h := hη (0 : Fin 2)
  change ScopedTerm.app (.plain 0) (fun _ => η 0 0) =
    ScopedTerm.app (.plain 0) (fun _ => η 1 0) at h
  simp only [ScopedTerm.app.injEq] at h
  exact congrFun (eq_of_heq h.2) (0 : Fin 1)

private theorem every_solution_second
    (η : Fin 3 → Nat → ScopedTerm _ (Fin 3))
    (hη : ∀ e, ScopedEquation.Satisfied η (δ.underlyingEquation e)) :
    η 2 0 = η 1 1 := by
  have h := hη (1 : Fin 2)
  change ScopedTerm.app (.plain 0) (fun _ => η 2 0) =
    ScopedTerm.app (.plain 0) (fun _ => η 1 1) at h
  simp only [ScopedTerm.app.injEq] at h
  exact congrFun (eq_of_heq h.2) (0 : Fin 1)

/-- Alternative principal orientation on the actual 2-edge diagram:
keep leaf X_left as the first representative, send hub Y(0) to it.
The second independent component still keeps hub Y(1).

Crucially, universal factorization is proved for every joint solution,
not just checked satisfiability. -/
noncomputable def alternatePrincipal : δ.PrincipalProblemSolution where
  substitution := by
    classical
    exact fun (v : Fin 3) (x : Nat) =>
    if v = (1 : Fin 3) ∧ x = 0 then .var (0 : Fin 3) 0
    else if v = (2 : Fin 3) ∧ x = 0 then .var (1 : Fin 3) 1
    else .var v x
  solves := by
    intro e
    have hb : e.val < 2 := e.isLt
    have he : e.val = 0 ∨ e.val = 1 := by omega
    rcases he with he | he
    · have h : e = (0 : Fin 2) := Fin.ext he
      subst e
      rfl
    · have h : e = (1 : Fin 2) := Fin.ext he
      subst e
      rfl
  principal := by
    classical
    intro η hη
    refine ⟨η, ?_⟩
    intro v x
    by_cases h1 : v = (1 : Fin 3) ∧ x = 0
    · obtain ⟨hv, hx⟩ := h1
      subst v
      subst x
      change η (1 : Fin 3) 0 = η (0 : Fin 3) 0
      exact (every_solution_first η hη).symm
    · by_cases h2 : v = (2 : Fin 3) ∧ x = 0
      · obtain ⟨hv, hx⟩ := h2
        subst v
        subst x
        change η (2 : Fin 3) 0 = η (1 : Fin 3) 1
        exact every_solution_second η hη
      · change η v x =
          ScopedTerm.subst η
            (if v = (1 : Fin 3) ∧ x = 0 then .var (0 : Fin 3) 0
             else if v = (2 : Fin 3) ∧ x = 0 then .var (1 : Fin 3) 1
             else .var v x)
        simp [h1, h2]

/-- An actual original FREE occurrence whose value was open X_left
actualises under the alternative principal solution to X_left
itself, rather than the canonical source representative Y_hub(0). -/
theorem alternative_left :
    alternatePrincipal.actualisation
      ⟨RepeatedOccurrenceFreeRays.pLeft,
        RepeatedOccurrenceFreeRays.left_free⟩ =
      (ScopedTerm.var (0 : Fin 3) 0 : _) := by
  change ScopedTerm.subst alternatePrincipal.substitution
    (δ.freeRayTerm ⟨RepeatedOccurrenceFreeRays.pLeft,
      RepeatedOccurrenceFreeRays.left_free⟩) = _
  rw [RepeatedOccurrenceFreeRays.canonical_freeRayTerm_left]
  simp [alternatePrincipal]

theorem alternative_right :
    alternatePrincipal.actualisation
      ⟨RepeatedOccurrenceFreeRays.pRight,
        RepeatedOccurrenceFreeRays.right_free⟩ =
      (ScopedTerm.var (1 : Fin 3) 1 : _) := by
  change ScopedTerm.subst alternatePrincipal.substitution
    (δ.freeRayTerm ⟨RepeatedOccurrenceFreeRays.pRight,
      RepeatedOccurrenceFreeRays.right_free⟩) = _
  rw [RepeatedOccurrenceFreeRays.canonical_freeRayTerm_right]
  simp [alternatePrincipal]

/-- A counterexample to literal equality of chosen principal outputs
for the SAME correct, connected, objective two-edge source diagram.
Neither side is a nonprincipal guess. -/
theorem literal_open_principal_output_not_canonical :
    RepeatedOccurrenceFreeRays.principal.actualisation
      ⟨RepeatedOccurrenceFreeRays.pLeft,
        RepeatedOccurrenceFreeRays.left_free⟩ ≠
    alternatePrincipal.actualisation
      ⟨RepeatedOccurrenceFreeRays.pLeft,
        RepeatedOccurrenceFreeRays.left_free⟩ := by
  rw [RepeatedOccurrenceFreeRays.canonical_principal_left,
    alternative_left]
  intro h
  cases h

/-- Both distinct principal presentations nevertheless accept
precisely the same JOINT two-port target assignments, by a SINGLE
further substitution on the entire indexed free family. -/
theorem alternative_same_joint_observations :
    ∀ a b, RepeatedOccurrenceFreeRays.principal.PairRealizable
      ⟨RepeatedOccurrenceFreeRays.pLeft,
        RepeatedOccurrenceFreeRays.left_free⟩
      ⟨RepeatedOccurrenceFreeRays.pRight,
        RepeatedOccurrenceFreeRays.right_free⟩ a b ↔
      alternatePrincipal.PairRealizable
      ⟨RepeatedOccurrenceFreeRays.pLeft,
        RepeatedOccurrenceFreeRays.left_free⟩
      ⟨RepeatedOccurrenceFreeRays.pRight,
        RepeatedOccurrenceFreeRays.right_free⟩ a b := by
  intro a b
  exact RepeatedOccurrenceFreeRays.principal.pairRealizable_iff
    alternatePrincipal _ _ a b

/-- Any pair of desired output terms, including DIFFERENT ground
values, can be assigned to the two independently open free rays
with ONE source substitution. It remains valid under EVERY principal
whole-diagram solution, not just the displayed orientation.

No independent per-port substitutions are allowed by the predicate. -/
theorem any_principal_independent_joint_targets
    (u : δ.PrincipalProblemSolution) :
    ∀ a b, u.PairRealizable
      ⟨RepeatedOccurrenceFreeRays.pLeft,
        RepeatedOccurrenceFreeRays.left_free⟩
      ⟨RepeatedOccurrenceFreeRays.pRight,
        RepeatedOccurrenceFreeRays.right_free⟩ a b := by
  intro a b
  have hp : RepeatedOccurrenceFreeRays.principal.PairRealizable
      ⟨RepeatedOccurrenceFreeRays.pLeft,
        RepeatedOccurrenceFreeRays.left_free⟩
      ⟨RepeatedOccurrenceFreeRays.pRight,
        RepeatedOccurrenceFreeRays.right_free⟩ a b := by
    classical
    refine ⟨fun (v : Fin 3) (x : Nat) =>
      if v = (1 : Fin 3) ∧ x = 0 then a
      else if v = (1 : Fin 3) ∧ x = 1 then b
      else .var v x, ?_, ?_⟩
    · rw [RepeatedOccurrenceFreeRays.canonical_principal_left]
      simp
    · rw [RepeatedOccurrenceFreeRays.canonical_principal_right]
      simp
  exact (RepeatedOccurrenceFreeRays.principal.pairRealizable_iff
    u _ _ a b).mp hp

end TranscendentalSyntax.SourceStellar.OpenVariableTwoEdge
