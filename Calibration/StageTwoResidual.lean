import TranscendentalSyntax.RayInjectiveSaturation
import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.DiagramCorrectness
import TranscendentalSyntax.DiagramAdmissibility

/-!
# Correct one-edge diagram over the literal SECOND-STAGE candidate input

If §49.52's printed recurrence "for n > 1" is repaired to "n ≥ 1",
its current-star matching rule adds only the original third star
[-g(Y),+f(Y),a] to the reported first-stage Ψ₁.

Γ₂ = [+g(X)] + [-g(+g(X)),a] + [-g(Y),+f(Y),a].

This module constructs a proper correct connected diagram of Γ₂
linking the first +g to the reinserted -g. Its TWO free rays are
+f(Y) and a, so an intermediate +f is a legitimate outcome.

No claim of full AEx² result or source saturation is made here.
-/

namespace TranscendentalSyntax.SourceStellar.StageTwoResidual

private def σ : Signature where
  arity := fun f => if f = 0 ∨ f = 1 then 1 else 0
  colourable := fun f => f = 0 ∨ f = 1

private def C : Bool → Nat → Prop := fun _ _ => True

private def posG : Term σ :=
  .app (.colour true 0 (Or.inl rfl)) (fun _ => .var 0)
private def negG : Term σ :=
  .app (.colour false 0 (Or.inl rfl)) (fun _ => .var 0)
private def negGposG : Term σ :=
  .app (.colour false 0 (Or.inl rfl)) (fun _ => posG)
private def posF : Term σ :=
  .app (.colour true 1 (Or.inr rfl)) (fun _ => .var 0)
private def a : Term σ := .app (.plain 2) Fin.elim0

private def leftStar : Star σ 1 := fun _ => posG
private def unusedStar : Star σ 2 :=
  fun j => if j.val = 0 then negGposG else a
private def sourceThird : Star σ 3 :=
  fun j => if j.val = 0 then negG
    else if j.val = 1 then posF else a

/-- The exact three-star candidate second-stage input if
    §49.52 is applied first with n=1 and selects only source third. -/
def stageTwoRaw : RawConstellation σ :=
  fun i =>
    if i = 0 then some ⟨1, leftStar⟩
    else if i = 1 then some ⟨2, unusedStar⟩
    else if i = 2 then some ⟨3, sourceThird⟩
    else none

private theorem pos_neg_g_dual : Dual C posG negG := by
  refine ⟨Or.inl trivial, Or.inl trivial,
    (fun _ => .var 4), ?_⟩
  rfl

private def leftRay : IndexedRay stageTwoRaw 0 where
  count := 1
  star := leftStar
  found := by simp [stageTwoRaw]
  index := 0
private def rightRay : IndexedRay stageTwoRaw 2 where
  count := 3
  star := sourceThird
  found := by simp [stageTwoRaw]
  index := 0

private def gEdge : DependencyEdge stageTwoRaw C where
  source := 0
  target := 2
  left := leftRay
  right := rightRay
  dual := by
    simpa [IndexedRay.value, leftRay, rightRay,
      leftStar, sourceThird] using pos_neg_g_dual

private def graph : FiniteMultigraph where
  vertexCount := 2
  edgeCount := 1
  source := fun _ => 0
  target := fun _ => 1

private theorem graphConnected : graph.Connected := by
  constructor
  · decide
  · intro u v
    have split (w : Fin 2) :
        w = (0 : Fin 2) ∨ w = (1 : Fin 2) := by
      by_cases h : w.val = 0
      · left; exact Fin.ext h
      · right
        have b := w.isLt
        change w.val < 2 at b
        have one : w.val = 1 := by omega
        exact Fin.ext one
    rcases split u with h | h <;> rcases split v with k | k
    all_goals subst u; subst v
    · exact .refl _
    · exact .step (0 : Fin 1) (Or.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .step (0 : Fin 1) (Or.inr ⟨rfl, rfl⟩) (.refl _)
    · exact .refl _

private def graphMap : GraphHomomorphism stageTwoRaw C graph where
  vertex := fun v => if v.val = 0 then 0 else 2
  vertexDefined := by
    intro v
    have split : v = (0 : Fin 2) ∨ v = (1 : Fin 2) := by
      by_cases h : v.val = 0
      · left; exact Fin.ext h
      · right
        have b := v.isLt
        change v.val < 2 at b
        have one : v.val = 1 := by omega
        exact Fin.ext one
    rcases split with h | h
    · subst v; simp [Occurs, stageTwoRaw]
    · subst v; simp [Occurs, stageTwoRaw]
  edge := fun _ => gEdge
  preservesSource := by intro e; rfl
  preservesTarget := by intro e; rfl

private def presentation : DiagramPresentation stageTwoRaw C :=
  ⟨graph, graphMap⟩

private theorem simple : SimpleRayLinks presentation := by
  letI : DecidableEq (RayPort presentation.graph) := inferInstance
  unfold SimpleRayLinks
  decide

private def presented : PresentedDiagram stageTwoRaw C where
  presentation := presentation
  connected := graphConnected
  rayLinksSimple := simple

/-- This diagram is over Γ₂, not the original Φ nor the
    four-star all-at-once comparison constellation Π. -/
def δ : DiagramOver (quotientOfRaw stageTwoRaw) C :=
  presentedDiagramOver presented

private def eG : Fin δ.diagram.presentation.graph.edgeCount :=
  ⟨0, by decide⟩

theorem rayInjective : DiagramRayInjective δ := by
  intro p e f _ _
  have h (e : Fin δ.diagram.presentation.graph.edgeCount) : e = eG := by
    apply Fin.ext
    have b := e.isLt
    change e.val < 1 at b
    have z : e.val = 0 := by omega
    exact z
  exact (h e).trans (h f).symm

theorem incidenceInjective : δ.IncidencePortInjective :=
  δ.incidencePortInjective_of_rayInjective rayInjective

/-- The original third's positive f port survives consumption
    of its negative g port. -/
theorem fPortFree : FreePort δ ⟨(1 : Fin 2), 1⟩ := by
  constructor
  · refine ⟨alphaClassOfRaw
      (⟨3, sourceThird⟩ : RawStar σ), ?_, by decide⟩
    rfl
  · rintro ⟨e, h⟩
    have absent :
        ∀ e : Fin δ.diagram.presentation.graph.edgeCount,
          δ.diagram.presentation.leftPort e ≠
            ⟨(1 : Fin 2), 1⟩ ∧
          δ.diagram.presentation.rightPort e ≠
            ⟨(1 : Fin 2), 1⟩ := by decide
    rcases h with h | h
    · exact (absent e).1 h
    · exact (absent e).2 h

theorem aPortFree : FreePort δ ⟨(1 : Fin 2), 2⟩ := by
  constructor
  · refine ⟨alphaClassOfRaw
      (⟨3, sourceThird⟩ : RawStar σ), ?_, by decide⟩
    rfl
  · rintro ⟨e, h⟩
    have absent :
        ∀ e : Fin δ.diagram.presentation.graph.edgeCount,
          δ.diagram.presentation.leftPort e ≠
            ⟨(1 : Fin 2), 2⟩ ∧
          δ.diagram.presentation.rightPort e ≠
            ⟨(1 : Fin 2), 2⟩ := by decide
    rcases h with h | h
    · exact (absent e).1 h
    · exact (absent e).2 h

/-- No free port is missed: there are exactly TWO, the f and a
    ports from the reinserted original third star. -/
theorem onlyFOrAFree
    (p : RayPort δ.diagram.presentation.graph)
    (hp : FreePort δ p) :
    p = ⟨(1 : Fin 2), 1⟩ ∨ p = ⟨(1 : Fin 2), 2⟩ := by
  rcases p with ⟨v,k⟩
  obtain ⟨⟨s,hs,hlt⟩,hnot⟩ := hp
  change k < s.1 at hlt
  have h : v = (0 : Fin 2) ∨ v = (1 : Fin 2) := by
    by_cases hz : v.val = 0
    · exact Or.inl (Fin.ext hz)
    · right
      have b := v.isLt
      change v.val < 2 at b
      have one : v.val = 1 := by omega
      exact Fin.ext one
  rcases h with hv | hv
  · subst v
    have hn : s.1 = 1 := by
      change (quotientOfRaw stageTwoRaw) 0 = some s at hs
      simp [quotientOfRaw, stageTwoRaw] at hs
      cases hs
      rfl
    have hk : k = 0 := by omega
    subst k
    exfalso
    apply hnot
    exact ⟨eG, Or.inl rfl⟩
  · subst v
    have hn : s.1 = 3 := by
      change (quotientOfRaw stageTwoRaw) 2 = some s at hs
      simp [quotientOfRaw, stageTwoRaw] at hs
      cases hs
      rfl
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with hk | hk | hk
    · subst k
      exfalso
      apply hnot
      exact ⟨eG, Or.inr rfl⟩
    · subst k
      exact Or.inl rfl
    · subst k
      exact Or.inr rfl

/-- The SINGLE edge gives g(X₀)=g(Y₁) after recursive erasure.
    Principal solution X₀:=Y₁ preserves the +f ray. -/
private def μ : Fin 2 → Nat → ScopedTerm σ (Fin 2) :=
  fun v x => if v = (0 : Fin 2) ∧ x = 0 then
    .var 1 0
  else .var v x

private theorem μSolves :
    ScopedEquation.Satisfied μ (δ.underlyingEquation eG) := by
  rfl

private theorem everySolutionLeft
    (η : Fin 2 → Nat → ScopedTerm σ (Fin 2))
    (hη : ∀ e, ScopedEquation.Satisfied η (δ.underlyingEquation e)) :
    η (0 : Fin 2) 0 = η (1 : Fin 2) 0 := by
  have h := hη eG
  change
    ScopedTerm.app (.plain 0) (fun _ => η (0 : Fin 2) 0) =
    ScopedTerm.app (.plain 0) (fun _ => η (1 : Fin 2) 0) at h
  simp only [ScopedTerm.app.injEq] at h
  exact congrFun (eq_of_heq h.2) (0 : Fin 1)

def principal : δ.PrincipalProblemSolution where
  substitution := μ
  solves := by
    intro e
    have h : e = eG := by
      apply Fin.ext
      have b := e.isLt
      change e.val < 1 at b
      have z : e.val = 0 := by omega
      exact z
    subst e
    exact μSolves
  principal := by
    intro η hη
    refine ⟨η, ?_⟩
    intro v x
    by_cases h : v = (0 : Fin 2) ∧ x = 0
    · have hv := h.1
      have hx := h.2
      subst v
      subst x
      change η (0 : Fin 2) 0 =
        ScopedTerm.subst η (μ (0 : Fin 2) 0)
      rw [everySolutionLeft η hη]
      rfl
    · change η v x = ScopedTerm.subst η (μ v x)
      have hμ : μ v x = ScopedTerm.var v x := by
        classical
        unfold μ
        split
        · rename_i hh
          exact False.elim (h hh)
        · rfl
      rw [hμ]
      rfl

theorem correct2022 : δ.correct2022 :=
  ⟨principal.substitution, principal.solves⟩

theorem correct2020 : δ.correct2020 :=
  ⟨⟨⟨(1 : Fin 2), 1⟩, fPortFree⟩, correct2022⟩

private def fFreeRay : δ.FreeRayWitness where
  port := ⟨(1 : Fin 2), 1⟩
  ray := {
    count := 3
    star := sourceThird
    found := by rfl
    index := 1
  }
  position_eq := rfl
  free := fPortFree

private def aFreeRay : δ.FreeRayWitness where
  port := ⟨(1 : Fin 2), 2⟩
  ray := {
    count := 3
    star := sourceThird
    found := by rfl
    index := 2
  }
  position_eq := rfl
  free := aPortFree

theorem actualisationRetainsPositiveF :
    principal.actualiseAt fFreeRay =
      ScopedTerm.fromTerm (1 : Fin 2) posF := by
  change ScopedTerm.subst μ (ScopedTerm.fromTerm (1 : Fin 2) posF) =
    ScopedTerm.fromTerm (1 : Fin 2) posF
  rfl

theorem actualisationRetainsA :
    principal.actualiseAt aFreeRay =
      ScopedTerm.fromTerm (1 : Fin 2) a := by
  change ScopedTerm.subst μ (ScopedTerm.fromTerm (1 : Fin 2) a) =
    ScopedTerm.fromTerm (1 : Fin 2) a
  simp [a, ScopedTerm.fromTerm, ScopedTerm.subst]
  all_goals
    funext i
    exact Fin.elim0 i


/-!
## The residual +f port cannot acquire another edge in Γ₂

The other top-level signed alternatives are +g, -g, -g(+g)
and +f; the remaining a-rays are neutral. The source Dual
relation excludes every attempted partner for +f at this stage.
This is a precise finite matchability/port-closure check, NOT
yet a machine-verified source SatDiags membership theorem.
-/

private theorem posF_not_posG : ¬ Dual C posF posG := by
  rintro ⟨_, _, θ, h⟩
  simp [posF, posG, Term.rename, Term.opposite, Term.subst] at h
  cases h.1

private theorem posF_not_negG : ¬ Dual C posF negG := by
  rintro ⟨_, _, θ, h⟩
  simp [posF, negG, Term.rename, Term.opposite, Term.subst] at h
  cases h.1

private theorem posF_not_negGposG : ¬ Dual C posF negGposG := by
  rintro ⟨_, _, θ, h⟩
  simp [posF, negGposG, posG,
    Term.rename, Term.opposite, Term.subst] at h
  cases h.1

private theorem posF_not_posF : ¬ Dual C posF posF := by
  rintro ⟨_, _, θ, h⟩
  simp [posF, Term.rename, Term.opposite, Term.subst] at h
  cases h.1

private theorem posF_not_a : ¬ Dual C posF a := by
  rintro ⟨_, hc, _⟩
  simp [a, HasSelectedColour] at hc
  rcases hc with ⟨i, _⟩
  exact Fin.elim0 i

/-- The complete finite ray vocabulary of the stage-two candidate:
    the two derived intermediate stars and one currently eligible
    original reference star. Duplicated occurrences of neutral a
    do not affect this enumeration. -/
def CurrentTopLevelRay (r : Term σ) : Prop :=
  r = posG ∨ r = negGposG ∨ r = negG ∨ r = posF ∨ r = a

/-- Thus even with newly cloned copies of currently available
    Γ₂ stars, no current top-level ray can complement the free +f
    port in the two-vertex correct diagram. It can only be eliminated
    after a NEW iteration admits original negative-f source stars. -/
theorem residual_positive_f_has_no_current_partner
    (r : Term σ) (hr : CurrentTopLevelRay r) :
    ¬ Dual C posF r := by
  rcases hr with hr | hr | hr | hr | hr <;> subst r
  · exact posF_not_posG
  · exact posF_not_negGposG
  · exact posF_not_negG
  · exact posF_not_posF
  · exact posF_not_a


/-!
## Exhaustive unmatchability certificate for BOTH surviving rays

The exact free-port theorem `onlyFOrAFree` establishes that the
residual diagram exposes only `+f` and the neutral constant `a`.
This theorem combines the existing complete-current-vocabulary
test for `+f` with the fact that a neutral constant cannot be
a `Dual` endpoint.

This is a local *frontier certificate*, not yet a formal theorem
about maximality in the thesis's full diagram-extension relation.
-/

/-- The only two possible values at the unused ray ports of
the checked residual diagram, up to scoped-variable renaming. -/
def ResidualFrontierValue (r : Term σ) : Prop :=
  r = posF ∨ r = a

private theorem neutral_a_cannot_be_dual (r : Term σ) :
    ¬ Dual C a r := by
  rintro ⟨hc, _, _⟩
  simp [a, HasSelectedColour] at hc
  rcases hc with ⟨i, _⟩
  exact Fin.elim0 i

/-- Neither of the two residual free-ray shapes has an admissible
partner among ANY of the present-stage source ray shapes. -/
theorem residual_frontier_has_no_current_partner
    (r s : Term σ)
    (hr : ResidualFrontierValue r)
    (hs : CurrentTopLevelRay s) :
    ¬ Dual C r s := by
  rcases hr with hr | hr
  · subst r
    exact residual_positive_f_has_no_current_partner s hs
  · subst r
    exact neutral_a_cannot_be_dual s


/-!
## Reverse orientation of the frontier certificate

A dependency edge is undirected, while the source-inspired `Dual`
predicate is expressed using oriented substitutions. A forward-only
unmatchability theorem must not be silently used in the reverse
direction. The following proves both orientations separately.
-/

private theorem current_pos_g_not_dual_pos_f :
    ¬ Dual C posG posF := by
  rintro ⟨_, _, θ, h⟩
  simp [posG, posF, Term.rename, Term.opposite, Term.subst] at h
  cases h.1

private theorem current_neg_g_not_dual_pos_f :
    ¬ Dual C negG posF := by
  rintro ⟨_, _, θ, h⟩
  simp [negG, posF, Term.rename, Term.opposite, Term.subst] at h
  cases h.1

private theorem current_neg_gpos_g_not_dual_pos_f :
    ¬ Dual C negGposG posF := by
  rintro ⟨_, _, θ, h⟩
  simp [negGposG, posG, posF, Term.rename,
    Term.opposite, Term.subst] at h
  cases h.1

private theorem current_pos_f_not_dual_pos_f :
    ¬ Dual C posF posF := by
  rintro ⟨_, _, θ, h⟩
  simp [posF, Term.rename, Term.opposite, Term.subst] at h
  cases h.1

private theorem current_a_not_dual_pos_f :
    ¬ Dual C a posF :=
  neutral_a_cannot_be_dual posF

private theorem current_ray_not_dual_pos_f
    (s : Term σ) (hs : CurrentTopLevelRay s) :
    ¬ Dual C s posF := by
  rcases hs with hs | hs | hs | hs | hs <;> subst s
  · exact current_pos_g_not_dual_pos_f
  · exact current_neg_gpos_g_not_dual_pos_f
  · exact current_neg_g_not_dual_pos_f
  · exact current_pos_f_not_dual_pos_f
  · exact current_a_not_dual_pos_f

private theorem neutral_a_cannot_be_dual_on_right (s : Term σ) :
    ¬ Dual C s a := by
  rintro ⟨_, hc, _⟩
  simp [a, HasSelectedColour] at hc
  rcases hc with ⟨i, _⟩
  exact Fin.elim0 i

/-- The ray-injective extension argument may use either orientation
of an undirected dependency edge. Both possibilities are excluded. -/
theorem residual_frontier_bidirectionally_unmatchable
    (r s : Term σ)
    (hr : ResidualFrontierValue r)
    (hs : CurrentTopLevelRay s) :
    (¬ Dual C r s) ∧ (¬ Dual C s r) := by
  constructor
  · exact residual_frontier_has_no_current_partner r s hr hs
  · rcases hr with hr | hr
    · subst r
      exact current_ray_not_dual_pos_f s hs
    · subst r
      exact neutral_a_cannot_be_dual_on_right s


/-- Unmatchability is preserved when the two participating source
stars choose independent bijective alpha-renaming representatives.
This bridges raw example terms to the canonical alpha quotient, but
does not by itself prove the source-diagram extension maximality. -/
theorem residual_frontier_alpha_invariant
    (r s : Term σ)
    (hr : ResidualFrontierValue r)
    (hs : CurrentTopLevelRay s)
    (ρ τ : VariablePermutation) :
    (¬ Dual C (Term.rename ρ.forward r)
      (Term.rename τ.forward s)) ∧
    (¬ Dual C (Term.rename τ.forward s)
      (Term.rename ρ.forward r)) := by
  obtain ⟨hf, hb⟩ :=
    residual_frontier_bidirectionally_unmatchable r s hr hs
  constructor
  · intro h
    exact hf ((dual_rename_iff C r s ρ τ).mp h)
  · intro h
    exact hb ((dual_rename_iff C s r τ ρ).mp h)


/-!
## Exhaustiveness of the full source-star inventory

The earlier CurrentTopLevelRay proposition is a *syntactic list*.
Here we connect it to actual IndexedRay witnesses of the ambient
constellation, including raw representatives obtained by independent
bijective alpha-renamings.
-/

/-- Every indexed ray actually present in the chosen three-star
constellation has a value among the five enumerated shapes. -/
theorem canonical_ambient_ray_exhaustive
    (i : Nat) (r : IndexedRay stageTwoRaw i) :
    CurrentTopLevelRay r.value := by
  rcases r with ⟨n, star, found, j⟩
  by_cases h0 : i = 0
  · subst i
    have hh : (⟨n, star⟩ : RawStar σ) = ⟨1, leftStar⟩ := by
      apply Option.some.inj
      calc
        some (⟨n, star⟩ : RawStar σ) = stageTwoRaw 0 := found.symm
        _ = some ⟨1, leftStar⟩ := by simp [stageTwoRaw]
    cases hh
    exact Or.inl rfl
  by_cases h1 : i = 1
  · subst i
    have hh : (⟨n, star⟩ : RawStar σ) = ⟨2, unusedStar⟩ := by
      apply Option.some.inj
      calc
        some (⟨n, star⟩ : RawStar σ) = stageTwoRaw 1 := found.symm
        _ = some ⟨2, unusedStar⟩ := by simp [stageTwoRaw]
    cases hh
    have hj : j.val = 0 ∨ j.val = 1 := by
      have bound := j.isLt
      omega
    rcases hj with hj | hj
    · exact Or.inr (Or.inl (by simp [IndexedRay.value, unusedStar, hj]))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (by simp [IndexedRay.value, unusedStar, hj]))))
  by_cases h2 : i = 2
  · subst i
    have hh : (⟨n, star⟩ : RawStar σ) = ⟨3, sourceThird⟩ := by
      apply Option.some.inj
      calc
        some (⟨n, star⟩ : RawStar σ) = stageTwoRaw 2 := found.symm
        _ = some ⟨3, sourceThird⟩ := by simp [stageTwoRaw]
    cases hh
    have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by
      have bound := j.isLt
      omega
    rcases hj with hj | hj | hj
    · exact Or.inr (Or.inr (Or.inl
        (by simp [IndexedRay.value, sourceThird, hj])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (by simp [IndexedRay.value, sourceThird, hj]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (by simp [IndexedRay.value, sourceThird, hj]))))
  · have hnone : stageTwoRaw i = none := by
      simp [stageTwoRaw, h0, h1, h2]
    rw [hnone] at found
    cases found


/-- An indexed ray of a renamed raw constellation is a renaming
of the corresponding indexed ray of the original constellation.
The ray POSITION is identical; only its variables are renamed. -/
private theorem indexed_ray_of_renamed_constellation
    (Φ : RawConstellation σ) (ρ : Nat → VariablePermutation)
    (i : Nat)
    (r : IndexedRay (renameRawConstellation ρ Φ) i) :
    ∃ q : IndexedRay Φ i,
      r.index.val = q.index.val ∧
      r.value = Term.rename (ρ i).forward q.value := by
  rcases r with ⟨n, star, found, j⟩
  cases h : Φ i with
  | none =>
      simp [renameRawConstellation, h] at found
  | some base =>
      rcases base with ⟨m, baseStar⟩
      have hh : (⟨n, star⟩ : RawStar σ) =
          ⟨m, renameStar (ρ i).forward baseStar⟩ := by
        apply Option.some.inj
        calc
          some (⟨n, star⟩ : RawStar σ) =
              (renameRawConstellation ρ Φ) i := found.symm
          _ = some ⟨m, renameStar (ρ i).forward baseStar⟩ := by
            simp [renameRawConstellation, h, renameRawStar]
      cases hh
      exact ⟨{
        count := n
        star := baseStar
        found := h
        index := j
      }, rfl, rfl⟩

/-- Every ray at every star index of ANY raw presentation of the
alpha-quotient of Gamma2 has one of the five listed source shapes,
up to a genuine invertible renaming of variables. -/
theorem any_presentation_ambient_ray_exhaustive
    (ε : DiagramOver (quotientOfRaw stageTwoRaw) C)
    (i : Nat) (r : IndexedRay ε.raw i) :
    ∃ (t : Term σ) (ρ : VariablePermutation),
      CurrentTopLevelRay t ∧
      r.value = Term.rename ρ.forward t := by
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming δ ε
  change renameRawConstellation ρ stageTwoRaw = ε.raw at hρ
  let rr : IndexedRay (renameRawConstellation ρ stageTwoRaw) i := {
    count := r.count
    star := r.star
    found := by
      rw [hρ]
      exact r.found
    index := r.index
  }
  obtain ⟨q, _, hq⟩ :=
    indexed_ray_of_renamed_constellation stageTwoRaw ρ i rr
  refine ⟨q.value, ρ i, canonical_ambient_ray_exhaustive i q, ?_⟩
  exact hq


/-- Uniform unmatchability against every indexed source ray in
EVERY raw presentation of the same ambient alpha-constellation.
The candidate frontier ray may itself be independently renamed. -/
theorem arbitrary_presentation_frontier_unmatchable
    (ε : DiagramOver (quotientOfRaw stageTwoRaw) C)
    (i : Nat) (r : IndexedRay ε.raw i)
    (t : Term σ) (ht : ResidualFrontierValue t)
    (ρ : VariablePermutation) :
    (¬ Dual C (Term.rename ρ.forward t) r.value) ∧
    (¬ Dual C r.value (Term.rename ρ.forward t)) := by
  obtain ⟨s, τ, hs, hr⟩ :=
    any_presentation_ambient_ray_exhaustive ε i r
  rw [hr]
  exact residual_frontier_alpha_invariant t s ht hs ρ τ


/-- A ray at position one of the reinserted source-third template is
precisely the positive f ray, with no assumption on variable naming. -/
private theorem third_raw_position_one
    (q : IndexedRay stageTwoRaw 2)
    (hj : q.index.val = 1) : q.value = posF := by
  rcases q with ⟨n, star, found, j⟩
  have hh : (⟨n, star⟩ : RawStar σ) = ⟨3, sourceThird⟩ := by
    apply Option.some.inj
    calc
      some (⟨n, star⟩ : RawStar σ) = stageTwoRaw 2 := found.symm
      _ = some ⟨3, sourceThird⟩ := by simp [stageTwoRaw]
  cases hh
  change j.val = 1 at hj
  have hnot0 : j ≠ (0 : Fin 3) := by
    intro h
    subst j
    omega
  simp [IndexedRay.value, sourceThird, hj]

/-- The other unconsumed position is the neutral constant a. -/
private theorem third_raw_position_two
    (q : IndexedRay stageTwoRaw 2)
    (hj : q.index.val = 2) : q.value = a := by
  rcases q with ⟨n, star, found, j⟩
  have hh : (⟨n, star⟩ : RawStar σ) = ⟨3, sourceThird⟩ := by
    apply Option.some.inj
    calc
      some (⟨n, star⟩ : RawStar σ) = stageTwoRaw 2 := found.symm
      _ = some ⟨3, sourceThird⟩ := by simp [stageTwoRaw]
  cases hh
  change j.val = 2 at hj
  have hnot0 : j ≠ (0 : Fin 3) := by
    intro h
    subst j
    omega
  have hnot1 : j.val ≠ 1 := by omega
  simp [IndexedRay.value, sourceThird, hnot0, hnot1]

/-- An arbitrary raw representative of the third source template
has the correct residual value at both untouched ray POSITIONS.
This is stronger than merely knowing that its value occurs somewhere
in the ambient constellation. -/
theorem arbitrary_presentation_third_residual_position
    (ε : DiagramOver (quotientOfRaw stageTwoRaw) C)
    (r : IndexedRay ε.raw 2)
    (hj : r.index.val = 1 ∨ r.index.val = 2) :
    ∃ (t : Term σ) (ρ : VariablePermutation),
      ResidualFrontierValue t ∧
      r.value = Term.rename ρ.forward t := by
  obtain ⟨ρ, hρ⟩ := diagramOver_raw_renaming δ ε
  change renameRawConstellation ρ stageTwoRaw = ε.raw at hρ
  let rr : IndexedRay (renameRawConstellation ρ stageTwoRaw) 2 := {
    count := r.count
    star := r.star
    found := by
      rw [hρ]
      exact r.found
    index := r.index
  }
  obtain ⟨q, hpos, hval⟩ :=
    indexed_ray_of_renamed_constellation stageTwoRaw ρ 2 rr
  rcases hj with hj | hj
  · have hq : q.index.val = 1 := hpos.symm.trans hj
    refine ⟨posF, ρ 2, Or.inl rfl, ?_⟩
    have hrefl : rr.value = r.value := rfl
    rw [← hrefl]
    simpa only [third_raw_position_one q hq] using hval
  · have hq : q.index.val = 2 := hpos.symm.trans hj
    refine ⟨a, ρ 2, Or.inr rfl, ?_⟩
    have hrefl : rr.value = r.value := rfl
    rw [← hrefl]
    simpa only [third_raw_position_two q hq] using hval


/-!
## Any new attached edge must cross the two precise residual ports

The generic extension lemma now combines with the exact two-port
classification of this particular diagram. The source and target
orientations are treated separately, without assuming symmetry of
the operational ray equation.
-/

/-- Every genuinely new edge touching the candidate diagram at its
source end is attached at vertex 1, at either port 1 or port 2. -/
theorem new_left_extension_edge_uses_residual_port
    {ε : DiagramOver (quotientOfRaw stageTwoRaw) C}
    (f : DiagramEmbedding δ ε)
    (hi : DiagramRayInjective ε)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hsrc : ε.diagram.presentation.graph.source e =
      f.vertex.forward v)
    (hnew : ∀ t, f.edge.forward t ≠ e) :
    v = (1 : Fin 2) ∧
    ((ε.diagram.presentation.leftPort e).position = 1 ∨
      (ε.diagram.presentation.leftPort e).position = 2) := by
  have hp := new_left_edge_forces_free_port f hi v e hsrc hnew
  have hc := onlyFOrAFree
    ⟨v, (ε.diagram.presentation.leftPort e).position⟩ hp
  rcases hc with h | h
  · exact ⟨congrArg RayPort.vertex h,
      Or.inl (congrArg RayPort.position h)⟩
  · exact ⟨congrArg RayPort.vertex h,
      Or.inr (congrArg RayPort.position h)⟩

/-- The same result for a new edge that reaches the old diagram
through its target end. -/
theorem new_right_extension_edge_uses_residual_port
    {ε : DiagramOver (quotientOfRaw stageTwoRaw) C}
    (f : DiagramEmbedding δ ε)
    (hi : DiagramRayInjective ε)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hdst : ε.diagram.presentation.graph.target e =
      f.vertex.forward v)
    (hnew : ∀ t, f.edge.forward t ≠ e) :
    v = (1 : Fin 2) ∧
    ((ε.diagram.presentation.rightPort e).position = 1 ∨
      (ε.diagram.presentation.rightPort e).position = 2) := by
  have hp := new_right_edge_forces_free_port f hi v e hdst hnew
  have hc := onlyFOrAFree
    ⟨v, (ε.diagram.presentation.rightPort e).position⟩ hp
  rcases hc with h | h
  · exact ⟨congrArg RayPort.vertex h,
      Or.inl (congrArg RayPort.position h)⟩
  · exact ⟨congrArg RayPort.vertex h,
      Or.inr (congrArg RayPort.position h)⟩


/-!
## Excluding new edges at the chosen diagram itself

The following bridge combines source-template labels, index-preserving
alpha-renaming, and the actual edge-duality certificate of a proposed
extension. No finite occurrence bound is assumed.
-/

private theorem value_after_index_cast
    (Φ : RawConstellation σ) {i j : Nat}
    (h : i = j) (r : IndexedRay Φ i) :
    (h ▸ r).value = r.value := by
  cases h
  rfl

private theorem position_after_index_cast
    (Φ : RawConstellation σ) {i j : Nat}
    (h : i = j) (r : IndexedRay Φ i) :
    (h ▸ r).index.val = r.index.val := by
  cases h
  rfl

/-- A genuinely new left-attached edge would have to use +f or a
at the third source star, but no compatible right endpoint exists
in any raw presentation of Gamma2. -/
theorem no_new_left_extension_edge
    {ε : DiagramOver (quotientOfRaw stageTwoRaw) C}
    (f : DiagramEmbedding δ ε)
    (hi : DiagramRayInjective ε)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hsrc : ε.diagram.presentation.graph.source e =
      f.vertex.forward v) :
    ∃ t, f.edge.forward t = e := by
  classical
  apply Classical.byContradiction
  intro hnot
  have hnew : ∀ t, f.edge.forward t ≠ e := by
    intro t ht
    exact hnot ⟨t, ht⟩
  obtain ⟨hv, hpos⟩ :=
    new_left_extension_edge_uses_residual_port f hi v e hsrc hnew
  have hlabel :
      ε.diagram.presentation.map.vertex
        (ε.diagram.presentation.graph.source e) = 2 := by
    calc
      ε.diagram.presentation.map.vertex
          (ε.diagram.presentation.graph.source e) =
        ε.diagram.presentation.map.vertex (f.vertex.forward v) :=
          congrArg ε.diagram.presentation.map.vertex hsrc
      _ = δ.diagram.presentation.map.vertex v := (f.starLabel v).symm
      _ = 2 := by rw [hv]; rfl
  have hs :
      (ε.diagram.presentation.map.edge e).source = 2 :=
    (ε.diagram.presentation.map.preservesSource e).trans hlabel
  let ray : IndexedRay ε.raw 2 :=
    hs ▸ (ε.diagram.presentation.map.edge e).left
  have hposition :
      ray.index.val = 1 ∨ ray.index.val = 2 := by
    have hp :
        (ε.diagram.presentation.map.edge e).left.index.val = 1 ∨
        (ε.diagram.presentation.map.edge e).left.index.val = 2 := by
      simpa [DiagramPresentation.leftPort] using hpos
    have heq := position_after_index_cast ε.raw hs
      (ε.diagram.presentation.map.edge e).left
    change ray.index.val =
      (ε.diagram.presentation.map.edge e).left.index.val at heq
    rw [heq]
    exact hp
  obtain ⟨t, ρ, ht, hray⟩ :=
    arbitrary_presentation_third_residual_position ε ray hposition
  have hd := arbitrary_presentation_frontier_unmatchable
    ε (ε.diagram.presentation.map.edge e).target
    (ε.diagram.presentation.map.edge e).right t ht ρ
  have heq := value_after_index_cast ε.raw hs
    (ε.diagram.presentation.map.edge e).left
  change ray.value =
    (ε.diagram.presentation.map.edge e).left.value at heq
  have he : Dual C (Term.rename ρ.forward t)
      (ε.diagram.presentation.map.edge e).right.value := by
    rw [← hray, heq]
    exact (ε.diagram.presentation.map.edge e).dual
  exact hd.1 he


/-- The other edge orientation is impossible by the reverse,
independently proved, universal duality obstruction. -/
theorem no_new_right_extension_edge
    {ε : DiagramOver (quotientOfRaw stageTwoRaw) C}
    (f : DiagramEmbedding δ ε)
    (hi : DiagramRayInjective ε)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (e : Fin ε.diagram.presentation.graph.edgeCount)
    (hdst : ε.diagram.presentation.graph.target e =
      f.vertex.forward v) :
    ∃ t, f.edge.forward t = e := by
  classical
  apply Classical.byContradiction
  intro hnot
  have hnew : ∀ t, f.edge.forward t ≠ e := by
    intro t ht
    exact hnot ⟨t, ht⟩
  obtain ⟨hv, hpos⟩ :=
    new_right_extension_edge_uses_residual_port f hi v e hdst hnew
  have hlabel :
      ε.diagram.presentation.map.vertex
        (ε.diagram.presentation.graph.target e) = 2 := by
    calc
      ε.diagram.presentation.map.vertex
          (ε.diagram.presentation.graph.target e) =
        ε.diagram.presentation.map.vertex (f.vertex.forward v) :=
          congrArg ε.diagram.presentation.map.vertex hdst
      _ = δ.diagram.presentation.map.vertex v := (f.starLabel v).symm
      _ = 2 := by rw [hv]; rfl
  have hs :
      (ε.diagram.presentation.map.edge e).target = 2 :=
    (ε.diagram.presentation.map.preservesTarget e).trans hlabel
  let ray : IndexedRay ε.raw 2 :=
    hs ▸ (ε.diagram.presentation.map.edge e).right
  have hposition :
      ray.index.val = 1 ∨ ray.index.val = 2 := by
    have hp :
        (ε.diagram.presentation.map.edge e).right.index.val = 1 ∨
        (ε.diagram.presentation.map.edge e).right.index.val = 2 := by
      simpa [DiagramPresentation.rightPort] using hpos
    have heq := position_after_index_cast ε.raw hs
      (ε.diagram.presentation.map.edge e).right
    change ray.index.val =
      (ε.diagram.presentation.map.edge e).right.index.val at heq
    rw [heq]
    exact hp
  obtain ⟨t, ρ, ht, hray⟩ :=
    arbitrary_presentation_third_residual_position ε ray hposition
  have hd := arbitrary_presentation_frontier_unmatchable
    ε (ε.diagram.presentation.map.edge e).source
    (ε.diagram.presentation.map.edge e).left t ht ρ
  have heq := value_after_index_cast ε.raw hs
    (ε.diagram.presentation.map.edge e).right
  change ray.value =
    (ε.diagram.presentation.map.edge e).right.value at heq
  have he : Dual C
      (ε.diagram.presentation.map.edge e).left.value
      (Term.rename ρ.forward t) := by
    rw [← hray, heq]
    exact (ε.diagram.presentation.map.edge e).dual
  exact hd.2 he

/-- Both endpoint orientations of every edge incident to an existing
vertex are accounted for by the old edge-image. -/
theorem candidate_incidence_complete
    {ε : DiagramOver (quotientOfRaw stageTwoRaw) C}
    (f : DiagramEmbedding δ ε)
    (hi : DiagramRayInjective ε) :
    (∀ (v : Fin δ.diagram.presentation.graph.vertexCount)
      (e : Fin ε.diagram.presentation.graph.edgeCount),
      ε.diagram.presentation.graph.source e = f.vertex.forward v →
        ∃ t, f.edge.forward t = e) ∧
    (∀ (v : Fin δ.diagram.presentation.graph.vertexCount)
      (e : Fin ε.diagram.presentation.graph.edgeCount),
      ε.diagram.presentation.graph.target e = f.vertex.forward v →
        ∃ t, f.edge.forward t = e) :=
  ⟨no_new_left_extension_edge f hi,
   no_new_right_extension_edge f hi⟩

/-- The chosen diagram has no proper ray-injective extension over the
fixed second-stage constellation, including arbitrarily many newly
introduced star occurrences. -/
theorem candidate_embedding_is_iso
    {ε : DiagramOver (quotientOfRaw stageTwoRaw) C}
    (f : DiagramEmbedding δ ε)
    (hi : DiagramRayInjective ε) :
    Nonempty (DiagramOverIsomorphism δ ε) := by
  obtain ⟨hl, hr⟩ := candidate_incidence_complete f hi
  exact incidence_complete_embedding_is_iso f hl hr


/-!
## Complete saturation in the explicitly ray-injective source quotient

The representative-level edge exclusion proves that ANY connected
ray-injective extension of the chosen diagram is a diagram isomorphism.
Here that property is transported to the canonical source-diagram
quotient; a particular raw presentation is not privileged.
This is deliberately NOT a claim about Eng's different §49.21
free-ray formula or about the full hyperexecution multiset.
-/

private def candidateClass :
    RayInjectiveDiagram (quotientOfRaw stageTwoRaw) C :=
  ⟨sourceDiagramOf δ, rayInjective⟩

/-- The checked Gamma2 two-vertex, one-g-edge diagram is structurally
saturated among all finite connected RAY-INJECTIVE diagrams over
the same alpha-quotiented Gamma2, including unbounded repetition
of the available source star templates. -/
theorem candidate_rayInjectiveSaturated :
    RayInjectiveSaturated candidateClass := by
  intro e hext
  have hext' : SourceExtension candidateClass.val e.val := hext
  have hcopy : SourceExtension candidateClass.val e.val := hext'
  obtain ⟨δ', ε', hd, he, ⟨f⟩⟩ := hcopy
  have hchosen : sourceDiagramOf δ = candidateClass.val := rfl
  obtain ⟨g⟩ : Nonempty (DiagramEmbedding δ ε') :=
    sourceExtension_all_presentations hext' δ ε' hchosen he
  have hi : DiagramRayInjective ε' := by
    have h : (sourceDiagramOf ε').rayInjective := by
      rw [he]
      exact e.property
    exact h
  obtain ⟨iso⟩ := candidate_embedding_is_iso g hi
  have hEq : e.val = candidateClass.val := by
    calc
      e.val = sourceDiagramOf ε' := he.symm
      _ = sourceDiagramOf δ := (sourceDiagram_eq_of_iso iso).symm
      _ = candidateClass.val := hchosen
  change SourceExtension e.val candidateClass.val
  rw [← hEq]
  exact sourceExtension_refl e.val


/-!
## §49.21 source-fidelity diagnostic: global vs diagram-local free rays

The preceding source-inspired quotient theorem proves that our selected
Gamma2 diagram is saturated with exactly two unused occurrence ports.

The thesis's PRINTED §49.21 instead uses degree-zero INDEXED SOURCE
RAYS in the ambient dependency graph.  The following predicate is an
explicit bidirectional no-dependency-edge test; it is deliberately not
called `FreePort`. A degree-zero source position may belong to a
template never used by the chosen diagram.
-/

/-- No available source ray forms a Dual dependency edge with this
specific indexed source ray, in either undirected orientation. This
is the source-inspired degree-zero criterion, not the local FreePort
criterion. -/
def AmbientRayIsolated (i : Nat)
    (r : IndexedRay stageTwoRaw i) : Prop :=
  ∀ (k : Nat) (s : IndexedRay stageTwoRaw k),
    (¬ Dual C r.value s.value) ∧ (¬ Dual C s.value r.value)

/-- The second source template is [-g(+g(X)),a]; its a ray is at
position one. Our selected diagram does NOT use this template. -/
private def unusedMiddleA : IndexedRay stageTwoRaw 1 where
  count := 2
  star := unusedStar
  found := by simp [stageTwoRaw]
  index := 1

private def retainedThirdF : IndexedRay stageTwoRaw 2 where
  count := 3
  star := sourceThird
  found := by simp [stageTwoRaw]
  index := 1

private def retainedThirdA : IndexedRay stageTwoRaw 2 where
  count := 3
  star := sourceThird
  found := by simp [stageTwoRaw]
  index := 2

private theorem middle_a_value : unusedMiddleA.value = a := by
  rfl
private theorem third_f_value : retainedThirdF.value = posF := by
  rfl
private theorem third_a_value : retainedThirdA.value = a := by
  rfl

private theorem isolated_of_frontier
    (i : Nat) (r : IndexedRay stageTwoRaw i)
    (hr : ResidualFrontierValue r.value) :
    AmbientRayIsolated i r := by
  intro k s
  have hs : CurrentTopLevelRay s.value :=
    canonical_ambient_ray_exhaustive k s
  exact residual_frontier_bidirectionally_unmatchable
    r.value s.value hr hs

/-- An extra globally degree-zero ray, coming from the MIDDLE source
template which does not appear at any vertex of the chosen diagram. -/
theorem absent_middle_a_is_globally_isolated :
    AmbientRayIsolated 1 unusedMiddleA := by
  apply isolated_of_frontier
  exact Or.inr middle_a_value

/-- The two occurrence-free rays of the chosen diagram also have
degree zero in the entire current source dependency graph. -/
theorem retained_f_is_globally_isolated :
    AmbientRayIsolated 2 retainedThirdF := by
  apply isolated_of_frontier
  exact Or.inl third_f_value

theorem retained_a_is_globally_isolated :
    AmbientRayIsolated 2 retainedThirdA := by
  apply isolated_of_frontier
  exact Or.inr third_a_value

/-- No vertex of the saturated two-vertex diagram has source label 1.
Thus the ambient degree-zero middle-template a ray is not an
occurrence-local ray of the selected diagram at all. -/
theorem middle_source_template_absent_from_diagram :
    ∀ v : Fin δ.diagram.presentation.graph.vertexCount,
      δ.diagram.presentation.map.vertex v ≠ 1 := by
  intro v
  have casesV : v = (0 : Fin 2) ∨ v = (1 : Fin 2) := by
    by_cases hv : v.val = 0
    · exact Or.inl (Fin.ext hv)
    · have bound := v.isLt
      change v.val < 2 at bound
      have hv1 : v.val = 1 := by omega
      exact Or.inr (Fin.ext hv1)
  rcases casesV with hv | hv
  · subst v
    decide
  · subst v
    decide

/-- Three DISTINCT indexed template-ray positions satisfy the
global degree-zero interpretation. This is a lower bound, NOT a
claim to have exhausted the entire ambient dependency graph. -/
theorem three_ambient_isolated_positions :
    AmbientRayIsolated 1 unusedMiddleA ∧
    AmbientRayIsolated 2 retainedThirdF ∧
    AmbientRayIsolated 2 retainedThirdA :=
  ⟨absent_middle_a_is_globally_isolated,
   retained_f_is_globally_isolated,
   retained_a_is_globally_isolated⟩

/-- The global criterion has a witness at template index 1 although
there is NO vertex in the local diagram bearing that label. -/
theorem ambient_local_free_ray_discrepancy :
    AmbientRayIsolated 1 unusedMiddleA ∧
    ¬ (∃ v : Fin δ.diagram.presentation.graph.vertexCount,
      δ.diagram.presentation.map.vertex v = 1) := by
  refine ⟨absent_middle_a_is_globally_isolated, ?_⟩
  rintro ⟨v, hv⟩
  exact middle_source_template_absent_from_diagram v hv


/-!
## Exact ambient dependency-isolated inventory, not just a lower bound

A source ray at an unlisted position must be one of the three g-head
rays. Each has an actual dual in the same ambient constellation.
The nested-g ray needs a nonidentity unifier after opposite and
independent renaming; it is not discarded by a head-only check.
-/

private theorem pos_g_dual_middle_negative_g :
    Dual C posG negGposG := by
  let θ : Nat → Term σ := fun x =>
    if x = 0 then
      .app (.colour false 0 (Or.inl rfl)) (fun _ => .var 1)
    else .var x
  refine ⟨Or.inl trivial, Or.inl trivial, θ, ?_⟩
  rfl

private theorem left_g_not_isolated :
    ¬ AmbientRayIsolated 0 leftRay := by
  intro h
  have hd := (h 2 rightRay).1
  exact hd (by
    simpa [IndexedRay.value, leftRay, rightRay,
      leftStar, sourceThird] using pos_neg_g_dual)

private theorem third_g_not_isolated :
    ¬ AmbientRayIsolated 2 rightRay := by
  intro h
  have hd := (h 0 leftRay).2
  exact hd (by
    simpa [IndexedRay.value, leftRay, rightRay,
      leftStar, sourceThird] using pos_neg_g_dual)

private def middleNegativeG : IndexedRay stageTwoRaw 1 where
  count := 2
  star := unusedStar
  found := by simp [stageTwoRaw]
  index := 0

private theorem middle_g_not_isolated :
    ¬ AmbientRayIsolated 1 middleNegativeG := by
  intro h
  have hd := (h 0 leftRay).2
  exact hd (by
    simpa [IndexedRay.value, middleNegativeG, leftRay,
      unusedStar, leftStar] using pos_g_dual_middle_negative_g)

/-- Exactly three INDEXED ray positions have zero ambient dependency
degree, even when the dependency graph may admit star repetitions. -/
theorem ambient_isolated_position_exact
    (i : Nat) (r : IndexedRay stageTwoRaw i)
    (h : AmbientRayIsolated i r) :
    (i = 1 ∧ r.index.val = 1) ∨
    (i = 2 ∧ (r.index.val = 1 ∨ r.index.val = 2)) := by
  rcases r with ⟨n, star, found, j⟩
  by_cases h0 : i = 0
  · subst i
    have hh : (⟨n, star⟩ : RawStar σ) = ⟨1, leftStar⟩ := by
      apply Option.some.inj
      calc
        some (⟨n, star⟩ : RawStar σ) = stageTwoRaw 0 := found.symm
        _ = some ⟨1, leftStar⟩ := by simp [stageTwoRaw]
    cases hh
    have hr : (⟨1, leftStar, found, j⟩ : IndexedRay stageTwoRaw 0) =
        leftRay := by
      have hj0 : j = (0 : Fin 1) := Fin.ext (by omega)
      subst j
      rfl
    have hb : AmbientRayIsolated 0 leftRay := by
      simpa only [hr] using h
    exact False.elim (left_g_not_isolated hb)
  by_cases h1 : i = 1
  · subst i
    have hh : (⟨n, star⟩ : RawStar σ) = ⟨2, unusedStar⟩ := by
      apply Option.some.inj
      calc
        some (⟨n, star⟩ : RawStar σ) = stageTwoRaw 1 := found.symm
        _ = some ⟨2, unusedStar⟩ := by simp [stageTwoRaw]
    cases hh
    have hj : j.val = 0 ∨ j.val = 1 := by
      have b := j.isLt
      omega
    rcases hj with hj | hj
    · have hr : (⟨2, unusedStar, found, j⟩ :
          IndexedRay stageTwoRaw 1) = middleNegativeG := by
        have hj0 : j = (0 : Fin 2) := Fin.ext hj
        subst j
        rfl
      have hb : AmbientRayIsolated 1 middleNegativeG := by
        simpa only [hr] using h
      exact False.elim (middle_g_not_isolated hb)
    · exact Or.inl ⟨rfl, hj⟩
  by_cases h2 : i = 2
  · subst i
    have hh : (⟨n, star⟩ : RawStar σ) = ⟨3, sourceThird⟩ := by
      apply Option.some.inj
      calc
        some (⟨n, star⟩ : RawStar σ) = stageTwoRaw 2 := found.symm
        _ = some ⟨3, sourceThird⟩ := by simp [stageTwoRaw]
    cases hh
    have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by
      have b := j.isLt
      omega
    rcases hj with hj | hj | hj
    · have hr : (⟨3, sourceThird, found, j⟩ :
          IndexedRay stageTwoRaw 2) = rightRay := by
        have hj0 : j = (0 : Fin 3) := Fin.ext hj
        subst j
        rfl
      have hb : AmbientRayIsolated 2 rightRay := by
        simpa only [hr] using h
      exact False.elim (third_g_not_isolated hb)
    · exact Or.inr ⟨rfl, Or.inl hj⟩
    · exact Or.inr ⟨rfl, Or.inr hj⟩
  · have hnone : stageTwoRaw i = none := by
      simp [stageTwoRaw, h0, h1, h2]
    rw [hnone] at found
    cases found


/-!
## Conditional literal-global output candidate and variable scope

The thesis §49.34 is NOT identified with this definition.  We
instantiate the three ambient isolated source ray positions, using
the CHECKED principal solution for source-vertex 2 and using the
ground constant a for the absent source-vertex 1.

The absent template's a has no variables, so this particular
additional global ray is independent of choosing any hypothetical
variable scope for it. For non-ground absent source rays, extending
a vertex-scoped unifier would need an extra convention.
-/

/-- A neutral ground ray can be scoped at any diagram vertex with
the same resulting scoped term: no variable can inherit that scope. -/
private theorem ground_a_scope_independent
    (v w : Fin 2) :
    ScopedTerm.fromTerm v a = ScopedTerm.fromTerm w a := by
  change ScopedTerm.app (.plain 2) _ = ScopedTerm.app (.plain 2) _
  congr 1
  funext j
  exact Fin.elim0 j

/-- A deliberately CONDITIONAL three-position output bookkeeping
choice, NOT the verified definition of Eng's §49.34 actualisation.
The position order is middle a, retained third +f, retained third a.
No source-template-index or occurrence identity is forgotten by
the Fin 3 index before the actualisation value is computed. -/
private def literalGlobalCandidateValue
    (j : Fin 3) : ScopedTerm σ (Fin 2) :=
  if j.val = 0 then
    ScopedTerm.fromTerm (0 : Fin 2) a
  else if j.val = 1 then
    principal.actualiseAt fFreeRay
  else
    principal.actualiseAt aFreeRay

/-- Conditional global bookkeeping yields values a, +f, a, rather
than the two-value occurrence-local output +f, a. -/
theorem literal_global_candidate_values :
    literalGlobalCandidateValue (0 : Fin 3) =
      ScopedTerm.fromTerm (1 : Fin 2) a ∧
    literalGlobalCandidateValue (1 : Fin 3) =
      ScopedTerm.fromTerm (1 : Fin 2) posF ∧
    literalGlobalCandidateValue (2 : Fin 3) =
      ScopedTerm.fromTerm (1 : Fin 2) a := by
  constructor
  · simpa [literalGlobalCandidateValue] using
      ground_a_scope_independent (0 : Fin 2) (1 : Fin 2)
  constructor
  · change principal.actualiseAt fFreeRay =
      ScopedTerm.fromTerm (1 : Fin 2) posF
    exact actualisationRetainsPositiveF
  · change principal.actualiseAt aFreeRay =
      ScopedTerm.fromTerm (1 : Fin 2) a
    exact actualisationRetainsA

end TranscendentalSyntax.SourceStellar.StageTwoResidual
