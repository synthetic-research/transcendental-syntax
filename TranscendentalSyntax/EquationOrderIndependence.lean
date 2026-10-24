import TranscendentalSyntax.ScopedElementaryUnification
import TranscendentalSyntax.FinitePrincipalMGUExistence

/-!
# Principal equation solving is order-independent up to common instances

This module concerns the order in which equations are solved. ES2022
Thm A.6 and thesis §B.2.4 state that the unification algorithm is
confluent: a solvable problem has a unique solution up to renaming
(ES2022), and every partial execution from a solvable problem extends to a
successful one (thesis). Here the order is the choice of the equation
solved first; the Martelli–Montanari rules themselves (ES2022 Def A.5,
thesis §B.2.1) are not formalised.

The *source first-order equation layer* admits a precise order
independence result: choose ANY indexed equation as the first equation;
solve it principally, then solve its substituted indexed remainder
principally. Regardless of the first choice, the two completed
substitutions universally factor through one another. In particular
they produce mutually uniform instances of every indexed family of
fully coloured observation terms. The proof uses only that both completed
substitutions are principal, so any two principal solutions are related in
the same way (compare `actualisations_mutual_instances`).

This is **not** the confluence of execution (ES2022 Thm 3.18): we neither
construct contracted source diagrams nor compare execution output
occurrences. The source fragment here has explicit first-order syntactic
equality, not subjective colour matching. The singleton-MGU existence
hypothesis is visible because primary modules may not import the bridge,
which proves it for every signature
(`ScopedEquation.singleMGUExists_fromCertifiedBinary`, in
`BinaryUnifierCorrespondence`).
-/

namespace TranscendentalSyntax.SourceStellar

namespace EquationOrderIndependence

variable {σ : Signature} {V : Type}

/-- Record the *actual chosen first equation* and its principal
remainder solution, rather than giving the final MGU abstractly.
Equation indices remain distinct even for duplicate equations. -/
structure SelectedFirst
    {n : Nat} (P : Fin n → ScopedEquation σ V) (e : Fin n) where
  first : ScopedEquation.PrincipalUnifier (P e)
  rest : ScopedEquation.PrincipalFamilySolution
    (ScopedEquation.fusionRemainder P e first)

/-- The principal substitution produced by this *particular*
selection-first process, as constructed in the source equation model. -/
def SelectedFirst.full
    {n : Nat} {P : Fin n → ScopedEquation σ V}
    {e : Fin n} (w : SelectedFirst P e) :
    ScopedEquation.PrincipalFamilySolution P :=
  ScopedEquation.PrincipalFamilySolution.afterFusion
    P e w.first w.rest

/-- Every choice of the first equation is available, on a jointly
solvable finite indexed system, provided individual solvable equations
have mathematical MGUs. The remainder's principality is derived by
finite-family induction; it is *not* an assumed whole-MGU witness. -/
theorem selectedFirst_exists
    (hMGU : ScopedEquation.SingleEquationMGUExists σ V)
    (n : Nat)
    (P : Fin n → ScopedEquation σ V)
    (hs : ScopedEquation.FamilySolvable P)
    (e : Fin n) :
    Nonempty (SelectedFirst P e) := by
  obtain ⟨η, hη⟩ := hs
  obtain ⟨u⟩ := hMGU (P e) ⟨η, hη e⟩
  let R := ScopedEquation.fusionRemainder P e u
  let index := omitFinPosition e
  let Q : Fin (n - 1) → ScopedEquation σ V :=
    fun i => R (index.forward i)
  have hR : ScopedEquation.FamilySolvable R :=
    (ScopedEquation.familySolvable_fusionRemainder_iff P e u).mpr
      ⟨η, hη⟩
  obtain ⟨ρ, hρ⟩ := hR
  have hQ : ScopedEquation.FamilySolvable Q :=
    ⟨ρ, fun i => hρ (index.forward i)⟩
  obtain ⟨r⟩ :=
    ScopedEquation.PrincipalFamilySolution.exists_fin_of_singleMGU
      hMGU (n - 1) Q hQ
  exact ⟨{
    first := u
    rest := ScopedEquation.PrincipalFamilySolution.reindex R index r
  }⟩

/-- Distinct selection orders yield final substitutions that factor
through each other on *all* old occurrence-scoped variables. This
statement does not assert that the two MGU presentations are equal. -/
theorem selectedFirst_mutual_factorization
    {n : Nat} {P : Fin n → ScopedEquation σ V}
    {e f : Fin n}
    (a : SelectedFirst P e)
    (b : SelectedFirst P f) :
    (∃ μ : V → Nat → ScopedTerm σ V,
      ∀ v x, b.full.substitution v x =
        ScopedTerm.subst μ (a.full.substitution v x)) ∧
    (∃ ν : V → Nat → ScopedTerm σ V,
      ∀ v x, a.full.substitution v x =
        ScopedTerm.subst ν (b.full.substitution v x)) := by
  constructor
  · exact a.full.principal b.full.substitution b.full.solves
  · exact b.full.principal a.full.substitution a.full.solves

/-- One factoring substitution applies to the *entire observation
family*, not a different substitution independently chosen for each
ray. This includes fully coloured and arbitrarily nested terms. -/
theorem selectedFirst_allObservations_mutual_instances
    {n : Nat} {P : Fin n → ScopedEquation σ V}
    {e f : Fin n}
    (a : SelectedFirst P e)
    (b : SelectedFirst P f)
    {J : Type} (read : J → ScopedTerm σ V) :
    (∃ μ : V → Nat → ScopedTerm σ V,
      ∀ j : J,
        ScopedTerm.subst μ
          (ScopedTerm.subst a.full.substitution (read j)) =
        ScopedTerm.subst b.full.substitution (read j)) ∧
    (∃ ν : V → Nat → ScopedTerm σ V,
      ∀ j : J,
        ScopedTerm.subst ν
          (ScopedTerm.subst b.full.substitution (read j)) =
        ScopedTerm.subst a.full.substitution (read j)) := by
  obtain ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩ :=
    selectedFirst_mutual_factorization a b
  constructor
  · refine ⟨μ, ?_⟩
    intro j
    rw [ScopedTerm.subst_comp]
    have hf :
        (fun v x => ScopedTerm.subst μ (a.full.substitution v x)) =
        b.full.substitution := by
      funext v x
      exact (hμ v x).symm
    rw [hf]
  · refine ⟨ν, ?_⟩
    intro j
    rw [ScopedTerm.subst_comp]
    have hf :
        (fun v x => ScopedTerm.subst ν (b.full.substitution v x)) =
        a.full.substitution := by
      funext v x
      exact (hν v x).symm
    rw [hf]

/-- A direct, source-level order-independence existence statement:
ANY pair of first-equation choices yields solutions related by a
single, uniform factorization in both directions for ALL readouts. -/
theorem any_two_first_choices_coherent
    (hMGU : ScopedEquation.SingleEquationMGUExists σ V)
    (n : Nat)
    (P : Fin n → ScopedEquation σ V)
    (hs : ScopedEquation.FamilySolvable P)
    (e f : Fin n)
    {J : Type} (read : J → ScopedTerm σ V) :
    ∃ a : SelectedFirst P e,
      ∃ b : SelectedFirst P f,
        (∃ μ : V → Nat → ScopedTerm σ V,
          ∀ j : J,
            ScopedTerm.subst μ
              (ScopedTerm.subst a.full.substitution (read j)) =
            ScopedTerm.subst b.full.substitution (read j)) ∧
        (∃ ν : V → Nat → ScopedTerm σ V,
          ∀ j : J,
            ScopedTerm.subst ν
              (ScopedTerm.subst b.full.substitution (read j)) =
            ScopedTerm.subst a.full.substitution (read j)) := by
  obtain ⟨a⟩ := selectedFirst_exists hMGU n P hs e
  obtain ⟨b⟩ := selectedFirst_exists hMGU n P hs f
  exact ⟨a, b, selectedFirst_allObservations_mutual_instances a b read⟩

/-!
## Checked boundary: do not strengthen coherence to literal equality

Even one plain variable equation admits two different source-principal
substitutions: X ↦ Y versus Y ↦ X. They produce mutually specializing
families, but the chosen presentations do not coincide.
-/

private def varEquation : ScopedEquation σ Unit :=
  ⟨.var () 0, .var () 1⟩

private noncomputable def orientLeft :
    ScopedEquation.PrincipalUnifier (varEquation : ScopedEquation σ Unit) :=
  ScopedEquation.principalVarEquation () 0 (.var () 1)
    (by
      change ¬ (() = () ∧ 1 = 0)
      decide)

private noncomputable def orientRight :
    ScopedEquation.PrincipalUnifier (varEquation : ScopedEquation σ Unit) :=
  ScopedEquation.principalVarEquationRight () 1 (.var () 0)
    (by
      change ¬ (() = () ∧ 0 = 1)
      decide)

/-- Two bona fide most-general solutions of the SAME source equation
are not literally the same function on variables. -/
theorem principal_representatives_can_differ :
    (orientLeft (σ := σ)).substitution () 0 ≠
      (orientRight (σ := σ)).substitution () 0 := by
  change
    (ScopedTerm.single () 0 (.var () 1) () 0 :
      ScopedTerm σ Unit) ≠
    ScopedTerm.single () 1 (.var () 0) () 0
  rw [ScopedTerm.single_self]
  rw [ScopedTerm.single_other () () 1 0 (.var () 0)
    (by decide)]
  intro h
  cases h

/-- Nevertheless the two different selected MGUs can each be
instantiated to the other. This is the exact equality notion supplied
by principality rather than choosing a canonical variable orientation. -/
theorem distinct_representatives_mutually_factor :
    (∃ μ : Unit → Nat → ScopedTerm σ Unit,
      ∀ v x, (orientRight (σ := σ)).substitution v x =
        ScopedTerm.subst μ ((orientLeft (σ := σ)).substitution v x)) ∧
    (∃ ν : Unit → Nat → ScopedTerm σ Unit,
      ∀ v x, (orientLeft (σ := σ)).substitution v x =
        ScopedTerm.subst ν ((orientRight (σ := σ)).substitution v x)) := by
  constructor
  · exact (orientLeft (σ := σ)).principal
      (orientRight (σ := σ)).substitution
      (orientRight (σ := σ)).solves
  · exact (orientRight (σ := σ)).principal
      (orientLeft (σ := σ)).substitution
      (orientLeft (σ := σ)).solves


end EquationOrderIndependence

open EquationOrderIndependence

variable {σ : Signature}

/-!
## Specialization to actual old occurrence-indexed source diagrams

All fully coloured free-ray terms of a source diagram may be evaluated
against either selection-first principal solution. Their comparison
is UNIFORM in the original free-port occurrence family, preserving
duplicate ray values under distinct ports. No contraction, re-scoping,
saturation or output quotient is introduced.
-/

/-- Real principal global source solution produced by choosing a
particular original graph edge first in the *equation* solver. -/
def DiagramOver.sourceOrderPrincipal
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount)
    (w : SelectedFirst δ.underlyingProblem e) :
    δ.PrincipalProblemSolution where
  substitution := w.full.substitution
  solves := w.full.solves
  principal := w.full.principal

/-- For any two selected graph edges, both orders of the equation
elimination path exist and produce mutually uniform instances of
the actual old source diagram's fully coloured, occurrence-indexed
free-ray actualisations.

This is the **old graph's global equation solving**; it does not
compare old/new contracted *diagram* actualisations. -/
theorem DiagramOver.sourceEquationOrders_actualisations_coherent
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hc : δ.correct2022)
    (hMGU : ScopedEquation.SingleEquationMGUExists σ
      (Fin δ.diagram.presentation.graph.vertexCount))
    (e f : Fin δ.diagram.presentation.graph.edgeCount) :
    ∃ a : SelectedFirst δ.underlyingProblem e,
      ∃ b : SelectedFirst δ.underlyingProblem f,
        (∃ μ : Fin δ.diagram.presentation.graph.vertexCount →
            Nat → ScopedTerm σ
              (Fin δ.diagram.presentation.graph.vertexCount),
          ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
            ScopedTerm.subst μ
              ((DiagramOver.sourceOrderPrincipal δ e a).actualisation p) =
            (DiagramOver.sourceOrderPrincipal δ f b).actualisation p) ∧
        (∃ ν : Fin δ.diagram.presentation.graph.vertexCount →
            Nat → ScopedTerm σ
              (Fin δ.diagram.presentation.graph.vertexCount),
          ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
            ScopedTerm.subst ν
              ((DiagramOver.sourceOrderPrincipal δ f b).actualisation p) =
            (DiagramOver.sourceOrderPrincipal δ e a).actualisation p) := by
  obtain ⟨a, b, hab, hba⟩ :=
    any_two_first_choices_coherent
      hMGU δ.diagram.presentation.graph.edgeCount
      δ.underlyingProblem hc e f δ.freeRayTerm
  refine ⟨a, b, ?_, ?_⟩
  · obtain ⟨μ, hμ⟩ := hab
    refine ⟨μ, ?_⟩
    intro p
    exact hμ p
  · obtain ⟨ν, hν⟩ := hba
    refine ⟨ν, ?_⟩
    intro p
    exact hν p

end TranscendentalSyntax.SourceStellar
