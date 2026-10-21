import TranscendentalSyntax.FusionFinPositions
import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.DiagramCorrectness

/-!
# Mathematical principal unification of finite equation families

Originally Study 53.

The mathematical (not executable) first-order unification statement
for ONE solvable equation is separated from the already-checked
principal solution composition theorem for finite indexed families.
Assuming the former theorem for a fixed variable scope, prove by
induction that EVERY jointly solvable finite family has a principal
solution. No new axioms, no algorithm, and no assumption of a
principal full residual solution are hidden in the construction.

This is a genuine reduction from the whole residual principal
problem to SINGLE-EQUATION MGU existence, not an unconditional proof
of Robinson's first-order unification theorem itself.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Mathematical MGU-existence property for *one* first-order scoped
equation. We explicitly retain this as an input obligation; existence
of any solution does not definitionally provide a principal one. -/
def ScopedEquation.SingleEquationMGUExists
    (σ : Signature) (V : Type) : Prop :=
  ∀ q : ScopedEquation σ V,
    (∃ θ : V → Nat → ScopedTerm σ V, ScopedEquation.Satisfied θ q) →
      Nonempty (ScopedEquation.PrincipalUnifier q)

/-- Change the finite INDEX of a family of equations along an actual
bijection, retaining the exact principal substitution and its
universal factorization. No variable/scope transport is involved. -/
def ScopedEquation.PrincipalFamilySolution.reindex
    {σ : Signature} {V E F : Type}
    (P : E → ScopedEquation σ V)
    (index : IndexBijection F E)
    (u : ScopedEquation.PrincipalFamilySolution (fun i => P (index.forward i))) :
    ScopedEquation.PrincipalFamilySolution P where
  substitution := u.substitution
  solves := by
    intro e
    have he := u.solves (index.backward e)
    change ScopedEquation.Satisfied u.substitution
      (P (index.forward (index.backward e))) at he
    rw [index.rightInv] at he
    exact he
  principal := by
    intro η hη
    apply u.principal η
    intro i
    exact hη (index.forward i)

/-- Algebraic finite-family MGU existence follows by INDUCTION on
the number of indexed equations from the mathematical existence
theorem for a SINGLE solvable equation.

A first MGU is selected for the initial edge. Its factorization
property proves that its substituted remainder is jointly solvable.
The induction hypothesis gives a principal remainder solution,
which the *already verified* afterFusion theorem composes into a
principal solution of the complete family. The edge reindexing is
the checked Fin (n-1) omission isomorphism and preserves repeated
equations as distinct graph edge identities. -/
theorem ScopedEquation.PrincipalFamilySolution.exists_fin_of_singleMGU
    {σ : Signature} {V : Type}
    (hMGU : ScopedEquation.SingleEquationMGUExists σ V) :
    ∀ (n : Nat) (P : Fin n → ScopedEquation σ V),
      ScopedEquation.FamilySolvable P →
      Nonempty (ScopedEquation.PrincipalFamilySolution P) := by
  intro n
  induction n with
  | zero =>
      intro P _
      refine ⟨{
        substitution := ScopedTerm.identitySubst
        solves := ?_
        principal := ?_
      }⟩
      · intro e
        exact Fin.elim0 e
      · intro η _
        refine ⟨η, ?_⟩
        intro v x
        rfl
  | succ n ih =>
      intro P hsolv
      let first : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
      obtain ⟨η, hη⟩ := hsolv
      have hfirst : ∃ θ : V → Nat → ScopedTerm σ V,
          ScopedEquation.Satisfied θ (P first) :=
        ⟨η, hη first⟩
      obtain ⟨u⟩ := hMGU (P first) hfirst
      let R := ScopedEquation.fusionRemainder P first u
      let index := omitFinPosition first
      let Q : Fin n → ScopedEquation σ V :=
        fun i => R (index.forward i)
      have hR : ScopedEquation.FamilySolvable R :=
        (ScopedEquation.familySolvable_fusionRemainder_iff
          P first u).mpr ⟨η, hη⟩
      obtain ⟨μ, hμ⟩ := hR
      have hQ : ScopedEquation.FamilySolvable Q :=
        ⟨μ, fun i => hμ (index.forward i)⟩
      obtain ⟨r⟩ := ih Q hQ
      let residual : ScopedEquation.PrincipalFamilySolution R :=
        ScopedEquation.PrincipalFamilySolution.reindex R index r
      exact ⟨ScopedEquation.PrincipalFamilySolution.afterFusion
        P first u residual⟩

/-- The direct instantiation for the SOURCE DIAGRAM's complete
occurrence-indexed equations. The missing independent mathematical
lemma is a single-equation MGU existence theorem in THIS scoped
variable syntax, not a whole-diagram principality assumption. -/
theorem DiagramOver.principalProblemSolution_exists_of_singleMGU
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hc : δ.correct2022)
    (hMGU : ScopedEquation.SingleEquationMGUExists σ
      (Fin δ.diagram.presentation.graph.vertexCount)) :
    Nonempty δ.PrincipalProblemSolution := by
  obtain ⟨u⟩ :=
    ScopedEquation.PrincipalFamilySolution.exists_fin_of_singleMGU
      hMGU δ.diagram.presentation.graph.edgeCount δ.underlyingProblem hc
  exact ⟨{
    substitution := u.substitution
    solves := u.solves
    principal := u.principal
  }⟩

end TranscendentalSyntax.SourceStellar
