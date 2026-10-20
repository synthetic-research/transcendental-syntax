import TranscendentalSyntax.ScopedElementaryUnification
import TranscendentalSyntax.Paper2022PrincipalResidual

/-!
# Full MGU-existence theorem for nullary signatures

Originally Study 54.

All syntax heads may be plain or signed, but when the source
signature has ONLY arity-zero symbols, every term is either a
variable or a ground constant, including its polarity and colour.
The elementary principal variable-elimination theorem then gives
a COMPLETE mathematical singleton unification theorem in the
ACTUAL scoped grammar.

Combining this with Study 53 also yields unconditional principal
solutions of every correct 2022 diagram and every real nondeleting
Φ+φ residual in this restricted signature.

The general arbitrary-arity singleton-MGU existence theorem is NOT
established here; recursive function-symbol disagreement/decomposition
and occurs-check refutation still require a complete Robinson proof.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {V : Type}

/-- Nullary source signatures have no argument positions, regardless
of whether the outer head is a plain or a signed colour symbol. -/
def Signature.Nullary (σ : Signature) : Prop :=
  ∀ f, σ.arity f = 0

theorem ScopedTerm.absent_of_nullary_app
    (hz : σ.Nullary)
    (v : V) (x : Nat)
    (head : Head σ)
    (args : Fin head.arity → ScopedTerm σ V) :
    ScopedTerm.Absent v x (.app head args) := by
  intro i
  have heq : head.arity = 0 := hz head.underlying
  exact Fin.elim0 (heq ▸ i)

/-- A complete, universally-factorizing mathematical MGU exists
for EVERY solvable single equation in a nullary signature. The proof
case-splits on the genuine scoped term constructors. Variable-head
equations are discharged by the proved occurs-check safe singleton
assignment, and equality of ground symbols is forced by ANY
solution witness, not by a guessing search algorithm. -/
theorem ScopedEquation.singleMGUExists_of_nullary
    (hz : σ.Nullary) :
    ScopedEquation.SingleEquationMGUExists σ V := by
  intro q hs
  cases q with
  | mk lhs rhs =>
    cases lhs with
    | var v x =>
        cases rhs with
        | var w y =>
            exact ⟨ScopedEquation.principalTwoVariables v w x y⟩
        | app head args =>
            exact ⟨ScopedEquation.principalVarEquation
              v x (.app head args)
              (ScopedTerm.absent_of_nullary_app hz v x head args)⟩
    | app head args =>
        cases rhs with
        | var w y =>
            exact ⟨ScopedEquation.principalVarEquationRight
              w y (.app head args)
              (ScopedTerm.absent_of_nullary_app hz w y head args)⟩
        | app other rest =>
            obtain ⟨θ, hθ⟩ := hs
            have hh : head = other := by
              injection hθ with hh _
            cases hh
            have ha : args = rest := by
              funext i
              have h0 : head.arity = 0 := hz head.underlying
              exact Fin.elim0 (h0 ▸ i)
            cases ha
            exact ⟨ScopedEquation.principalReflexive (.app head args)⟩

/-- For nullary signatures, all 2022-correct source diagrams have
principal global solutions, with no separate MGU postulate.
This includes nontrivial linked source diagrams (all equations
between variables/constants) and repeated occurrence scopes. -/
theorem DiagramOver.principalProblemSolution_exists_nullary
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hc : δ.correct2022)
    (hz : σ.Nullary) :
    Nonempty δ.PrincipalProblemSolution :=
  δ.principalProblemSolution_exists_of_singleMGU hc
    (ScopedEquation.singleMGUExists_of_nullary hz)

/-- Unconditional principal-solution existence for the actual
nondeleting Eng–Seiller 2022 Φ+φ residual in nullary signatures.
Unlike the general Study 53 result, this theorem has no unproved
single-equation MGU existence premise. It still needs the existing
objective-fragment conditions and one selected principal edge MGU. -/
theorem DiagramOver.paper2022Residual_principal_nullary
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (hz : σ.Nullary) :
    Nonempty
      (δ.objectivePaper2022InstanceResidualDiagramOver
        hi ho hc e₀ u).PrincipalProblemSolution :=
  δ.paper2022Residual_principal_of_singleMGU
    hi ho hc e₀ u (ScopedEquation.singleMGUExists_of_nullary hz)

end TranscendentalSyntax.SourceStellar
