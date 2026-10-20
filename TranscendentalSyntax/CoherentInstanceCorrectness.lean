import TranscendentalSyntax.DiagramCorrectness
import TranscendentalSyntax.SourceInstanceDiagramTransport

/-!
# Joint equation-solvability descent via coherent vertex substitutions

"All linked ray pairs are Dual" is NOT enough for 2022 correctness.
Independent edge-end instantiations are likewise insufficient. This
module identifies and proves the exact stronger structure needed:
one instance substitution PER GRAPH VERTEX that is shared between
all edge ends meeting that occurrence, together with one old source
diagram equation solution. The conclusion constructs ONE solution
of every new source edge equation, not per-edge solutions.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Evaluation of an occurrence-scoped erased ray after a source
instance substitution equals direct evaluation of the instantiated
ray under the original scoped solution. The per-vertex new
substitution is the composition, with original names preserved. -/
theorem ScopedTerm.subst_fromTerm_underlying_instance
    {σ : Signature} {V : Type}
    (θ : V → Nat → ScopedTerm σ V)
    (μ : V → Nat → Term σ)
    (v : V) (t : Term σ) :
    ScopedTerm.subst
      (fun w x => ScopedTerm.subst θ
        (ScopedTerm.fromTerm w (Term.underlying (μ w x))))
      (ScopedTerm.fromTerm v (Term.underlying t)) =
    ScopedTerm.subst θ
      (ScopedTerm.fromTerm v
        (Term.underlying (Term.subst (μ v) t))) := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change
        ScopedTerm.app (.plain head.underlying)
          (fun i => ScopedTerm.subst
            (fun w x => ScopedTerm.subst θ
              (ScopedTerm.fromTerm w (Term.underlying (μ w x))))
            (ScopedTerm.fromTerm v (Term.underlying (args i)))) =
        ScopedTerm.app (.plain head.underlying)
          (fun i => ScopedTerm.subst θ
            (ScopedTerm.fromTerm v
              (Term.underlying (Term.subst (μ v) (args i)))))
      apply congrArg (ScopedTerm.app (.plain head.underlying))
      funext i
      exact ih i

/-- A source diagram's CORRECTNESS descends through real source-ray
instance transport when the actual instantiated endpoint VALUES are obtained from one
substitution shared by each graph vertex. There is no assumed new solution, no equality between
raw stars and no restriction on nested coloured constructors: full
colour erasure is handled by the transport lemma above. -/
theorem PresentedDiagram.InstanceRelabelling.correct2022_of_coherent
    {σ : Signature} {Φ Φ' : RawConstellation σ}
    {A : Bool → Nat → Prop}
    {d : PresentedDiagram Φ A}
    (c : d.InstanceRelabelling Φ')
    (hc : (presentedDiagramOver d).correct2022)
    (μ : Fin d.presentation.graph.vertexCount → Nat → Term σ)
    (hcoherent :
      ∀ e side,
        (if side then (d.presentation.map.edge e).right.value
         else (d.presentation.map.edge e).left.value) =
        Term.subst
          (μ (if side then d.presentation.graph.target e
              else d.presentation.graph.source e))
          (c.selectedRay e side).value) :
    c.toDiagramOver.correct2022 := by
  change ∃ ν : Fin d.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin d.presentation.graph.vertexCount),
    ∀ e : Fin d.presentation.graph.edgeCount,
      ScopedEquation.Satisfied ν
        ((presentedDiagramOver d).underlyingEquation e) at hc
  obtain ⟨θ, hθ⟩ := hc
  let ψ : Fin d.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin d.presentation.graph.vertexCount) :=
    fun v x => ScopedTerm.subst θ
      (ScopedTerm.fromTerm v (Term.underlying (μ v x)))
  change ∃ ν : Fin d.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin d.presentation.graph.vertexCount),
    ∀ e : Fin d.presentation.graph.edgeCount,
      ScopedEquation.Satisfied ν ((c.toDiagramOver).underlyingEquation e)
  refine ⟨ψ, ?_⟩
  intro e
  have hl :
      (d.presentation.map.edge e).left.value =
        Term.subst (μ (d.presentation.graph.source e))
          (c.selectedRay e false).value := by
    simpa using hcoherent e false
  have hr :
      (d.presentation.map.edge e).right.value =
        Term.subst (μ (d.presentation.graph.target e))
          (c.selectedRay e true).value := by
    simpa using hcoherent e true
  change
    ScopedTerm.subst (fun w x => ScopedTerm.subst θ
      (ScopedTerm.fromTerm w (Term.underlying (μ w x))))
      (ScopedTerm.fromTerm (d.presentation.graph.source e)
        (Term.underlying (c.selectedRay e false).value)) =
    ScopedTerm.subst (fun w x => ScopedTerm.subst θ
      (ScopedTerm.fromTerm w (Term.underlying (μ w x))))
      (ScopedTerm.fromTerm (d.presentation.graph.target e)
        (Term.underlying (c.selectedRay e true).value))
  rw [ScopedTerm.subst_fromTerm_underlying_instance θ μ
        (d.presentation.graph.source e) (c.selectedRay e false).value,
      ScopedTerm.subst_fromTerm_underlying_instance θ μ
        (d.presentation.graph.target e) (c.selectedRay e true).value]
  rw [← hl, ← hr]
  exact hθ e

end TranscendentalSyntax.SourceStellar
