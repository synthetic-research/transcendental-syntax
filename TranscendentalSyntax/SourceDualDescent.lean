import TranscendentalSyntax.ContractionOccurrenceStars

/-!
# Duality descends from substitution instances

Every substituted untouched ray of the occurrence-expanded
constellation is a substitution instance of its original template ray
(`substitutedOccurrence_ray_instance`). Once the original rays carry
selected colours, `Dual` is closed downward under substitution at
either endpoint (`dual_of_subst`). So relabelling untouched vertices
back to their templates keeps every residual edge `Dual`, with no
stability or α condition.
-/

namespace TranscendentalSyntax.SourceStellar.SourceDualDescent
open TranscendentalSyntax.SourceStellar

variable {σ : Signature}

theorem rename_subst (ρ : Nat → Nat) (μ : Nat → Term σ) (t : Term σ) :
    Term.rename ρ (Term.subst μ t) =
      Term.subst (fun x => Term.rename ρ (μ x)) t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => Term.rename ρ (Term.subst μ (args i))) =
        Term.app head (fun i => Term.subst (fun x => Term.rename ρ (μ x)) (args i))
      apply congrArg (Term.app head)
      funext i
      exact ih i

theorem subst_subst (θ μ : Nat → Term σ) (t : Term σ) :
    Term.subst θ (Term.subst μ t) =
      Term.subst (fun x => Term.subst θ (μ x)) t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => Term.subst θ (Term.subst μ (args i))) =
        Term.app head (fun i => Term.subst (fun x => Term.subst θ (μ x)) (args i))
      apply congrArg (Term.app head)
      funext i
      exact ih i

theorem opposite_subst (ν : Nat → Term σ) (t : Term σ) :
    Term.opposite (Term.subst ν t) =
      Term.subst (fun x => Term.opposite (ν x)) (Term.opposite t) := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change
        Term.app head.opposite
          (fun i => Term.opposite (Term.subst ν
            (args (Fin.cast (Head.arity_opposite head) i)))) =
        Term.app head.opposite
          (fun i => Term.subst (fun x => Term.opposite (ν x))
            (Term.opposite (args (Fin.cast (Head.arity_opposite head) i))))
      apply congrArg (Term.app head.opposite)
      funext i
      exact ih _

/-- `Dual` survives undoing a substitution at either endpoint, provided
the uninstantiated rays still carry selected colours. -/
theorem dual_of_subst (A : Bool → Nat → Prop) (μ ν : Nat → Term σ)
    (r s : Term σ) (hr : HasSelectedColour A r) (hs : HasSelectedColour A s)
    (h : Dual A (Term.subst μ r) (Term.subst ν s)) : Dual A r s := by
  obtain ⟨_, _, θ, heq⟩ := h
  let θ' : Nat → Term σ := fun x =>
    if x % 2 = 0 then Term.subst θ (Term.rename (fun y => 2 * y) (μ (x / 2)))
    else Term.subst θ (Term.opposite (Term.rename (fun y => 2 * y + 1) (ν (x / 2))))
  refine ⟨hr, hs, θ', ?_⟩
  have hl : Term.subst θ' (Term.rename (fun x => 2 * x) r) =
      Term.subst θ (Term.rename (fun x => 2 * x) (Term.subst μ r)) := by
    rw [Term.subst_rename, rename_subst, subst_subst]
    congr 1
    funext x
    have h2 : (2 * x) % 2 = 0 := by omega
    have h3 : (2 * x) / 2 = x := by omega
    simp only [θ', h2, h3, ite_true]
  have hr' : Term.subst θ' (Term.opposite (Term.rename (fun x => 2 * x + 1) s)) =
      Term.subst θ (Term.opposite
        (Term.rename (fun x => 2 * x + 1) (Term.subst ν s))) := by
    rw [Term.opposite_rename, Term.subst_rename, rename_subst,
      opposite_subst, subst_subst]
    congr 1
    funext x
    have h2 : (2 * x + 1) % 2 ≠ 0 := by omega
    have h3 : (2 * x + 1) / 2 = x := by omega
    simp only [θ', h2, h3, ite_false]
  rw [hl, hr']
  exact heq

/-- Re-encoding a substituted scoped copy is a plain substitution
instance of the original source term. -/
theorem toSource_subst_fromTerm {ι : Type} (code : ScopeCode ι)
    (θ : ι → Nat → ScopedTerm σ ι) (v : ι) (u : Term σ) :
    (ScopedTerm.subst θ (ScopedTerm.fromTerm v u)).toSource code =
      Term.subst (fun x => (θ v x).toSource code) u := by
  induction u with
  | var x => rfl
  | app head args ih =>
      change Term.app head
          (fun i => (ScopedTerm.subst θ (ScopedTerm.fromTerm v (args i))).toSource code) =
        Term.app head (fun i => Term.subst (fun x => (θ v x).toSource code) (args i))
      apply congrArg (Term.app head)
      funext i
      exact ih i

/-- Every ray of the occurrence-expanded copy of a vertex is a
substitution instance of the vertex's original template ray, for any
scoped substitution θ (principal or not). -/
theorem substitutedOccurrence_ray_instance
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (θ : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (j : Fin (δ.occurrenceRawStar v).1) :
    (δ.substitutedOccurrenceRawStar v θ).2 j =
      Term.subst (fun x => (θ v x).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))
        ((δ.occurrenceRawStar v).2 j) :=
  toSource_subst_fromTerm _ θ v _


end TranscendentalSyntax.SourceStellar.SourceDualDescent
