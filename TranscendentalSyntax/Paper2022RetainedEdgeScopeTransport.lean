import TranscendentalSyntax.Paper2022PrincipalInstanceBridge
import TranscendentalSyntax.PrincipalRayErasureProvenance

/-!
# Track A2 — retained-edge equation transport

Unlike the already-proved free-port value result, this investigates
the ray terms at both ends of every SURVIVING edge in the actual
nondeleting 2022 Phi+phi source diagram. No arbitrary old/new
principal solutions are identified.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- The new-to-old scope-back substitution sends all variable images
to plain terms. Fused variables decode to bare original variables;
untouched variables are substituted by the source principal edge
unifier, known to be plain from the prior theorem. -/
theorem DiagramOver.paper2022ScopeBack_plain
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    ∀ w x, PlainScopedTerm (δ.paper2022ScopeBack e₀ u w x) := by
  intro w x
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  have hn : 0 < δ.diagram.presentation.graph.vertexCount :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (δ.diagram.presentation.graph.source e₀).isLt
  cases hv : indices.vertex.forward w with
  | inr unitVal =>
      cases unitVal
      change PlainScopedTerm
        (match indices.vertex.forward w with
         | .inr _ => ScopedTerm.decodeFiniteCode
             δ.diagram.presentation.graph.vertexCount hn x
         | .inl old => u.substitution old.val x)
      rw [hv]
      exact PlainScopedTerm.var _ _
  | inl old =>
      change PlainScopedTerm
        (match indices.vertex.forward w with
         | .inr _ => ScopedTerm.decodeFiniteCode
             δ.diagram.presentation.graph.vertexCount hn x
         | .inl old => u.substitution old.val x)
      rw [hv]
      exact δ.selectedEdgePrincipal_plain e₀ u old.val x

/-- Heterogeneous substitution and recursive erasure commute whenever
the substitution images are plain. This is a structurally proved law,
rather than a new assumption about the source. -/
theorem ScopedTerm.changeScopes_underlying_plain
    {ι κ : Type}
    (τ : ι → Nat → ScopedTerm σ κ)
    (hτ : ∀ w x, PlainScopedTerm (τ w x))
    (t : ScopedTerm σ ι) :
    (ScopedTerm.changeScopes τ t).underlying =
      ScopedTerm.changeScopes τ (t.underlying) := by
  induction t with
  | var w x =>
      change (τ w x).underlying = τ w x
      rw [← ScopedTerm.eraseColours_eq_underlying]
      exact (hτ w x).eraseColours_eq
  | app head args ih =>
      change ScopedTerm.app (.plain head.underlying)
        (fun i => (ScopedTerm.changeScopes τ (args i)).underlying) =
        ScopedTerm.app (.plain head.underlying)
          (fun i => ScopedTerm.changeScopes τ ((args i).underlying))
      apply congrArg (ScopedTerm.app (.plain head.underlying))
      funext i
      exact ih i

/-- The selected edge's source-Nat instance and the genuinely
new-scoped back map act identically on each variable, once the
source-Nat instance has been decoded into the original scope. -/
theorem DiagramOver.paper2022ScopeBack_instance_var
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (w : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount)
    (x : Nat) :
    let n := δ.diagram.presentation.graph.vertexCount
    let hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _)
      (δ.diagram.presentation.graph.source e₀).isLt
    δ.paper2022ScopeBack e₀ u w x =
      ScopedTerm.changeScopes
        (fun (_ : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount) k =>
          ScopedTerm.decodeFiniteCode n hn k)
        (ScopedTerm.fromTerm w (δ.paper2022VertexInstance e₀ u w x)) := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let n := δ.diagram.presentation.graph.vertexCount
  let hn : 0 < n :=
    Nat.lt_of_le_of_lt (Nat.zero_le _)
      (δ.diagram.presentation.graph.source e₀).isLt
  cases hv : indices.vertex.forward w with
  | inr unitVal =>
      cases unitVal
      have hback : δ.paper2022ScopeBack e₀ u w x =
          ScopedTerm.decodeFiniteCode n hn x := by
        change (match indices.vertex.forward w with
          | .inr _ => ScopedTerm.decodeFiniteCode n hn x
          | .inl old => u.substitution old.val x) = _
        rw [hv]
      have hinst : δ.paper2022VertexInstance e₀ u w x = Term.var x := by
        change (match indices.vertex.forward w with
          | .inr _ => Term.var x
          | .inl old => (u.substitution old.val x).toSource
              (ScopeCode.forFin n)) = .var x
        rw [hv]
      rw [hback, hinst]
      rfl
  | inl old =>
      have hback : δ.paper2022ScopeBack e₀ u w x =
          u.substitution old.val x := by
        change (match indices.vertex.forward w with
          | .inr _ => ScopedTerm.decodeFiniteCode n hn x
          | .inl old' => u.substitution old'.val x) = _
        rw [hv]
      have hinst : δ.paper2022VertexInstance e₀ u w x =
          (u.substitution old.val x).toSource (ScopeCode.forFin n) := by
        change (match indices.vertex.forward w with
          | .inr _ => Term.var x
          | .inl old' => (u.substitution old'.val x).toSource
              (ScopeCode.forFin n)) = _
        rw [hv]
      rw [hback,hinst]
      exact (ScopedTerm.changeScopes_from_reified n hn w
        (u.substitution old.val x)).symm

/-- The scope-back and source instance equality extends to entire
fully coloured raw ray terms, without requiring any variable-image
plainness. Colours are still present on both sides of this theorem. -/
theorem DiagramOver.paper2022ScopeBack_instance_term
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (w : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount)
    (t : Term σ) :
    let n := δ.diagram.presentation.graph.vertexCount
    let hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _)
      (δ.diagram.presentation.graph.source e₀).isLt
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (ScopedTerm.fromTerm w t) =
    ScopedTerm.changeScopes
      (fun (_ : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount) k =>
        ScopedTerm.decodeFiniteCode n hn k)
      (ScopedTerm.fromTerm w
        (Term.subst (δ.paper2022VertexInstance e₀ u w) t)) := by
  induction t with
  | var x =>
      exact δ.paper2022ScopeBack_instance_var e₀ u w x
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
          (ScopedTerm.fromTerm w (args i))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.changeScopes
            (fun (_ : Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount) k =>
              ScopedTerm.decodeFiniteCode _
                (Nat.lt_of_le_of_lt (Nat.zero_le _)
                  (δ.diagram.presentation.graph.source e₀).isLt) k)
            (ScopedTerm.fromTerm w
              (Term.subst (δ.paper2022VertexInstance e₀ u w) (args i))))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

end TranscendentalSyntax.SourceStellar
