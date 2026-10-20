import TranscendentalSyntax.Paper2022ReverseReconstructionCriterion

/-!
# Track A2 — genuine old-variable interpretation in new source scopes

The forward map is NOT an inverse of the noninjective paper2022ScopeBack.
It combines the selected MGU at both old fused endpoints with IDENTITY
at the actual untouched new source vertices, exactly matching the
nondeleting 2022 Phi+phi raw-star policy.

Crucially, it is one policy over ALL original occurrence variables:
repeated template labels never cause fresh scopes to be merged.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Literal source-policy map from the old occurrence variables into
the genuine contracted source variable supply. Fused endpoints are
given their selected unifier images in the fused code, whereas source
variables of untouched stars are still LOCAL at their own new vertex.

There is no residual/global principal solution in this definition. -/
noncomputable def DiagramOver.paper2022ForwardScope
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    Fin δ.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ
        (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount) := by
  classical
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  exact fun v x =>
    if hv : v = δ.diagram.presentation.graph.source e₀ ∨
        v = δ.diagram.presentation.graph.target e₀ then
      δ.paper2022OldReembed e₀ (u.substitution v x)
    else
      ScopedTerm.var
        (indices.vertex.backward
          (.inl ⟨v, (by
            constructor
            · intro h; exact hv (Or.inl h)
            · intro h; exact hv (Or.inr h))⟩)) x

/-- Endpoint variables have exactly the selected-MGU-substituted old
code in the new fused occurrence. -/
theorem DiagramOver.paper2022ForwardScope_fused
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (hv : v = δ.diagram.presentation.graph.source e₀ ∨
      v = δ.diagram.presentation.graph.target e₀)
    (x : Nat) :
    δ.paper2022ForwardScope e₀ u v x =
      δ.paper2022OldReembed e₀ (u.substitution v x) := by
  unfold DiagramOver.paper2022ForwardScope
  simp [hv]

/-- Untouched old variables live at their actual retained new source
vertex. They are not prematurely identified via the selected MGU. -/
theorem DiagramOver.paper2022ForwardScope_untouched
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (old : {v : Fin δ.diagram.presentation.graph.vertexCount //
      v ≠ δ.diagram.presentation.graph.source e₀ ∧
      v ≠ δ.diagram.presentation.graph.target e₀})
    (x : Nat) :
    δ.paper2022ForwardScope e₀ u old.val x =
      ScopedTerm.var
        ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
          (.inl old)) x := by
  unfold DiagramOver.paper2022ForwardScope
  have h : ¬ (old.val = δ.diagram.presentation.graph.source e₀ ∨
      old.val = δ.diagram.presentation.graph.target e₀) :=
    fun h => h.elim old.property.1 old.property.2
  simp only [dif_neg h]
  rfl

/-- The whole untouched source star is preserved literally under the
new occurrence scope. This is the nondeleting policy, and differs from
first applying the selected MGU to an untouched source template. -/
theorem DiagramOver.paper2022ForwardScope_untouched_term
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (old : {v : Fin δ.diagram.presentation.graph.vertexCount //
      v ≠ δ.diagram.presentation.graph.source e₀ ∧
      v ≠ δ.diagram.presentation.graph.target e₀})
    (t : Term σ) :
    ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
      (ScopedTerm.fromTerm old.val t) =
      ScopedTerm.fromTerm
        ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
          (.inl old)) t := by
  induction t with
  | var x =>
      exact δ.paper2022ForwardScope_untouched e₀ u old x
  | app head args ih =>
      change ScopedTerm.app head
          (fun i => ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
            (ScopedTerm.fromTerm old.val (args i))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.fromTerm
            ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
              (.inl old)) (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- The concrete old-to-new forward *source policy* decodes under
scope-back to the selected MGU on every old occurrence variable.
This is a retraction law τ ∘ forward = u, NOT a global inverse law. -/
theorem DiagramOver.paper2022ForwardScope_back
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (x : Nat) :
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (δ.paper2022ForwardScope e₀ u v x) =
      u.substitution v x := by
  by_cases hv : v = δ.diagram.presentation.graph.source e₀ ∨
      v = δ.diagram.presentation.graph.target e₀
  · rw [δ.paper2022ForwardScope_fused e₀ u v hv x]
    exact δ.paper2022OldReembed_scopeBack e₀ u (u.substitution v x)
  · let old : {v : Fin δ.diagram.presentation.graph.vertexCount //
        v ≠ δ.diagram.presentation.graph.source e₀ ∧
        v ≠ δ.diagram.presentation.graph.target e₀} :=
      ⟨v, ⟨fun he => hv (Or.inl he), fun he => hv (Or.inr he)⟩⟩
    rw [show δ.paper2022ForwardScope e₀ u v x =
      ScopedTerm.var
        ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
          (.inl old)) x from δ.paper2022ForwardScope_untouched e₀ u old x]
    exact δ.paper2022ScopeBack_untouched_var e₀ u old x

/-- Scope-back commutes with the source-policy map on arbitrary
nested, fully coloured old-scope terms. -/
theorem DiagramOver.paper2022ForwardScope_back_term
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (t : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      (ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u) t) =
      ScopedTerm.subst u.substitution t := by
  induction t with
  | var v x => exact δ.paper2022ForwardScope_back e₀ u v x
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
          (ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u) (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.subst u.substitution (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- At a selected-edge endpoint, the forward source policy applies
the selected MGU to the whole underlying or coloured ray, then
embeds its full term in the fused source variable code. -/
theorem DiagramOver.paper2022ForwardScope_endpoint_term
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (hv : v = δ.diagram.presentation.graph.source e₀ ∨
      v = δ.diagram.presentation.graph.target e₀)
    (t : Term σ) :
    ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
      (ScopedTerm.fromTerm v t) =
    δ.paper2022OldReembed e₀
      (ScopedTerm.subst u.substitution (ScopedTerm.fromTerm v t)) := by
  induction t with
  | var x => exact δ.paper2022ForwardScope_fused e₀ u v hv x
  | app head args ih =>
      change ScopedTerm.app head
          (fun i => ScopedTerm.substAcross
            (δ.paper2022ForwardScope e₀ u) (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head
          (fun i => δ.paper2022OldReembed e₀
            (ScopedTerm.subst u.substitution (ScopedTerm.fromTerm v (args i))))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- Unlike the ambient τ collision, the original SELECTED edge
equation is satisfied already by the literal new-scope source map,
even BEFORE any residual global solution is applied. -/
theorem DiagramOver.paper2022ForwardScope_solves_selected
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
        (δ.underlyingEquation e₀).lhs =
      ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
        (δ.underlyingEquation e₀).rhs := by
  let g := δ.diagram.presentation.graph
  let raw := δ.diagram.presentation.map.edge e₀
  have hl := δ.paper2022ForwardScope_endpoint_term e₀ u
    (g.source e₀) (Or.inl rfl) (Term.underlying raw.left.value)
  have hr := δ.paper2022ForwardScope_endpoint_term e₀ u
    (g.target e₀) (Or.inr rfl) (Term.underlying raw.right.value)
  change ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
      (ScopedTerm.fromTerm (g.source e₀) (Term.underlying raw.left.value)) =
    ScopedTerm.substAcross (δ.paper2022ForwardScope e₀ u)
      (ScopedTerm.fromTerm (g.target e₀) (Term.underlying raw.right.value))
  calc
    _ = δ.paper2022OldReembed e₀
        (ScopedTerm.subst u.substitution
          (ScopedTerm.fromTerm (g.source e₀) (Term.underlying raw.left.value))) := hl
    _ = δ.paper2022OldReembed e₀
        (ScopedTerm.subst u.substitution
          (ScopedTerm.fromTerm (g.target e₀) (Term.underlying raw.right.value))) :=
          congrArg (δ.paper2022OldReembed e₀) u.solves
    _ = _ := hr.symm

end TranscendentalSyntax.SourceStellar
