import TranscendentalSyntax.Paper2022PrincipalInstanceBridge
import TranscendentalSyntax.RepeatedOccurrenceFreeRays

/-!
# Track A2: The new-to-old scope map is NOT an alpha-isomorphism

This is a source-level no-go theorem for *global reversal* of the
scope-back map defined for the genuine nondeleting 2022 Phi+phi diagram.

It does NOT assert that the actual free-ray output families fail to be
equivalent: their terms inhabit a smaller, constrained subset of the
new term algebra. It isolates a precise obstruction that any proposed
reverse principal-actualisation proof must bypass.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Any old term reembedded at the merged new vertex differs from an
unsubstituted local variable at an untouched new vertex. This holds
even when the two terms happen to represent the SAME old-scope value
after scope-back, and irrespective of their source template labels. -/
theorem DiagramOver.paper2022OldReembed_ne_untouchedVar
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (old : {v : Fin δ.diagram.presentation.graph.vertexCount //
      v ≠ δ.diagram.presentation.graph.source e₀ ∧
      v ≠ δ.diagram.presentation.graph.target e₀})
    (t : ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (x : Nat) :
    δ.paper2022OldReembed e₀ t ≠
      ScopedTerm.var
        ((δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertex.backward
          (.inl old)) x := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  have hdistinct : indices.vertex.backward (.inr ()) ≠
      indices.vertex.backward (.inl old) := by
    intro h
    have hh := congrArg indices.vertex.forward h
    rw [indices.vertex.rightInv, indices.vertex.rightInv] at hh
    cases hh
  cases t with
  | var v y =>
      change (ScopedTerm.var (indices.vertex.backward (.inr ()))
          ((ScopeCode.forFin δ.diagram.presentation.graph.vertexCount).encode v y) :
          ScopedTerm σ (Fin indices.vertexCount)) ≠
        ScopedTerm.var (indices.vertex.backward (.inl old)) x
      intro h
      have hv : indices.vertex.backward (.inr ()) =
          indices.vertex.backward (.inl old) := by
        injection h with hv hx
      exact hdistinct hv
  | app head args =>
      change (ScopedTerm.app head
          (fun i => δ.paper2022OldReembed e₀ (args i)) :
            ScopedTerm σ (Fin indices.vertexCount)) ≠
          ScopedTerm.var (indices.vertex.backward (.inl old)) x
      intro h
      cases h

/-- If even one old vertex is untouched, the genuine 2022 fusion's
new-to-old scope-back map is NOT injective on the whole term algebra.

The collision is explicit:
  (a) a local variable at the untouched new vertex, and
  (b) the old value of that variable *after the selected MGU*,
      reembedded into the new fused vertex.

The terms are distinct but map to exactly the same old-scoped term.
No hypothesis that u fixes untouched variables is needed. -/
theorem DiagramOver.paper2022ScopeBack_not_injective
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (old : {v : Fin δ.diagram.presentation.graph.vertexCount //
      v ≠ δ.diagram.presentation.graph.source e₀ ∧
      v ≠ δ.diagram.presentation.graph.target e₀})
    (x : Nat) :
    ¬ Function.Injective
        (ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)) := by
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let t := u.substitution old.val x
  let fusedCopy := δ.paper2022OldReembed e₀ t
  let untouched : ScopedTerm σ (Fin indices.vertexCount) :=
    ScopedTerm.var (indices.vertex.backward (.inl old)) x
  have hf : ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      fusedCopy = t :=
    δ.paper2022OldReembed_scopeBack e₀ u t
  have hu : ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u)
      untouched = t := by
    exact δ.paper2022ScopeBack_untouched_var e₀ u old x
  intro hinj
  have heq : fusedCopy = untouched := hinj (hf.trans hu.symm)
  exact (δ.paper2022OldReembed_ne_untouchedVar e₀ old t x) heq

/-- Consequently, there cannot be a global reverse term substitution
that turns the concrete back map into the identity of the NEW variable
supply. In particular, the source Nat code is not an arbitrary
bidirectional alpha-renaming after a contraction with an untouched
vertex. -/
theorem DiagramOver.paper2022ScopeBack_no_global_reverse
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (old : {v : Fin δ.diagram.presentation.graph.vertexCount //
      v ≠ δ.diagram.presentation.graph.source e₀ ∧
      v ≠ δ.diagram.presentation.graph.target e₀})
    (x : Nat) :
    ¬ ∃ κ : Fin δ.diagram.presentation.graph.vertexCount → Nat →
        ScopedTerm σ
          (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount),
      ∀ t : ScopedTerm σ
        (Fin (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).vertexCount),
        ScopedTerm.changeScopes κ
          (ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u) t) = t := by
  rintro ⟨κ, hκ⟩
  apply δ.paper2022ScopeBack_not_injective e₀ u old x
  intro a b hab
  calc
    a = ScopedTerm.changeScopes κ
        (ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u) a) := (hκ a).symm
    _ = ScopedTerm.changeScopes κ
        (ScopedTerm.changeScopes (δ.paper2022ScopeBack e₀ u) b) :=
          congrArg (ScopedTerm.changeScopes κ) hab
    _ = b := hκ b

/-- The published three-occurrence, two-edge, connected and
ray-injective source fixture has a genuinely untouched vertex after
selecting edge 0. Thus ANY mathematically principal unifier of that
selected underlying source edge gives a noninjective back map.

The fixture has repeated source templates. This is NOT a claim about
non-equivalence of its two principal *output families*. -/
theorem RepeatedOccurrenceFreeRays.selectedFirst_scopeBack_not_injective
    (u : ScopedEquation.PrincipalUnifier
      (RepeatedOccurrenceFreeRays.δ.underlyingEquation (0 : Fin 2))) :
    ¬ Function.Injective
      (ScopedTerm.changeScopes
        (RepeatedOccurrenceFreeRays.δ.paper2022ScopeBack (0 : Fin 2) u)) := by
  let old : {v : Fin RepeatedOccurrenceFreeRays.δ.diagram.presentation.graph.vertexCount //
      v ≠ RepeatedOccurrenceFreeRays.δ.diagram.presentation.graph.source (0 : Fin 2) ∧
      v ≠ RepeatedOccurrenceFreeRays.δ.diagram.presentation.graph.target (0 : Fin 2)} :=
    ⟨(2 : Fin 3), by
      change (2 : Fin 3) ≠ (0 : Fin 3) ∧
        (2 : Fin 3) ≠ (1 : Fin 3)
      decide⟩
  exact RepeatedOccurrenceFreeRays.δ.paper2022ScopeBack_not_injective
    (0 : Fin 2) u old 0


/-- An explicitly principal selected-edge MGU of the connected
three-occurrence/two-edge fixture. Only its first edge is solved:
the OTHER old leaf occurrence remains independent at this stage. -/
noncomputable def RepeatedOccurrenceFreeRays.selectedFirstPrincipal :
    ScopedEquation.PrincipalUnifier
      (RepeatedOccurrenceFreeRays.δ.underlyingEquation (0 : Fin 2)) := by
  classical
  refine {
    substitution := fun v x =>
      if v = (0 : Fin 3) ∧ x = 0 then
        ScopedTerm.var (1 : Fin 3) 0
      else ScopedTerm.var v x
    solves := ?_
    principal := ?_
  }
  · change
        ScopedTerm.app (.plain 0)
          (fun _ =>
            if (0 : Fin 3) = 0 ∧ (0 : Nat) = 0 then
              ScopedTerm.var (1 : Fin 3) 0
            else ScopedTerm.var (0 : Fin 3) 0) =
        ScopedTerm.app (.plain 0)
          (fun _ =>
            if (1 : Fin 3) = 0 ∧ (0 : Nat) = 0 then
              ScopedTerm.var (1 : Fin 3) 0
            else ScopedTerm.var (1 : Fin 3) 0)
    simp
  · intro η hη
    have h01 : η (0 : Fin 3) 0 = η (1 : Fin 3) 0 := by
      change ScopedTerm.app (.plain 0) (fun _ => η (0 : Fin 3) 0) =
        ScopedTerm.app (.plain 0) (fun _ => η (1 : Fin 3) 0) at hη
      simp only [ScopedTerm.app.injEq] at hη
      exact congrFun (eq_of_heq hη.2) (0 : Fin 1)
    refine ⟨η, ?_⟩
    intro v x
    by_cases h0 : v = (0 : Fin 3) ∧ x = 0
    · obtain ⟨hv, hx⟩ := h0
      subst v
      subst x
      have htrue : (0 : Fin 3) = 0 ∧ (0 : Nat) = 0 :=
        ⟨rfl, rfl⟩
      change η (0 : Fin 3) 0 =
        ScopedTerm.subst η
          (if (0 : Fin 3) = 0 ∧ (0 : Nat) = 0 then
            ScopedTerm.var (1 : Fin 3) 0
           else ScopedTerm.var (0 : Fin 3) 0)
      rw [if_pos htrue]
      exact h01
    · change η v x = ScopedTerm.subst η
        (if v = (0 : Fin 3) ∧ x = 0 then
          ScopedTerm.var (1 : Fin 3) 0
         else ScopedTerm.var v x)
      simp [h0]
      rfl

/-- An UNCONDITIONAL concrete instance: correct, connected, locally
ray-injective, repeated-template source δ, selected edge 0 with an
actual principal MGU, and untouched vertex 2. It is a checked no-go
for a global scope-renaming inverse, not for output-family equivalence. -/
theorem RepeatedOccurrenceFreeRays.concrete_scopeBack_not_injective :
    ¬ Function.Injective
      (ScopedTerm.changeScopes
        (RepeatedOccurrenceFreeRays.δ.paper2022ScopeBack (0 : Fin 2)
          RepeatedOccurrenceFreeRays.selectedFirstPrincipal)) :=
  RepeatedOccurrenceFreeRays.selectedFirst_scopeBack_not_injective
    RepeatedOccurrenceFreeRays.selectedFirstPrincipal

end TranscendentalSyntax.SourceStellar
