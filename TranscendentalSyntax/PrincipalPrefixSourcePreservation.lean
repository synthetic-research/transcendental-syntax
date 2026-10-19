import TranscendentalSyntax.CanonicalResidualDiagramObligations
import TranscendentalSyntax.ScopedPrefixFusionDual

/-!
# The paper-used objective prefix fragment survives plain principal substitution

Old source rays in Eng–Seiller's 2022 working sublanguage have ONE
signed outer head and entirely plain argument terms. After a
mathematically principal solution of any source erased equation, all
variable images are plain (the previously proved universal property).
Hence the outer signed head survives, the substituted arguments are
still plain, and the exact original colour polarity and admissibility
are retained. This is algebraic preservation of source syntax, not a
claim that the canonical residual graph's routed values have yet been
identified with the substituted old endpoints.
-/

namespace TranscendentalSyntax.SourceStellar

/-- A source objective/prefix-only ray is a single outer signed
colour constructor whose argument terms contain no signed colours. -/
def PrefixSourceRay {σ : Signature} (A : Bool → Nat → Prop)
    (r : Term σ) : Prop :=
  ∃ (pol : Bool) (f : Nat) (hf : σ.colourable f)
      (args : Fin (σ.arity f) → Term σ),
    r = Term.app (.colour pol f hf) args ∧
    (∀ i, PlainTerm (args i)) ∧ A pol f

/-- For any plain-valued occurrence-scoped substitution, a
source-prefix ray retains the exact outer colour, head symbol and
arity, and every argument remains plain in genuine source Nat terms. -/
theorem ScopedTerm.reified_prefix_after_plain_subst
    {σ : Signature} {ι : Type}
    (code : ScopeCode ι)
    (θ : ι → Nat → ScopedTerm σ ι)
    (hθ : ∀ v x, PlainScopedTerm (θ v x))
    (v : ι) (pol : Bool) (f : Nat) (hf : σ.colourable f)
    (args : Fin (σ.arity f) → Term σ)
    (hargs : ∀ i, PlainTerm (args i)) :
    ∃ args' : Fin (σ.arity f) → Term σ,
      ((ScopedTerm.subst θ
        (ScopedTerm.fromTerm v
          (Term.app (.colour pol f hf) args))).toSource code) =
        Term.app (.colour pol f hf) args' ∧
      ∀ i, PlainTerm (args' i) := by
  refine ⟨fun i =>
    ((ScopedTerm.subst θ
      (ScopedTerm.fromTerm v (args i))).toSource code), rfl, ?_⟩
  intro i
  exact PlainScopedTerm.toSource code
    (PlainScopedTerm.subst_closed
      (PlainScopedTerm.fromTerm v (hargs i)) θ hθ)

/-- The prefix-only restriction is preserved by the source MGU for
every old source ray and every actual old diagram occurrence scope.
The source predicate is now stable under the concrete source
reification, not just as an informal paper fragment restriction. -/
theorem DiagramOver.principal_reified_prefix_stable
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (v : Fin δ.diagram.presentation.graph.vertexCount)
    (r : Term σ)
    (hr : PrefixSourceRay A r) :
    PrefixSourceRay A
      ((ScopedTerm.subst u.substitution
        (ScopedTerm.fromTerm v r)).toSource
          (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)) := by
  obtain ⟨pol, f, hf, args, hform, hargs, hp⟩ := hr
  subst r
  obtain ⟨args', hform', hplain⟩ :=
    ScopedTerm.reified_prefix_after_plain_subst
      (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)
      u.substitution (δ.selectedEdgePrincipal_plain e₀ u)
      v pol f hf args hargs
  exact ⟨pol, f, hf, args', hform', hplain, hp⟩

end TranscendentalSyntax.SourceStellar
