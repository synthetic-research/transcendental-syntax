import TranscendentalSyntax.PlainPrincipalUnifiers
import TranscendentalSyntax.ScopedReification

/-!
# Reified prefix-only edge duality under plain scoped principal solutions

Eng–Seiller 2022 Definition 2.21 first erases ray colours and scopes
variables by DIAGRAM OCCURRENCE, while Definition 2.22 applies a
principal solution to the surviving rays. We prove that for
opposite-prefix rays whose arguments are plain, the scoped erased
equation entails source Dual of the fully-coloured reified results.

This is a source-fragment preservation theorem, not an assertion
that all surviving linked ports have a reconstructed dependency edge.
-/

namespace TranscendentalSyntax.SourceStellar

/-- The colour-erasure operation used in the principal plainness
proof is definitionally equivalent on each source constructor to the
existing source-equation erasure in ScopedReification. This lemma
makes the source-fidelity connection explicit rather than relying on
two independently named functions. -/
theorem ScopedTerm.eraseColours_eq_underlying
    {σ : Signature} {ι : Type}
    (t : ScopedTerm σ ι) :
    ScopedTerm.eraseColours t = ScopedTerm.underlying t := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app (.plain head.underlying)
          (fun i => ScopedTerm.eraseColours (args i)) =
        ScopedTerm.app (.plain head.underlying)
          (fun i => ScopedTerm.underlying (args i))
      apply congrArg (ScopedTerm.app (.plain head.underlying))
      funext i
      exact ih i

/-- Reifying independently scoped plain terms preserves their
uncoloured status. The source variable allocator cannot inject
internal signed constructors. -/
theorem PlainScopedTerm.toSource
    {σ : Signature} {ι : Type} (code : ScopeCode ι)
    {t : ScopedTerm σ ι} (h : PlainScopedTerm t) :
    PlainTerm (t.toSource code) := by
  induction h with
  | var v x =>
      exact PlainTerm.var (code.encode v x)
  | app f args h ih =>
      exact PlainTerm.app f (fun i => (args i).toSource code)
        (fun i => ih i)

/-- Plain substitutions preserve plain argument terms in the
occurrence-scoped calculus. -/
theorem PlainScopedTerm.subst_closed
    {σ : Signature} {ι : Type}
    {t : ScopedTerm σ ι} (h : PlainScopedTerm t)
    (θ : ι → Nat → ScopedTerm σ ι)
    (hθ : ∀ v x, PlainScopedTerm (θ v x)) :
    PlainScopedTerm (ScopedTerm.subst θ t) := by
  induction h with
  | var v x => exact hθ v x
  | app f args h ih =>
      exact PlainScopedTerm.app f
        (fun i => ScopedTerm.subst θ (args i))
        (fun i => ih i)

/-- A plain solution of the erased, occurrence-scoped equation
preserves the full source Dual relation after reification, provided
the two actual coloured prefixes are opposites.

This is pointwise on the SAME occurrence-scoped solution; different
edges may share scopes and there is no fresh-renaming shortcut.
-/
theorem ScopedTerm.prefix_dual_after_plain_equation
    {σ : Signature} {ι : Type}
    (A : Bool → Nat → Prop) (code : ScopeCode ι)
    (pol : Bool) (f : Nat) (hf : σ.colourable f)
    (u v : Fin (σ.arity f) → ScopedTerm σ ι)
    (hu : ∀ i, PlainScopedTerm (u i))
    (hv : ∀ i, PlainScopedTerm (v i))
    (hp : A pol f) (hn : A (!pol) f)
    (θ : ι → Nat → ScopedTerm σ ι)
    (hθ : ∀ w x, PlainScopedTerm (θ w x))
    (heq : ScopedTerm.subst θ (ScopedTerm.app (.plain f) u) =
      ScopedTerm.subst θ (ScopedTerm.app (.plain f) v)) :
    Dual A
      ((ScopedTerm.subst θ
        (ScopedTerm.app (.colour pol f hf) u)).toSource code)
      ((ScopedTerm.subst θ
        (ScopedTerm.app (.colour (!pol) f hf) v)).toSource code) := by
  let u' : Fin (σ.arity f) → Term σ :=
    fun i => (ScopedTerm.subst θ (u i)).toSource code
  let v' : Fin (σ.arity f) → Term σ :=
    fun i => (ScopedTerm.subst θ (v i)).toSource code
  have hargs : (fun i => ScopedTerm.subst θ (u i)) =
      (fun i => ScopedTerm.subst θ (v i)) := by
    change ScopedTerm.app (.plain f)
        (fun i => ScopedTerm.subst θ (u i)) =
      ScopedTerm.app (.plain f)
        (fun i => ScopedTerm.subst θ (v i)) at heq
    injection heq
  have hvalues : u' = v' := by
    funext i
    exact congrArg (ScopedTerm.toSource code) (congrFun hargs i)
  have hu' : ∀ i, PlainTerm (u' i) := fun i =>
    PlainScopedTerm.toSource code
      (PlainScopedTerm.subst_closed (hu i) θ hθ)
  have hv' : ∀ i, PlainTerm (v' i) := fun i =>
    PlainScopedTerm.toSource code
      (PlainScopedTerm.subst_closed (hv i) θ hθ)
  have herase : Term.underlying
      (Term.app (.colour pol f hf) u') =
      Term.underlying (Term.app (.colour (!pol) f hf) v') := by
    change Term.app (.plain f)
        (fun i => Term.underlying (u' i)) =
      Term.app (.plain f)
        (fun i => Term.underlying (v' i))
    rw [hvalues]
  have hj := prefix_joint_of_erased_equality A pol f hf
    u' v' hu' hv' hp hn herase
  change Dual A (Term.app (.colour pol f hf) u')
    (Term.app (.colour (!pol) f hf) v')
  exact dual_of_jointColouredInstance A _ _ hj

end TranscendentalSyntax.SourceStellar
