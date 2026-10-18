import TranscendentalSyntax.PrincipalDualityCounterexample
import TranscendentalSyntax.FusionFreeRayValues

/-!
# A sufficient colour-sensitive certificate for residual source Dual

The existing counterexample fusedCanonicalResidual_not_dual shows that
correctness of the colour-ERASED equation family, even with a principal
unifier, does NOT imply that all remaining coloured rays satisfy Dual.

Here we state a source-syntax-level sufficient condition instead of
silently carrying the old edge's existential Dual witness.

It requires ONE common colour-sensitive substitution that equates each
residual left ray with the polarity opposite of its right partner.
This stronger single-namespace equation entails the source's
independently refreshed existential Dual judgment.

This is a new explicitly declared sufficient condition of the Lean
reconstruction, not an assertion that Eng's thesis requires it.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Stronger than source Dual, because variables on both sides share
ONE actual namespace and one joint colour-sensitive substitution. -/
def JointColouredInstance {σ : Signature}
    (A : Bool → Nat → Prop) (r s : Term σ) : Prop :=
  HasSelectedColour A r ∧
  HasSelectedColour A s ∧
  ∃ η : Nat → Term σ,
    Term.subst η r = Term.subst η (Term.opposite s)

/-- A coherent colour-sensitive solution gives a genuine source
dual link. The source requires two independent copies of local
variables, so we pull their even/odd renamed variables back into the
single shared name space before applying the common solution. -/
theorem dual_of_jointColouredInstance
    {σ : Signature} (A : Bool → Nat → Prop)
    (r s : Term σ)
    (h : JointColouredInstance A r s) :
    Dual A r s := by
  obtain ⟨hr, hs, η, heq⟩ := h
  let κ : Nat → Term σ := fun n => η (n / 2)
  refine ⟨hr, hs, κ, ?_⟩
  have heven :
      Term.subst κ (Term.rename (fun x => 2 * x) r) =
      Term.subst η r := by
    rw [Term.subst_rename]
    have hk : (fun x => κ (2 * x)) = η := by
      funext x
      change η ((2 * x) / 2) = η x
      congr 1
      omega
    rw [hk]
  have hodd :
      Term.subst κ
        (Term.opposite (Term.rename (fun x => 2 * x + 1) s)) =
      Term.subst η (Term.opposite s) := by
    rw [Term.opposite_rename, Term.subst_rename]
    have hk : (fun x => κ (2 * x + 1)) = η := by
      funext x
      change η ((2 * x + 1) / 2) = η x
      congr 1
      omega
    rw [hk]
  exact heven.trans (heq.trans hodd.symm)

/-- A SINGLE global colour-compatible residual substitution is
sufficient for EVERY surviving linked ray-pair to remain Dual.

This cannot be inferred from an ordinary erased principal unifier:
the checked principal-fusion counterexample has individually dual old
edges but no consistent coloured witness for the retained pair. -/
theorem dual_family_of_joint_coloured_solution
    {σ : Signature} {E : Type}
    (A : Bool → Nat → Prop)
    (left right : E → Term σ)
    (hleft : ∀ e, HasSelectedColour A (left e))
    (hright : ∀ e, HasSelectedColour A (right e))
    (η : Nat → Term σ)
    (hη : ∀ e, Term.subst η (left e) =
      Term.subst η (Term.opposite (right e))) :
    ∀ e, Dual A (left e) (right e) := by
  intro e
  apply dual_of_jointColouredInstance A
  exact ⟨hleft e, hright e, η, hη e⟩

end TranscendentalSyntax.SourceStellar
