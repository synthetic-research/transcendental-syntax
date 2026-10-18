import TranscendentalSyntax.SourceStellarSyntax

/-!
# Audit of Eng–Seiller (2022), Notation 2.4 / Convention 2.5

The paper calls a *renaming* any substitution sending variables to
variables, and writes φ₁ ≈α φ₂ when there *exists* such a renaming
mapping φ₁ onto φ₂. Under a literal, unrestricted interpretation this
binary relation is not symmetric, hence cannot itself be the setoid
used in Convention 2.5.

This module gives an independent finite counterexample. The preceding
\`AlphaEq\` relation uses actual bijections and is an equivalence, but
the source-faithfulness of replacing the paper's wording by bijections
remains a research choice, not a theorem about the paper.
-/

namespace TranscendentalSyntax.SourceStellarAlphaAudit
open SourceStellar

/-- The directional relation obtained by reading the paper's phrase
    "there exists a renaming" as an arbitrary variable-to-variable
    substitution, rather than as an invertible permutation. -/
def OneWayRenaming {σ : Signature} {n : Nat}
    (a b : Star σ n) : Prop :=
  ∃ ρ : Nat → Nat, renameStar ρ a = b

private def σ : Signature :=
  { arity := fun _ => 0
    colourable := fun _ => False }

/-- Two distinct variables in the same indexed star. -/
private def separate : Star σ 2 :=
  fun i => Term.var i.val

/-- Two occurrences of *the same* variable. -/
private def collapsed : Star σ 2 :=
  fun _ => Term.var 0

theorem can_collapse :
    OneWayRenaming separate collapsed := by
  refine ⟨fun _ => 0, ?_⟩
  rfl

theorem cannot_split :
    ¬ OneWayRenaming collapsed separate := by
  rintro ⟨ρ, hρ⟩
  have h0 := congrArg (fun s : Star σ 2 =>
    s ⟨0, by decide⟩) hρ
  have h1 := congrArg (fun s : Star σ 2 =>
    s ⟨1, by decide⟩) hρ
  have p0 : ρ 0 = 0 := by
    simpa [renameStar, collapsed, separate, Term.rename] using h0
  have p1 : ρ 0 = 1 := by
    simpa [renameStar, collapsed, separate, Term.rename] using h1
  omega

/-- Concrete failure of symmetry under the literal non-injective
    interpretation of "renaming". -/
theorem oneWayRenaming_not_symmetric :
    OneWayRenaming separate collapsed ∧
    ¬ OneWayRenaming collapsed separate :=
  ⟨can_collapse, cannot_split⟩

/-- By contrast, the bijective \`AlphaEq\` quotient preserves
    distinctions between variable-occurrence patterns. -/
theorem not_alphaEq_collapsed_separate :
    ¬ AlphaEq collapsed separate := by
  rintro ⟨ρ, hρ⟩
  exact cannot_split ⟨ρ.forward, hρ⟩

end TranscendentalSyntax.SourceStellarAlphaAudit
