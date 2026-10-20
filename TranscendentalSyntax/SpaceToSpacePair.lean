import TranscendentalSyntax.RayDuality

/-!
# A matchable pair of already-produced intermediate stars

Eng thesis §51.18 produces the separate interaction-space stars
[+g(X)] and [-g(+g(X)), a] but the original two-summand rule
§51.9 cannot interact two *distinct* already-produced Ψ stars.

This Lean theorem establishes source-duality of those specific
rays after independent alpha-scoping; the operational rule's
inability to select Ψ-to-Ψ pairs remains a **source-stated**
rule-topology fact rather than a theorem about an encoded executor.
-/

namespace TranscendentalSyntax.SourceStellar.SpaceToSpacePair

private def σ : Signature where
  arity := fun _ => 1
  colourable := fun f => f = 0

private def allowed : Bool → Nat → Prop :=
  fun _ f => f = 0

private def plusG : Term σ :=
  .app (.colour true 0 rfl) (fun _ => .var 0)

private def minusGOfPlusG : Term σ :=
  .app (.colour false 0 rfl) (fun _ => plusG)

private def witness : Nat → Term σ
  | 0 => .app (.colour false 0 rfl) (fun _ => .var 2)
  | 1 => .var 2
  | x => .var x

/-- The newly exposed positive-g and already-produced negative-g
    ray are existentially dual. Source §51.9 still lacks a transition
    combining their distinct interaction-space stars. -/
theorem intermediate_rays_are_dual :
    Dual allowed plusG minusGOfPlusG := by
  refine ⟨Or.inl rfl, Or.inl rfl, witness, ?_⟩
  rfl

end TranscendentalSyntax.SourceStellar.SpaceToSpacePair
