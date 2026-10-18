import TranscendentalSyntax.Duality

/-!
# Source-defined matchability does not automatically make self-fusion defined

Eng thesis 2026, §§49.7 and 51.6--51.9. The printed §51.8 example
[+f(X), -f(g(X))] has two independently alpha-matchable rays but
an undefined *same-star* self-interaction due to the occurs check
X = g(X).

The positive theorem below formalizes only the alpha-duality half
in the existing SourceStellar definition. The undefinedness of
self-interaction is **source-stated** and is separately audited in
docs/source-matchability-vs-execution.md. This does not invent an
operational fusion semantics or claim a complete proof of §51.8.
-/

namespace TranscendentalSyntax.SourceStellar.MatchableVsExecutable

private def σ : Signature where
  arity := fun f => if f = 0 ∨ f = 1 then 1 else 0
  colourable := fun f => f = 0

private def allowed : Bool → Nat → Prop :=
  fun _ f => f = 0

private def positiveF : Term σ :=
  .app (.colour true 0 rfl) (fun _ => .var 0)

private def negativeFG : Term σ :=
  .app (.colour false 0 rfl)
    (fun _ => .app (.plain 1) (fun _ => .var 0))

/-- A witness after independently renaming the left and right
    variables to even/odd scopes. The left variable 0 becomes g(Z)
    and the right variable 1 becomes Z. The input ray pair is
    dual in the source-inspired existential alpha-sense. -/
private def apartWitness : Nat → Term σ
  | 0 => .app (.plain 1) (fun _ => .var 2)
  | 1 => .var 2
  | x => .var x

theorem alpha_matchable :
    Dual allowed positiveF negativeFG := by
  refine ⟨Or.inl rfl, Or.inl rfl, apartWitness, ?_⟩
  rfl

end TranscendentalSyntax.SourceStellar.MatchableVsExecutable
