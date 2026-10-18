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


/-- Maximum depth of a source term, including all finite indexed children. -/
private def depth : Term σ → Nat
  | .var _ => 0
  | .app head args =>
      1 + Finset.univ.sup (fun i : Fin head.arity => depth (args i))

/-- Every finite term has strictly smaller depth than its g-wrapping. -/
private theorem depth_lt_g (t : Term σ) :
    depth t <
      depth (Term.app (.plain 1) (fun _ : Fin 1 => t)) := by
  have hle : depth t ≤
      (Finset.univ.sup (fun _ : Fin 1 => depth t)) :=
    Finset.le_sup (Finset.mem_univ (0 : Fin 1))
  change depth t <
    1 + (Finset.univ.sup (fun _ : Fin 1 => depth t))
  omega

/-- The shared-scope equation X = g(X) has no finite solution. -/
theorem no_shared_variable_solution
    (θ : Nat → Term σ) :
    θ 0 ≠ Term.app (.plain 1) (fun _ : Fin 1 => θ 0) := by
  intro h
  have hh := congrArg depth h
  have hs := depth_lt_g (θ 0)
  omega

/-- The §51.8 same-star pair cannot be unified in its original shared
    variable scope; compare alpha_matchable's refreshed scopes above. -/
theorem same_star_not_unifiable
    (θ : Nat → Term σ) :
    Term.subst θ positiveF ≠
      Term.subst θ (Term.opposite negativeFG) := by
  intro h
  change
    Term.app (.colour true 0 rfl) (fun _ : Fin 1 => θ 0) =
    Term.app (.colour true 0 rfl)
      (fun _ : Fin 1 =>
        Term.app (.plain 1) (fun _ : Fin 1 => θ 0)) at h
  simp only [Term.app.injEq] at h
  have heq : θ 0 =
      Term.app (.plain 1) (fun _ : Fin 1 => θ 0) :=
    congrFun (eq_of_heq h.2) (0 : Fin 1)
  exact no_shared_variable_solution θ heq

end TranscendentalSyntax.SourceStellar.MatchableVsExecutable
