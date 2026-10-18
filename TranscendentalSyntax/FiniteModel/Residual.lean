import TranscendentalSyntax.FiniteModel.Occurrence

/-!
# Residual observations for a fixed occurrence diagram (Studies 16, 20, 44)

A candidate actualization is obtained by removing ports already used in
selected links, instantiating the remaining ray addresses, and retaining
their occurrence/port provenance.

`residualWith` receives an explicit family of occurrence-local substitutions.
When that substitution satisfies the joint link equations, the result is a
valid *instantiated residual*. This is intentionally **not** yet canonical
stellar actualization: that requires an MGU and a proof of its universal
property, together with alpha-renaming/quotient conventions.

The theorem `jointlyCorrect_postcompose` shows that correctness is preserved
by further uniform substitution of the common result variables.
-/

namespace TranscendentalSyntax

universe u

namespace OccurrenceResidual

/-- Syntactic occupancy test; no correctness or unification shortcut is used. -/
def portUsed (d : OccurrenceDiagram) (p : Port) : Bool :=
  d.wiring.any (fun edge => decide (edge.left = p ∨ edge.right = p))

/-- Concrete indexed residual, retaining every surviving port and its
    occurrence identity; duplicate raw rays remain separate observations.

    An invalid source template contributes no rays; well-formedness and
    template-index bounds should be established separately. -/
def residualWith {Symbol : Type u}
    (templates : List (Star Symbol))
    (d : OccurrenceDiagram)
    (ρ : Nat → Nat → Term Symbol) : List (Port × Ray Symbol) :=
  (List.range d.instances.length).flatMap fun occurrence =>
    match d.instances[occurrence]? with
    | none => []
    | some sourceTemplate =>
      match templates[sourceTemplate]? with
      | none => []
      | some rays =>
        (List.range rays.length).filterMap fun rayIndex =>
          let p : Port := ⟨occurrence, rayIndex⟩
          if portUsed d p then none
          else
            (rays[rayIndex]?).map fun ray =>
              (p, ⟨ray.color, ray.positive,
                Term.subst (ρ occurrence) ray.address⟩)

/-- The whole diagram's equations are still true after postcomposing every
    occurrence-local assignment by the *same* global substitution. -/
theorem jointlyCorrect_postcompose {Symbol : Type u}
    (templates : List (Star Symbol)) (d : OccurrenceDiagram)
    (h : JointlyCorrect templates d) (σ : Nat → Term Symbol) :
    JointlyCorrect templates d := by
  obtain ⟨ρ, hρ⟩ := h
  refine ⟨(fun occurrence x => Term.subst σ (ρ occurrence x)), ?_⟩
  intro edge he
  obtain ⟨ra, rb, hra, hrb, hc, hp, heq⟩ := hρ edge he
  refine ⟨ra, rb, hra, hrb, hc, hp, ?_⟩
  calc
    Term.subst (fun x => Term.subst σ (ρ edge.left.occurrence x)) ra.address
      = Term.subst σ (Term.subst (ρ edge.left.occurrence) ra.address) :=
        (Term.subst_comp (ρ edge.left.occurrence) σ ra.address).symm
    _ = Term.subst σ (Term.subst (ρ edge.right.occurrence) rb.address) :=
      congrArg (Term.subst σ) heq
    _ = Term.subst (fun x => Term.subst σ (ρ edge.right.occurrence x)) rb.address :=
      Term.subst_comp (ρ edge.right.occurrence) σ rb.address

end OccurrenceResidual
end TranscendentalSyntax
