import TranscendentalSyntax.Paper2022ResidualCoherence
import TranscendentalSyntax.PrincipalPrefixSourcePreservation

/-!
# Reflection of the objective prefix fragment through source instances

A true source ray in the 2022 nondeleting Φ+φ may differ from the
canonical substituted ray at an old graph occurrence. Nevertheless,
if the canonical ray has a selected signed outer head and plain
arguments, and the source ray itself has selected colour, then that
source ray ALREADY had the same signed outer head and plain arguments.
Substitution cannot alter a nonvariable head or erase internal colour.

This is deliberately a reflection theorem, not an assumption of
unchanged templates or coherent alpha-renaming.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-- If an instance of a first-order term is entirely plain, the
original term was entirely plain. Substitution can introduce colours
at variables, but it cannot remove an existing coloured constructor. -/
theorem PlainTerm.of_subst (μ : Nat → Term σ)
    (t : Term σ) (h : PlainTerm (Term.subst μ t)) :
    PlainTerm t := by
  induction t with
  | var x => exact .var x
  | app head args ih =>
      cases head with
      | plain f =>
          have hp : ∀ i, PlainTerm (Term.subst μ (args i)) := by
            cases h with
            | app _ _ hx => exact hx
          exact .app f args (fun i => ih i (hp i))
      | colour pol f hf => cases h

/-- Reflection of a *specified* outer signed colour and all plain
arguments through substitution. The uninstantiated source ray must
have a selected colour: otherwise a bare variable could specialize
to the signed head, which would invalidate this reflection. -/
theorem Term.selectedPrefix_of_subst
    (A : Bool → Nat → Prop)
    (t : Term σ) (μ : Nat → Term σ)
    (pol : Bool) (f : Nat) (hf : σ.colourable f)
    (args' : Fin (σ.arity f) → Term σ)
    (hs : HasSelectedColour A t)
    (he : Term.subst μ t = Term.app (.colour pol f hf) args')
    (hp : ∀ i, PlainTerm (args' i)) :
    ∃ args : Fin (σ.arity f) → Term σ,
      t = Term.app (.colour pol f hf) args ∧
      ∀ i, PlainTerm (args i) := by
  cases t with
  | var x =>
      simp [HasSelectedColour] at hs
  | app head args =>
      cases head with
      | plain g =>
          cases he
      | colour q g hg =>
          have hh : (Head.colour q g hg : Head σ) =
              .colour pol f hf := by
            injection he with hh
          cases hh
          have heargs :
              (fun i => Term.subst μ (args i)) = args' := by
            injection he with _ hh
            exact hh
          refine ⟨args, rfl, ?_⟩
          intro i
          apply PlainTerm.of_subst μ (args i)
          rw [congrFun heargs i]
          exact hp i

/-- Transport of 2022 objective/prefix-only syntax backwards from a
canonical diagram to an actual indexed source diagram through an
instance relabelling. The selected colour premise, already part of
InstanceRelabelling, rules out invented coloured heads at variables. -/
theorem PresentedDiagram.InstanceRelabelling.objectivePrefixOnly
    {Φ Φ' : RawConstellation σ} {A : Bool → Nat → Prop}
    {d : PresentedDiagram Φ A}
    (c : d.InstanceRelabelling Φ')
    (ho : (presentedDiagramOver d).ObjectivePrefixOnly) :
    c.toDiagramOver.ObjectivePrefixOnly := by
  intro e
  obtain ⟨pol, f, hf, left, right, hl, hr, hpl, hpr, ha, hb⟩ := ho e
  have hleft := Term.selectedPrefix_of_subst A
    (c.selectedRay e false).value (c.instantiateRay e false)
    pol f hf left (c.selectedColour e false) (by
      rw [← c.valueInstance e false]
      exact hl) hpl
  have hright := Term.selectedPrefix_of_subst A
    (c.selectedRay e true).value (c.instantiateRay e true)
    (!pol) f hf right (c.selectedColour e true) (by
      rw [← c.valueInstance e true]
      exact hr) hpr
  obtain ⟨left', hl', hpl'⟩ := hleft
  obtain ⟨right', hr', hpr'⟩ := hright
  exact ⟨pol, f, hf, left', right', hl', hr', hpl', hpr', ha, hb⟩

/-- Actual occurrence-expanded canonical principal residual still
belongs to the objective/prefix-only sublanguage. -/
theorem DiagramOver.objectiveCanonicalResidual_prefixOnly
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ) (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    (δ.objectiveCanonicalResidualDiagramOver hi ho hc e₀ u).ObjectivePrefixOnly := by
  intro e
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  let c := δ.objectiveCanonicalResidualCarrier hi ho e₀ indices u
  exact c.prefixRays e

/-- Main 2022 syntax preservation result, on the exact nondeleting
Φ+φ source diagram constructed in #48 and verified correct in #49.
No extra post-fusion syntax assumptions are needed. -/
theorem DiagramOver.objectivePaper2022InstanceResidual_prefixOnly
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ) (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    (δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u).ObjectivePrefixOnly :=
  (δ.objectivePaper2022InstanceRelabelling hi ho hc e₀ u).objectivePrefixOnly
    (δ.objectiveCanonicalResidual_prefixOnly hi ho hc e₀ u)

end TranscendentalSyntax.SourceStellar
