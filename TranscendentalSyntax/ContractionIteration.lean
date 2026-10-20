import TranscendentalSyntax.ContractionResidual
import TranscendentalSyntax.ContractionRayInjectivity
import TranscendentalSyntax.ContractionCorrectness

/-!
# Iterating contraction steps

A contraction step keeps a diagram correct, ray-injective and objective, so
another step can follow (`ContractionReady`). The objective prefix shape of
the source rays is reflected through substitution instances.

This module merges `Paper2022PrefixPreservation`, `ContractionIteration` (batch 3 of the
ownership blueprint, #82). Their module docstrings follow as sections, and
their declarations are unchanged.
-/

/-!
## Reflection of the objective prefix fragment through source instances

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
            injection he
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

/-- **The step stays in the objective fragment.** Each new edge end
reflects the prefix shape of its substituted old ray through its vertex
instance. -/
theorem DiagramOver.contractEdge_prefixOnly
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ) (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    (δ.contractEdge hi ho hc e₀ u).ObjectivePrefixOnly := by
  intro e
  let indices := δ.diagram.presentation.graph.canonicalContractionFinIndex e₀
  obtain ⟨pol, f, hf, left, right, hl, hr, hpl, hpr, ha, hb⟩ :=
    δ.substitutedEdgeSide_prefix ho e₀ u (indices.edge.forward e).val
  obtain ⟨left', hl', hpl'⟩ := Term.selectedPrefix_of_subst A
    (δ.contractEdgeRay hi e₀ indices u.substitution e false).value _
    pol f hf left
    (δ.contractEdgeRay_selectedColour hi e₀ indices u.substitution e false)
    ((δ.contractEdgeRay_instance hi e₀ indices u.substitution e false).trans hl)
    hpl
  obtain ⟨right', hr', hpr'⟩ := Term.selectedPrefix_of_subst A
    (δ.contractEdgeRay hi e₀ indices u.substitution e true).value _
    (!pol) f hf right
    (δ.contractEdgeRay_selectedColour hi e₀ indices u.substitution e true)
    ((δ.contractEdgeRay_instance hi e₀ indices u.substitution e true).trans hr)
    hpr
  exact ⟨pol, f, hf, left', right', hl', hr', hpl', hpr', ha, hb⟩

end TranscendentalSyntax.SourceStellar


/-!
## Iterability of 2022 nondeleting objective/prefix-only fusion

Studies 48–50 establish the exact closure conditions needed to apply
the SAME mathematical fusion construction again after one step.
This does not assume existence of a principal MGU for each next edge,
nor claim preservation of paper actualisation or free-ray output.

The proof remains deliberately restricted to the stronger
ray-injective/occurrence-simple objective fragment; it does not turn
the printed 2022 permissive diagram definition into that fragment.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- Mathematically sufficient *state predicate* for one more objective
source fusion (given a selected edge and principal unifier). -/
structure DiagramOver.ContractionReady (δ : DiagramOver Ψ A) : Prop where
  correct : δ.correct2022
  rayInjective : DiagramRayInjective δ
  prefixOnly : δ.ObjectivePrefixOnly

/-- The exact nondeleting 2022 paper-source residual preserves all
three assumptions of the source-level fusion construction.
No new post-fusion proof obligation is supplied by the caller. -/
theorem DiagramOver.ContractionReady.contractEdge
    {δ : DiagramOver Ψ A}
    (h : δ.ContractionReady)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    (δ.contractEdge
       h.rayInjective h.prefixOnly h.correct e₀ u).ContractionReady := by
  exact {
    correct := δ.contractEdge_correct2022
      h.rayInjective h.prefixOnly h.correct e₀ u
    rayInjective := δ.contractEdge_rayInjective
      h.rayInjective h.prefixOnly h.correct e₀ u
    prefixOnly := δ.contractEdge_prefixOnly
      h.rayInjective h.prefixOnly h.correct e₀ u
  }

/-- Exact indexed-EDGE count of the canonical residual is one fewer,
including when different edges encode duplicate underlying equations.
This is NOT the paper's ambiguous cardinality of the *set* P(δ). -/
theorem DiagramOver.contractEdge_edgeCount
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ) (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    (δ.contractEdge
      hi ho hc e₀ u).diagram.presentation.graph.edgeCount =
        δ.diagram.presentation.graph.edgeCount - 1 := by
  change
    (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edgeCount =
      δ.diagram.presentation.graph.edgeCount - 1
  by_cases h : δ.diagram.presentation.graph.source e₀ =
      δ.diagram.presentation.graph.target e₀
  · simp [FiniteMultigraph.canonicalContractionFinIndex, h]
  · simp [FiniteMultigraph.canonicalContractionFinIndex, h]

/-- The source fusion construction strictly lowers the indexed edge
count whenever a selected edge exists. This is a natural well-founded
measure for *conditional* iterated reduction, not a proof of the
paper's printed set-cardinality iteration statement. -/
theorem DiagramOver.contractEdge_edgeCount_lt
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ) (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    (δ.contractEdge
      hi ho hc e₀ u).diagram.presentation.graph.edgeCount <
        δ.diagram.presentation.graph.edgeCount := by
  rw [δ.contractEdge_edgeCount hi ho hc e₀ u]
  exact Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) e₀.isLt) (by decide)

end TranscendentalSyntax.SourceStellar
