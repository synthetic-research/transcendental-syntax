import TranscendentalSyntax.Paper2022ObjectiveFusionReady
import TranscendentalSyntax.Paper2022RealFreePortIso
import TranscendentalSyntax.NullaryPrincipalUnification

/-!
# Two genuine objective source contractions: a partial operational diamond

This is a *source-level* next step after the old-equation order-coherence
theorem. Unlike the equation problem alone, every intermediate state is
the actual nondeleting Eng–Seiller (2022) Phi+phi source diagram.

Every survivor edge is selected via the original finite graph edge
identity, not by a value-dependent or ambiguous equation-set position.
Both paths exist with source-valid intermediate diagrams under an
explicit single-equation MGU-existence premise for finite scopes.
Their free RAY OCCURRENCES, not necessarily their actualised VALUES,
have one canonical common indexing through the original free ports.

The theorem does NOT claim that the two resulting source constellations
are isomorphic, that their scoped principal substitutions agree, or
that the published stellar execution operator is confluent.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Pick the residual edge whose original identity is e₁ after
removing the *different* original edge e₀. The canonical deletion
isomorphism preserves multiplicity even for repeated equations,
parallel edges, loops and equal-valued rays. -/
noncomputable def DiagramOver.paper2022SurvivorEdge
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A)
    (h : δ.ObjectiveFusionReady)
    (e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : e₁ ≠ e₀)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)) :
    Fin (δ.objectivePaper2022InstanceResidualDiagramOver
      h.rayInjective h.prefixOnly h.correct e₀ u).diagram.presentation.graph.edgeCount :=
  (δ.diagram.presentation.graph.canonicalContractionFinIndex e₀).edge.backward
    ⟨e₁, hne⟩

/-- A proof-carrying sequence of *two actual source fusion steps*
with two specified, DISTINCT original indexed edges.
The second MGU is typed in the newly contracted diagram's scope,
not the original diagram's variable type. -/
structure DiagramOver.ObjectiveTwoStep
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A)
    (h : δ.ObjectiveFusionReady)
    (e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : e₁ ≠ e₀) where
  first : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀)
  second : ScopedEquation.PrincipalUnifier
    ((δ.objectivePaper2022InstanceResidualDiagramOver
      h.rayInjective h.prefixOnly h.correct e₀ first).underlyingEquation
        (δ.paper2022SurvivorEdge h e₀ e₁ hne first))

/-- The genuinely constructed intermediate Φ+φ diagram. -/
noncomputable def DiagramOver.ObjectiveTwoStep.middle
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    {h : δ.ObjectiveFusionReady}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀} (w : δ.ObjectiveTwoStep h e₀ e₁ hne) :=
  δ.objectivePaper2022InstanceResidualDiagramOver
    h.rayInjective h.prefixOnly h.correct e₀ w.first

/-- The middle diagram remains admissible for a second OBJECTIVE
source contraction. No auxiliary semantic closure assumption. -/
theorem DiagramOver.ObjectiveTwoStep.middle_ready
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    {h : δ.ObjectiveFusionReady}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀} (w : δ.ObjectiveTwoStep h e₀ e₁ hne) :
    w.middle.ObjectiveFusionReady :=
  h.closed_under_paper2022 e₀ w.first

/-- The actual second residual diagram, not a hypothetical abstract
equation remainder. Its source constellation is updated a second time,
and its vertex-scope type belongs to the second contracted graph. -/
noncomputable def DiagramOver.ObjectiveTwoStep.finalDiagram
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    {h : δ.ObjectiveFusionReady}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀} (w : δ.ObjectiveTwoStep h e₀ e₁ hne) :=
  w.middle.objectivePaper2022InstanceResidualDiagramOver
    w.middle_ready.rayInjective w.middle_ready.prefixOnly
    w.middle_ready.correct
    (δ.paper2022SurvivorEdge h e₀ e₁ hne w.first)
    w.second

/-- Two physical contractions remain inside the same objective,
correct and ray-injective source fragment. In particular, the next
step does not rely on arbitrary assumptions about the new graph. -/
theorem DiagramOver.ObjectiveTwoStep.final_ready
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    {h : δ.ObjectiveFusionReady}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀} (w : δ.ObjectiveTwoStep h e₀ e₁ hne) :
    w.finalDiagram.ObjectiveFusionReady :=
  w.middle_ready.closed_under_paper2022
    (δ.paper2022SurvivorEdge h e₀ e₁ hne w.first) w.second

/-- The edge count decreases by exactly two **indexed** edges, even
when the two underlying equations are textually the same. This is
not the paper's equation-*set* cardinality. -/
theorem DiagramOver.ObjectiveTwoStep.final_edgeCount
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    {h : δ.ObjectiveFusionReady}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀} (w : δ.ObjectiveTwoStep h e₀ e₁ hne) :
    w.finalDiagram.diagram.presentation.graph.edgeCount =
      (δ.diagram.presentation.graph.edgeCount - 1) - 1 := by
  let e' := δ.paper2022SurvivorEdge h e₀ e₁ hne w.first
  calc
    w.finalDiagram.diagram.presentation.graph.edgeCount =
        w.middle.diagram.presentation.graph.edgeCount - 1 :=
      w.middle.objectivePaper2022Residual_edgeCount
        w.middle_ready.rayInjective w.middle_ready.prefixOnly
        w.middle_ready.correct e' w.second
    _ = (δ.diagram.presentation.graph.edgeCount - 1) - 1 := by
      change
        (δ.objectivePaper2022InstanceResidualDiagramOver
          h.rayInjective h.prefixOnly h.correct e₀ w.first).diagram.presentation.graph.edgeCount - 1 =
        (δ.diagram.presentation.graph.edgeCount - 1) - 1
      rw [δ.objectivePaper2022Residual_edgeCount
        h.rayInjective h.prefixOnly h.correct e₀ w.first]

/-- The two genuine residual port decoders compose: every surviving
final free port has exactly one ORIGINAL free occurrence, including
when different initial stars reused identical templates or ray values.
The output here is the exact port INDEX, not a value-level isomorphism. -/
noncomputable def DiagramOver.ObjectiveTwoStep.freePortIso
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    {h : δ.ObjectiveFusionReady}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀} (w : δ.ObjectiveTwoStep h e₀ e₁ hne) :
    IndexIso
      {p : RayPort δ.diagram.presentation.graph // FreePort δ p}
      {q : RayPort w.finalDiagram.diagram.presentation.graph //
        FreePort w.finalDiagram q} :=
  (δ.paper2022RealFreePortIso
    h.rayInjective h.prefixOnly h.correct e₀ w.first).trans
  (w.middle.paper2022RealFreePortIso
    w.middle_ready.rayInjective w.middle_ready.prefixOnly
    w.middle_ready.correct
    (δ.paper2022SurvivorEdge h e₀ e₁ hne w.first)
    w.second)

/-- The two-step free-ray inventory has no loss and no duplication
of original *occurrences*, irrespective of principal representative. -/
theorem DiagramOver.ObjectiveTwoStep.free_port_no_loss_no_duplication
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    {h : δ.ObjectiveFusionReady}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀} (w : δ.ObjectiveTwoStep h e₀ e₁ hne) :
    (∀ p q : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
      w.freePortIso.forward p = w.freePortIso.forward q → p = q) ∧
    (∀ q : {q : RayPort w.finalDiagram.diagram.presentation.graph //
        FreePort w.finalDiagram q},
      ∃ p, w.freePortIso.forward p = q) := by
  constructor
  · intro p q hp
    have hh := congrArg w.freePortIso.backward hp
    simpa only [w.freePortIso.leftInv] using hh
  · intro q
    exact ⟨w.freePortIso.backward q, w.freePortIso.rightInv q⟩

/-- Every ordered pair of distinct ORIGINAL edges gives a
proof-carrying two-step path of actual source diagrams, provided
single-equation principal unifiers exist in every finite scoped
variable supply. This needs no global MGU coherence between the
middle diagrams, and does not postulate a second diagram solver. -/
theorem DiagramOver.ObjectiveTwoStep.exists_for_order
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A)
    (h : δ.ObjectiveFusionReady)
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : e₁ ≠ e₀) :
    Nonempty (δ.ObjectiveTwoStep h e₀ e₁ hne) := by
  obtain ⟨θ, hθ⟩ := h.correct
  obtain ⟨u⟩ := hMGU _ (δ.underlyingEquation e₀) ⟨θ, hθ e₀⟩
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver
    h.rayInjective h.prefixOnly h.correct e₀ u
  let hΔ : Δ.ObjectiveFusionReady := h.closed_under_paper2022 e₀ u
  let next := δ.paper2022SurvivorEdge h e₀ e₁ hne u
  obtain ⟨η, hη⟩ := hΔ.correct
  obtain ⟨r⟩ := hMGU _
    (Δ.underlyingEquation next) ⟨η, hη next⟩
  exact ⟨⟨u, r⟩⟩

/-- If both orders are performed, their *final free port occurrence
types* are canonically related by transporting through ORIGINAL free
ports. We do not claim final raw ray equality, alpha equivalence,
identical output multiplicity or confluence of stellar execution. -/
noncomputable def DiagramOver.ObjectiveTwoStep.crossOrderFreePortIso
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    {h : δ.ObjectiveFusionReady}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    (hne : e₁ ≠ e₀)
    (w₀₁ : δ.ObjectiveTwoStep h e₀ e₁ hne)
    (w₁₀ : δ.ObjectiveTwoStep h e₁ e₀ hne.symm) :
    IndexIso
      {p : RayPort w₀₁.finalDiagram.diagram.presentation.graph //
        FreePort w₀₁.finalDiagram p}
      {q : RayPort w₁₀.finalDiagram.diagram.presentation.graph //
        FreePort w₁₀.finalDiagram q} :=
  w₀₁.freePortIso.symm.trans w₁₀.freePortIso

/-- The cross-order bijection preserves the exact ORIGINAL occurrence
used as provenance, not merely the same number of output positions. -/
theorem DiagramOver.ObjectiveTwoStep.crossOrder_original_provenance
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    {h : δ.ObjectiveFusionReady}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    (hne : e₁ ≠ e₀)
    (w₀₁ : δ.ObjectiveTwoStep h e₀ e₁ hne)
    (w₁₀ : δ.ObjectiveTwoStep h e₁ e₀ hne.symm)
    (q : {q : RayPort w₀₁.finalDiagram.diagram.presentation.graph //
      FreePort w₀₁.finalDiagram q}) :
    w₁₀.freePortIso.backward
      ((w₀₁.crossOrderFreePortIso hne w₁₀).forward q) =
      w₀₁.freePortIso.backward q := by
  change
    w₁₀.freePortIso.backward
      (w₁₀.freePortIso.forward (w₀₁.freePortIso.backward q)) =
      w₀₁.freePortIso.backward q
  exact w₁₀.freePortIso.leftInv _

/-- Under explicit scope-independent singleton MGU existence,
both source-valid contraction paths are available for every two
distinct original edge occurrences and preserve a bijective free
interface across orders. The theorem establishes a diamond of
*occurrence carriers*, not a confluent diagram or value-level square. -/
theorem DiagramOver.objectiveTwoOrders_exist
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A)
    (h : δ.ObjectiveFusionReady)
    (hMGU : ∀ n, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : e₁ ≠ e₀) :
    ∃ w₀₁ : δ.ObjectiveTwoStep h e₀ e₁ hne,
      ∃ w₁₀ : δ.ObjectiveTwoStep h e₁ e₀ hne.symm,
        Nonempty (IndexIso
          {p : RayPort w₀₁.finalDiagram.diagram.presentation.graph //
            FreePort w₀₁.finalDiagram p}
          {q : RayPort w₁₀.finalDiagram.diagram.presentation.graph //
            FreePort w₁₀.finalDiagram q}) := by
  obtain ⟨w₀₁⟩ :=
    DiagramOver.ObjectiveTwoStep.exists_for_order δ h hMGU e₀ e₁ hne
  obtain ⟨w₁₀⟩ :=
    DiagramOver.ObjectiveTwoStep.exists_for_order δ h hMGU e₁ e₀ hne.symm
  exact ⟨w₀₁, w₁₀, ⟨w₀₁.crossOrderFreePortIso hne w₁₀⟩⟩

/-- In the genuinely nullary source fragment, the finite-scope
single-equation MGU existence hypothesis is *discharged* by the
checked nullary Robinson cases. Hence both physical routes exist
without assuming a higher-level theorem about global MGUs. -/
theorem DiagramOver.objectiveTwoOrders_exist_nullary
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A)
    (h : δ.ObjectiveFusionReady)
    (hz : σ.Nullary)
    (e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount)
    (hne : e₁ ≠ e₀) :
    ∃ w₀₁ : δ.ObjectiveTwoStep h e₀ e₁ hne,
      ∃ w₁₀ : δ.ObjectiveTwoStep h e₁ e₀ hne.symm,
        Nonempty (IndexIso
          {p : RayPort w₀₁.finalDiagram.diagram.presentation.graph //
            FreePort w₀₁.finalDiagram p}
          {q : RayPort w₁₀.finalDiagram.diagram.presentation.graph //
            FreePort w₁₀.finalDiagram q}) := by
  exact δ.objectiveTwoOrders_exist h
    (fun n => ScopedEquation.singleMGUExists_of_nullary
      (V := Fin n) hz)
    e₀ e₁ hne

end TranscendentalSyntax.SourceStellar
