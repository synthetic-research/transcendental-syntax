import TranscendentalSyntax.Paper2022ActualisationValueBridge
import TranscendentalSyntax.Paper2022TwoStepOrder
import TranscendentalSyntax.ScopedGroundUnification
import TranscendentalSyntax.ScopedReification

/-!
# Source-level two-step value coherence for ground fully coloured rays

This is a source-calibrated positive fragment of the B0 value-level
confluence question. We use the REAL nondeleting Eng--Seiller 2022
Phi+phi diagram, exact source free-port bijection and both branches of
its source-term construction (fused and untouched).

The condition is that an ORIGINAL *free ray* contains no variables.
For such a ray, a selected MGU cannot modify its constructors, and
Nat reification cannot introduce variable names. Its *fully coloured*
ground source term is preserved through one step, through two steps
in either order, and under ANY later residual principal solution.

This does not establish source confluence for non-ground rays, other
stars or full stellar execution witnesses. No source equations are
silently identified across contracted scopes.
-/

namespace TranscendentalSyntax.SourceStellar

/-- A fully coloured source term has no variables anywhere, including
inside arguments under coloured constructors. -/
def Term.Ground {σ : Signature} : Term σ → Prop
  | .var _ => False
  | .app head args => ∀ i : Fin head.arity, Ground (args i)

/-- Applying the source's scope allocation to a raw term preserves
(and reflects) variable-freeness regardless of vertex scope. -/
theorem ScopedTerm.fromTerm_ground_iff
    {σ : Signature} {V : Type} (v : V) (t : Term σ) :
    ScopedTerm.Ground (ScopedTerm.fromTerm v t) ↔ Term.Ground t := by
  induction t with
  | var x => exact Iff.rfl
  | app head args ih =>
      constructor
      · intro ht i
        exact (ih i).mp (ht i)
      · intro ht i
        exact (ih i).mpr (ht i)

/-- A genuinely variable-free source ray is unchanged by first
tagging its variables with an occurrence and then reifying with ANY
old or new scope code. Signed and nested source constructors are kept
exactly; no colour erasure is performed. -/
theorem Term.ground_fromTerm_toSource
    {σ : Signature} {V : Type}
    (v : V) (code : ScopeCode V)
    (t : Term σ) (ht : Term.Ground t) :
    (ScopedTerm.fromTerm v t).toSource code = t := by
  induction t with
  | var x => exact False.elim ht
  | app head args ih =>
      change Term.app head
        (fun i => (ScopedTerm.fromTerm v (args i)).toSource code) =
        Term.app head args
      apply congrArg (Term.app head)
      funext i
      exact ih i (ht i)

/-- A ground occurrence-scoped ray remains ground under arbitrary
source reification, including when original names are encoded at a
new fused vertex. -/
theorem ScopedTerm.toSource_ground
    {σ : Signature} {V : Type}
    (code : ScopeCode V)
    (t : ScopedTerm σ V) (ht : ScopedTerm.Ground t) :
    Term.Ground (t.toSource code) := by
  induction t with
  | var v x => exact False.elim ht
  | app head args ih =>
      intro i
      exact ih i (ht i)

/-- Groundness of a fully coloured ray is preserved by reification
into any target occurrence, without any choice of variable rename. -/
theorem ScopedTerm.ground_from_reified
    {σ : Signature} {V W : Type}
    (code : ScopeCode V) (w : W)
    (t : ScopedTerm σ V) (ht : ScopedTerm.Ground t) :
    ScopedTerm.Ground
      (ScopedTerm.fromTerm w (t.toSource code)) :=
  (ScopedTerm.fromTerm_ground_iff w (t.toSource code)).mpr
    (ScopedTerm.toSource_ground code t ht)

/-- The fundamental one-step B0 ground-value theorem on the genuine
nondeleting Phi+phi source diagram. For ANY selected principal MGU and
every actual original free port, if the fully coloured free ray was
ground then:
  (a) the actual NEW free ray remains ground;
  (b) its source reification is LITERALLY the original raw ground
      constructor tree.
The result covers the fused/untouched cases and actual port indices,
not just an abstract graph or equivalence of variables. -/
theorem DiagramOver.paper2022GroundFree_value
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hg : ScopedTerm.Ground (δ.freeRayTerm p)) :
    let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
    let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
    ScopedTerm.Ground (Δ.freeRayTerm q) ∧
    (Δ.freeRayTerm q).toSource
        (ScopeCode.forFin Δ.diagram.presentation.graph.vertexCount) =
      (δ.freeRayTerm p).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  classical
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
  let oldCode := ScopeCode.forFin δ.diagram.presentation.graph.vertexCount
  let newCode := ScopeCode.forFin Δ.diagram.presentation.graph.vertexCount
  rcases δ.paper2022AllForward_freeRayTerm hi ho hc e₀ u p with
    ⟨hv, heq⟩ | ⟨hv, heq⟩
  · have hsub : ScopedTerm.subst u.substitution (δ.freeRayTerm p) =
        δ.freeRayTerm p :=
      ScopedTerm.subst_ground u.substitution (δ.freeRayTerm p) hg
    have hh : Δ.freeRayTerm q =
        ScopedTerm.fromTerm q.val.vertex ((δ.freeRayTerm p).toSource oldCode) := by
      simpa only [hsub] using heq
    have hraw : Term.Ground ((δ.freeRayTerm p).toSource oldCode) :=
      ScopedTerm.toSource_ground oldCode (δ.freeRayTerm p) hg
    constructor
    · rw [hh]
      exact (ScopedTerm.fromTerm_ground_iff q.val.vertex
        ((δ.freeRayTerm p).toSource oldCode)).mpr hraw
    · rw [hh]
      exact Term.ground_fromTerm_toSource q.val.vertex newCode
        ((δ.freeRayTerm p).toSource oldCode) hraw
  · let raw := (Classical.choose
        (δ.rawRayAtAvailablePort p.val p.property.1)).value
    have hold : δ.freeRayTerm p =
        ScopedTerm.fromTerm p.val.vertex raw := by
      rfl
    have hraw : Term.Ground raw := by
      apply (ScopedTerm.fromTerm_ground_iff p.val.vertex raw).mp
      rw [← hold]
      exact hg
    have hh : Δ.freeRayTerm q =
        ScopedTerm.fromTerm q.val.vertex raw := heq
    constructor
    · rw [hh]
      exact (ScopedTerm.fromTerm_ground_iff q.val.vertex raw).mpr hraw
    · rw [hh, hold]
      rw [Term.ground_fromTerm_toSource q.val.vertex newCode raw hraw]
      exact (Term.ground_fromTerm_toSource p.val.vertex oldCode raw hraw).symm

/-- The one-step *actualisation*, even under an arbitrary chosen
principal solution of the genuine residual equation problem, returns
exactly the same fully coloured ground source value on this port. -/
theorem DiagramOver.paper2022GroundFree_actualisation
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ)
    (ho : δ.ObjectivePrefixOnly)
    (hc : δ.correct2022)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : (δ.objectivePaper2022InstanceResidualDiagramOver
      hi ho hc e₀ u).PrincipalProblemSolution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hg : ScopedTerm.Ground (δ.freeRayTerm p)) :
    let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
    let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
    (r.actualisation q).toSource
      (ScopeCode.forFin Δ.diagram.presentation.graph.vertexCount) =
    (δ.freeRayTerm p).toSource
      (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  let Δ := δ.objectivePaper2022InstanceResidualDiagramOver hi ho hc e₀ u
  let q := (δ.paper2022RealFreePortIso hi ho hc e₀ u).forward p
  obtain ⟨hground, hraw⟩ :=
    δ.paper2022GroundFree_value hi ho hc e₀ u p hg
  change
    (ScopedTerm.subst r.substitution (Δ.freeRayTerm q)).toSource
        (ScopeCode.forFin Δ.diagram.presentation.graph.vertexCount) =
      (δ.freeRayTerm p).toSource
        (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount)
  rw [ScopedTerm.subst_ground r.substitution (Δ.freeRayTerm q) hground]
  exact hraw

/-- Along BOTH actual contractions, every originally ground free
ray stays ground and retains the exact same fully coloured source
constructor tree. The result is uniform in all initial free ports
satisfying groundness, independently of both chosen MGUs. -/
theorem DiagramOver.ObjectiveTwoStep.ground_free_value
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A} {h : δ.ObjectiveFusionReady}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀}
    (w : δ.ObjectiveTwoStep h e₀ e₁ hne)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hg : ScopedTerm.Ground (δ.freeRayTerm p)) :
    ScopedTerm.Ground (w.finalDiagram.freeRayTerm (w.freePortIso.forward p)) ∧
    (w.finalDiagram.freeRayTerm (w.freePortIso.forward p)).toSource
      (ScopeCode.forFin w.finalDiagram.diagram.presentation.graph.vertexCount) =
    (δ.freeRayTerm p).toSource
      (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount) := by
  let p₁ :=
    (δ.paper2022RealFreePortIso
      h.rayInjective h.prefixOnly h.correct e₀ w.first).forward p
  have h₁ := δ.paper2022GroundFree_value
    h.rayInjective h.prefixOnly h.correct e₀ w.first p hg
  have h₂ := w.middle.paper2022GroundFree_value
    w.middle_ready.rayInjective w.middle_ready.prefixOnly
    w.middle_ready.correct
    (δ.paper2022SurvivorEdge h e₀ e₁ hne w.first) w.second
    p₁ h₁.1
  constructor
  · exact h₂.1
  · exact h₂.2.trans h₁.2

/-- Final fully coloured *principal actualisations* for TWO distinct
physical source-contraction orders coincide on all originally GROUND
free rays after source reification. Both final principal solutions
are arbitrary and may be different. No cross-scope MGU identification,
output quotient or unproved renaming is used. -/
theorem DiagramOver.ObjectiveTwoStep.ground_actualisation_cross_order
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A} {h : δ.ObjectiveFusionReady}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    (hne : e₁ ≠ e₀)
    (w₀₁ : δ.ObjectiveTwoStep h e₀ e₁ hne)
    (w₁₀ : δ.ObjectiveTwoStep h e₁ e₀ hne.symm)
    (r₀₁ : w₀₁.finalDiagram.PrincipalProblemSolution)
    (r₁₀ : w₁₀.finalDiagram.PrincipalProblemSolution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
    (hg : ScopedTerm.Ground (δ.freeRayTerm p)) :
    (r₀₁.actualisation (w₀₁.freePortIso.forward p)).toSource
      (ScopeCode.forFin w₀₁.finalDiagram.diagram.presentation.graph.vertexCount) =
    (r₁₀.actualisation (w₁₀.freePortIso.forward p)).toSource
      (ScopeCode.forFin w₁₀.finalDiagram.diagram.presentation.graph.vertexCount) := by
  obtain ⟨hg₀₁, h₀₁⟩ := w₀₁.ground_free_value p hg
  obtain ⟨hg₁₀, h₁₀⟩ := w₁₀.ground_free_value p hg
  change
    (ScopedTerm.subst r₀₁.substitution
      (w₀₁.finalDiagram.freeRayTerm (w₀₁.freePortIso.forward p))).toSource
        (ScopeCode.forFin w₀₁.finalDiagram.diagram.presentation.graph.vertexCount) =
    (ScopedTerm.subst r₁₀.substitution
      (w₁₀.finalDiagram.freeRayTerm (w₁₀.freePortIso.forward p))).toSource
        (ScopeCode.forFin w₁₀.finalDiagram.diagram.presentation.graph.vertexCount)
  rw [ScopedTerm.subst_ground r₀₁.substitution _ hg₀₁,
    ScopedTerm.subst_ground r₁₀.substitution _ hg₁₀]
  exact h₀₁.trans h₁₀.symm

end TranscendentalSyntax.SourceStellar
