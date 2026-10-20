import TranscendentalSyntax.PrincipalActualisationObservations
import TranscendentalSyntax.Paper2022GroundValueConfluence

/-!
# Heterogeneous joint observations and two-route ground contextual adequacy

Source-scope types genuinely differ after nondeleting ES2022 Phi+phi
fusion. Hence old and residual output terms should NOT be compared by
pretending their internal vertex-variable types are equal.

An external observer instead supplies a *single shared target scope*
W, plus ONE coherent substitution of each source's entire variable
supply into that scope. This makes fully coloured output constraints
comparable without conflating internal occurrence identities.

We prove:
  (1) complete external joint behavior is independent of principal
      representative for any diagram, any target scope W;
  (2) for ACTUAL two-step Phi+phi source paths, ALL originally GROUND
      free-ray observations have exactly the same joint external
      behavior under EITHER edge order;
  (3) the source of that equivalence is an explicit forced target
      family. Ground-only output behavior cannot witness the failure
      of the missing open-variable A2 reverse scope transport.

No full execution confluence, output-counting or global inverse of
the A2 scope-back map is asserted.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Heterogeneous joint observation with external variables of
ARBITRARY scope W. One common cross-scope substitution specializes
every fully coloured free-ray term of this diagram simultaneously.

Unlike the older JointRealisable, W need not equal the diagram's
vertex index type. The observer can therefore use the SAME target
term family to interrogate diagrams with different internal scopes. -/
def DiagramOver.PrincipalProblemSolution.ExternalJointRealisable
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution)
    {W : Type}
    (target : {p : RayPort δ.diagram.presentation.graph // FreePort δ p} →
      ScopedTerm σ W) : Prop :=
  ∃ η : Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ W,
    ∀ p, ScopedTerm.substAcross η (u.actualisation p) = target p

/-- Representative independence holds even for an EXTERNAL
heterogeneous observation scope. Every factoring substitution is
composed once before reading all ports; there is no per-port
existential choice of a different context. -/
theorem DiagramOver.PrincipalProblemSolution.externalJointRealisable_iff
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u v : δ.PrincipalProblemSolution)
    {W : Type}
    (target : {p : RayPort δ.diagram.presentation.graph // FreePort δ p} →
      ScopedTerm σ W) :
    u.ExternalJointRealisable target ↔
      v.ExternalJointRealisable target := by
  obtain ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩ :=
    u.actualisations_mutual_instances v
  constructor
  · rintro ⟨η, hη⟩
    refine ⟨fun w x => ScopedTerm.substAcross η (ν w x), ?_⟩
    intro p
    calc
      ScopedTerm.substAcross
          (fun w x => ScopedTerm.substAcross η (ν w x))
          (v.actualisation p) =
        ScopedTerm.substAcross η
          (ScopedTerm.subst ν (v.actualisation p)) :=
        (ScopedTerm.substAcross_comp ν η _).symm
      _ = ScopedTerm.substAcross η (u.actualisation p) :=
        congrArg (ScopedTerm.substAcross η) (hν p)
      _ = target p := hη p
  · rintro ⟨η, hη⟩
    refine ⟨fun w x => ScopedTerm.substAcross η (μ w x), ?_⟩
    intro p
    calc
      ScopedTerm.substAcross
          (fun w x => ScopedTerm.substAcross η (μ w x))
          (u.actualisation p) =
        ScopedTerm.substAcross η
          (ScopedTerm.subst μ (u.actualisation p)) :=
        (ScopedTerm.substAcross_comp μ η _).symm
      _ = ScopedTerm.substAcross η (v.actualisation p) :=
        congrArg (ScopedTerm.substAcross η) (hμ p)
      _ = target p := hη p


/-- When the external observer chooses precisely the source's own
vertex scope, heterogeneous substitution specializes to ordinary
source substitution. No quotient or scope identification is hidden
in the new observation interface. -/
theorem ScopedTerm.substAcross_sameScope
    {σ : Signature} {V : Type}
    (η : V → Nat → ScopedTerm σ V)
    (t : ScopedTerm σ V) :
    ScopedTerm.substAcross η t = ScopedTerm.subst η t := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head
          (fun i => ScopedTerm.substAcross η (args i)) =
        ScopedTerm.app head
          (fun i => ScopedTerm.subst η (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- The heterogeneous definition is a CONSERVATIVE extension of
the prior, verified #74 joint-observation predicate: choosing the
original source variable scope reproduces the old relation exactly,
with the SAME single coherent witnessing substitution. -/
theorem DiagramOver.PrincipalProblemSolution.externalJoint_self_iff
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution)
    (target : {p : RayPort δ.diagram.presentation.graph // FreePort δ p} →
      ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)) :
    u.ExternalJointRealisable target ↔ u.JointRealisable target := by
  constructor
  · rintro ⟨η, hη⟩
    refine ⟨η, ?_⟩
    intro p
    exact (ScopedTerm.substAcross_sameScope η (u.actualisation p)).symm.trans
      (hη p)
  · rintro ⟨η, hη⟩
    refine ⟨η, ?_⟩
    intro p
    exact (ScopedTerm.substAcross_sameScope η (u.actualisation p)).trans
      (hη p)

/-- Ground fully coloured terms are immune to ALL heterogeneous
substitutions, even when the target scope differs from the original.
Both sides here inhabit the same fixed external Unit scope. This
is a genuine constructor induction with arbitrary source arities. -/
theorem ScopedTerm.ground_substAcross_external_reify
    {σ : Signature} {V : Type}
    (code : ScopeCode V)
    (η : V → Nat → ScopedTerm σ Unit)
    (t : ScopedTerm σ V)
    (hg : ScopedTerm.Ground t) :
    ScopedTerm.substAcross η t =
      ScopedTerm.fromTerm () (t.toSource code) := by
  induction t with
  | var v x =>
      exact False.elim hg
  | app head args ih =>
      change ScopedTerm.app head
          (fun i => ScopedTerm.substAcross η (args i)) =
        ScopedTerm.app head
          (fun i => ScopedTerm.fromTerm () ((args i).toSource code))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i (hg i)

/-- An original free-ray occurrence equipped with proof that its
FULLY COLOURED old value is ground. Retains the actual occurrence
index, not a source-template ray key or a set-valued output. -/
abbrev DiagramOver.GroundFreePort
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) :=
  {p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p} //
    ScopedTerm.Ground (δ.freeRayTerm p)}

/-- The canonical fully coloured ground output, expressed in a
SHARED external Unit-scoped term language. No names from the final
contracted diagram survive. -/
noncomputable def DiagramOver.originalGroundTarget
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (p : δ.GroundFreePort) : ScopedTerm σ Unit :=
  ScopedTerm.fromTerm ()
    ((δ.freeRayTerm p.val).toSource
      (ScopeCode.forFin δ.diagram.presentation.graph.vertexCount))

/-- A contextual observation of the genuinely two-step contracted
diagram, restricted to original ground free-ray occurrences.

The witness η specializes ALL of that final source diagram's
scoped variables into ONE common external Unit type. The target
family is indexed by ORIGINAL ground ports using the verified
two-step source free-port isomorphism. -/
def DiagramOver.ObjectiveTwoStep.ExternalGroundJointRealisable
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A} {h : δ.ObjectiveFusionReady}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀}
    (w : δ.ObjectiveTwoStep h e₀ e₁ hne)
    (r : w.finalDiagram.PrincipalProblemSolution)
    (target : δ.GroundFreePort → ScopedTerm σ Unit) : Prop :=
  ∃ η : Fin w.finalDiagram.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ Unit,
    ∀ p : δ.GroundFreePort,
      ScopedTerm.substAcross η
        (r.actualisation (w.freePortIso.forward p.val)) = target p

/-- A ground free-ray observation at the final ACTUAL source diagram
is FORCED to the canonical original ground value, under ANY external
substitution. This uses the two-step source-level ground theorem
rather than identifying the old and new variable supplies. -/
theorem DiagramOver.ObjectiveTwoStep.externalGround_forced
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A} {h : δ.ObjectiveFusionReady}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀}
    (w : δ.ObjectiveTwoStep h e₀ e₁ hne)
    (r : w.finalDiagram.PrincipalProblemSolution)
    (η : Fin w.finalDiagram.diagram.presentation.graph.vertexCount →
       Nat → ScopedTerm σ Unit)
    (p : δ.GroundFreePort) :
    ScopedTerm.substAcross η
      (r.actualisation (w.freePortIso.forward p.val)) =
        δ.originalGroundTarget p := by
  obtain ⟨hground, hvalue⟩ :=
    w.ground_free_value p.val p.property
  have hsub :
      ScopedTerm.subst r.substitution
        (w.finalDiagram.freeRayTerm (w.freePortIso.forward p.val)) =
      w.finalDiagram.freeRayTerm (w.freePortIso.forward p.val) :=
    ScopedTerm.subst_ground r.substitution _ hground
  have hrground :
      ScopedTerm.Ground
        (r.actualisation (w.freePortIso.forward p.val)) := by
    change ScopedTerm.Ground
      (ScopedTerm.subst r.substitution
        (w.finalDiagram.freeRayTerm (w.freePortIso.forward p.val)))
    rw [hsub]
    exact hground
  calc
    ScopedTerm.substAcross η
      (r.actualisation (w.freePortIso.forward p.val)) =
        ScopedTerm.fromTerm ()
          ((r.actualisation (w.freePortIso.forward p.val)).toSource
            (ScopeCode.forFin
              w.finalDiagram.diagram.presentation.graph.vertexCount)) :=
      ScopedTerm.ground_substAcross_external_reify _ η _ hrground
    _ = ScopedTerm.fromTerm ()
          ((w.finalDiagram.freeRayTerm
            (w.freePortIso.forward p.val)).toSource
            (ScopeCode.forFin
              w.finalDiagram.diagram.presentation.graph.vertexCount)) := by
          change ScopedTerm.fromTerm ()
              ((ScopedTerm.subst r.substitution
                (w.finalDiagram.freeRayTerm
                  (w.freePortIso.forward p.val))).toSource
                (ScopeCode.forFin
                  w.finalDiagram.diagram.presentation.graph.vertexCount)) =
            _
          rw [hsub]
    _ = δ.originalGroundTarget p := congrArg (ScopedTerm.fromTerm ()) hvalue

/-- A complete classification of ALL simultaneously attainable
ground-only observation assignments of ANY two-step source result:
the context passes if and only if it requests EVERY original
ground output's literal fully coloured value.

This is a much stronger quantification than equality for one
selected test, and is independent of both chosen MGUs and final
principal representative. Its target is a common external scope. -/
theorem DiagramOver.ObjectiveTwoStep.externalGround_iff_original
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A} {h : δ.ObjectiveFusionReady}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    {hne : e₁ ≠ e₀}
    (w : δ.ObjectiveTwoStep h e₀ e₁ hne)
    (r : w.finalDiagram.PrincipalProblemSolution)
    (target : δ.GroundFreePort → ScopedTerm σ Unit) :
    w.ExternalGroundJointRealisable r target ↔
      ∀ p, target p = δ.originalGroundTarget p := by
  constructor
  · rintro ⟨η, hη⟩ p
    exact (hη p).symm.trans (w.externalGround_forced r η p)
  · intro ht
    refine ⟨fun _ _ => ScopedTerm.var () 0, ?_⟩
    intro p
    exact (w.externalGround_forced r
      (fun _ _ => ScopedTerm.var () 0) p).trans (ht p).symm

/-- For TWO different physical source Phi+phi contraction orders,
the complete simultaneously realisable behavior on all original
GROUND ports agrees, measured in the SAME external target syntax.

The two proof-carrying routes have separate vertex variable types,
selected edge MGUs and final principal witnesses; no unproved
cross-scope bijection or reverse principal factorization is used.
This is a genuine (restricted) contextual confluence theorem. -/
theorem DiagramOver.ObjectiveTwoStep.externalGround_crossOrder_iff
    {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    {δ : DiagramOver Ψ A} {h : δ.ObjectiveFusionReady}
    {e₀ e₁ : Fin δ.diagram.presentation.graph.edgeCount}
    (hne : e₁ ≠ e₀)
    (w₀₁ : δ.ObjectiveTwoStep h e₀ e₁ hne)
    (w₁₀ : δ.ObjectiveTwoStep h e₁ e₀ hne.symm)
    (r₀₁ : w₀₁.finalDiagram.PrincipalProblemSolution)
    (r₁₀ : w₁₀.finalDiagram.PrincipalProblemSolution)
    (target : δ.GroundFreePort → ScopedTerm σ Unit) :
    w₀₁.ExternalGroundJointRealisable r₀₁ target ↔
      w₁₀.ExternalGroundJointRealisable r₁₀ target := by
  exact (w₀₁.externalGround_iff_original r₀₁ target).trans
    (w₁₀.externalGround_iff_original r₁₀ target).symm

end TranscendentalSyntax.SourceStellar
