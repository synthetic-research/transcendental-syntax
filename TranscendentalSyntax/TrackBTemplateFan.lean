import TranscendentalSyntax.PermissiveSaturation
import TranscendentalSyntax.TrackBWitnessMultiplicity
import TranscendentalSyntax.DiagramAdmissibility

/-!
# Track B1.0 — a distinct-template fan

The previous permissive obstruction copied one existing negative
template onto a fresh *occurrence*, which is not admissible under
the literal-style TemplateSimpleRayLinks reading of ES2022 Def. 2.16.

This independent fan instead connects the +c port of source template
0 to each of the two *distinct* negative source template indices 1, 2.
Those two unordered template-port pairs differ, so the fan is
template-simple. It fails ES2020 ray-injectivity because the same
positive *occurrence* port is linked twice.

Both selected one-edge diagrams embed into this *one common* fan.
The result distinguishes template-simplicity from ray-injectivity
without assuming that either is the authoritative source variant.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

private def fanGraph : FiniteMultigraph where
  vertexCount := 3
  edgeCount := 2
  source := fun _ => 0
  target := fun e => if e.val = 0 then 1 else 2

private theorem fanConnected : fanGraph.Connected := by
  constructor
  · decide
  · intro u v
    have split (w : Fin 3) :
        w = (0 : Fin 3) ∨ w = (1 : Fin 3) ∨ w = (2 : Fin 3) := by
      have h := w.isLt
      change w.val < 3 at h
      by_cases h0 : w.val = 0
      · exact Or.inl (Fin.ext h0)
      · by_cases h1 : w.val = 1
        · exact Or.inr (Or.inl (Fin.ext h1))
        · right
          right
          have h2 : w.val = 2 := by omega
          exact Fin.ext h2
    have h01 : fanGraph.Walk (0 : Fin 3) (1 : Fin 3) :=
      .step (0 : Fin 2) (Or.inl ⟨rfl,rfl⟩) (.refl _)
    have h02 : fanGraph.Walk (0 : Fin 3) (2 : Fin 3) :=
      .step (1 : Fin 2) (Or.inl ⟨rfl,rfl⟩) (.refl _)
    have h10 := h01.symm
    have h20 := h02.symm
    have h12 := h10.trans h02
    have h21 := h20.trans h01
    rcases split u with hu | hu | hu <;>
      rcases split v with hv | hv | hv
    all_goals subst u; subst v
    all_goals first
      | exact .refl _
      | exact h01
      | exact h02
      | exact h10
      | exact h12
      | exact h20
      | exact h21

private def fanMap : GraphHomomorphism Φ C fanGraph where
  vertex := fun v => v.val
  vertexDefined := by
    intro v
    have hv := v.isLt
    change v.val < 3 at hv
    have h : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
    rcases h with h | h | h
    · simp [Occurs, Φ, h]
    · simp [Occurs, Φ, h]
    · simp [Occurs, Φ, h]
  edge := fun e => if e.val = 0 then link true else link false
  preservesSource := by
    intro e
    have he := e.isLt
    change e.val < 2 at he
    have h : e = (0 : Fin 2) ∨ e = (1 : Fin 2) := by
      by_cases h0 : e.val = 0
      · exact Or.inl (Fin.ext h0)
      · right
        have h1 : e.val = 1 := by omega
        exact Fin.ext h1
    rcases h with h | h
    · subst e; rfl
    · subst e; rfl
  preservesTarget := by
    intro e
    have he := e.isLt
    change e.val < 2 at he
    have h : e = (0 : Fin 2) ∨ e = (1 : Fin 2) := by
      by_cases h0 : e.val = 0
      · exact Or.inl (Fin.ext h0)
      · right
        have h1 : e.val = 1 := by omega
        exact Fin.ext h1
    rcases h with h | h
    · subst e; rfl
    · subst e; rfl

private def fanPresentation : DiagramPresentation Φ C :=
  ⟨fanGraph, fanMap⟩

/-- The two links have different unordered *template*-port pairs:
    {(0,1),(1,0)} and {(0,1),(2,0)}. They share the occurrence
    port (0,1), which is permitted by template-simplicity alone. -/
theorem fan_template_simple : TemplateSimpleRayLinks fanPresentation := by
  letI : DecidableEq TemplateRayPort := inferInstance
  unfold TemplateSimpleRayLinks
  decide

private def fanPresented : PresentedDiagram Φ C where
  presentation := fanPresentation
  connected := fanConnected
  rayLinksSimple :=
    templateSimple_implies_occurrenceSimple fanPresentation fan_template_simple

def templateFan : DiagramOver (quotientOfRaw Φ) C :=
  presentedDiagramOver fanPresented

/-- The literal-style template-simple fan is not a 2020-style
    ray-injective diagram: both edges consume the same positive port. -/
theorem template_fan_not_ray_injective :
    ¬ DiagramRayInjective templateFan := by
  intro hi
  let p : RayPort templateFan.diagram.presentation.graph :=
    ⟨(0 : Fin 3), 1⟩
  have h0 : PortUsedBy templateFan p (0 : Fin 2) := by
    left
    decide
  have h1 : PortUsedBy templateFan p (1 : Fin 2) := by
    left
    decide
  have h := hi p (0 : Fin 2) (1 : Fin 2) h0 h1
  exact (by decide : (0 : Fin 2) ≠ (1 : Fin 2)) h

private theorem finTwoCases (v : Fin 2) :
    v = (0 : Fin 2) ∨ v = (1 : Fin 2) := by
  have hv := v.isLt
  change v.val < 2 at hv
  by_cases hz : v.val = 0
  · exact Or.inl (Fin.ext hz)
  · right
    have ho : v.val = 1 := by omega
    exact Fin.ext ho

/-- Preserve root 0 and source-1 vertex, mapping the original
    edge to the first link of the fan. -/
private def embedOne : DiagramEmbedding (diagram true) templateFan where
  vertex := ⟨Fin.castSucc, fun _ _ h => Fin.castSucc_inj.mp h⟩
  edge := ⟨Fin.castSucc, fun _ _ h => Fin.castSucc_inj.mp h⟩
  starLabel := by
    intro v
    rcases finTwoCases v with h | h
    · subst v; rfl
    · subst v; rfl
  rayLink := by
    intro e
    have bound : e.val < 1 := e.isLt
    have hz : e.val = 0 := by omega
    have he : e = (0 : Fin 1) := Fin.ext hz
    subst e
    exact Or.inl ⟨rfl,rfl⟩

/-- Preserve root 0 and source-2 vertex, mapping the original
    edge to the *second* link of the same fan. -/
private def embedTwo : DiagramEmbedding (diagram false) templateFan where
  vertex := {
    forward := fun v => if v.val = 0 then (0 : Fin 3) else (2 : Fin 3)
    injective := by
      intro x y h
      rcases finTwoCases x with hx | hx <;>
        rcases finTwoCases y with hy | hy
      · exact hx.trans hy.symm
      · subst x; subst y
        exact False.elim (by cases h)
      · subst x; subst y
        exact False.elim (by cases h)
      · exact hx.trans hy.symm
  }
  edge := {
    forward := fun _ => (1 : Fin 2)
    injective := by
      intro x y _
      apply Fin.ext
      have hx : x.val < 1 := x.isLt
      have hy : y.val < 1 := y.isLt
      omega
  }
  starLabel := by
    intro v
    rcases finTwoCases v with h | h
    · subst v; rfl
    · subst v; rfl
  rayLink := by
    intro e
    have bound : e.val < 1 := e.isLt
    have hz : e.val = 0 := by omega
    have he : e = (0 : Fin 1) := Fin.ext hz
    subst e
    exact Or.inl ⟨rfl,rfl⟩

theorem either_candidate_extends_to_template_fan (first : Bool) :
    SourceExtension (chosenDiagram first) (sourceDiagramOf templateFan) := by
  cases first
  · exact ⟨diagram false, templateFan, rfl, rfl, ⟨embedTwo⟩⟩
  · exact ⟨diagram true, templateFan, rfl, rfl, ⟨embedOne⟩⟩

/-- The common fan cannot inject into either original two-vertex
    diagram. Consequently these are genuinely proper extensions. -/
theorem template_fan_not_extension_back (first : Bool) :
    ¬ SourceExtension (sourceDiagramOf templateFan) (chosenDiagram first) := by
  intro h
  obtain ⟨f⟩ := sourceExtension_all_presentations h
    templateFan (diagram first) rfl rfl
  exact no_injection_fin_succ 2 f.vertex.forward f.vertex.injective


/-- The two source edges have the same ground equation c=c.
    The identity substitution is therefore a principal *global*
    solution of the entire two-edge fan, not one MGU per branch. -/
def templateFanPrincipal : templateFan.PrincipalProblemSolution where
  substitution := ScopedTerm.identitySubst
  solves := by
    intro e
    rcases finTwoCases e with h | h
    · subst e
      simp [ScopedEquation.Satisfied, DiagramOver.underlyingEquation,
        templateFan, fanPresented, fanPresentation, presentedDiagramOver,
        fanMap, link, IndexedRay.value, positiveAt, negativeAtOne,
        centre, plus, Term.underlying, Head.underlying,
        ScopedTerm.fromTerm, ScopedTerm.subst];
        first | rfl | (congr 1; funext i; exact Fin.elim0 i)
    · subst e
      simp [ScopedEquation.Satisfied, DiagramOver.underlyingEquation,
        templateFan, fanPresented, fanPresentation, presentedDiagramOver,
        fanMap, link, IndexedRay.value, positiveAt, negativeAtTwo,
        centre, plus, Term.underlying, Head.underlying,
        ScopedTerm.fromTerm, ScopedTerm.subst];
        first | rfl | (congr 1; funext i; exact Fin.elim0 i)
  principal := by
    intro η _
    refine ⟨η, ?_⟩
    intro v x
    rfl

theorem template_fan_correct2022 : templateFan.correct2022 :=
  ⟨templateFanPrincipal.substitution, templateFanPrincipal.solves⟩

/-- The neutral ground a at the common positive vertex remains
    unlinked even after both negative templates have been consumed. -/
theorem template_fan_a_free :
    FreePort templateFan ⟨(0 : Fin 3), 0⟩ := by
  constructor
  · refine ⟨alphaClassOfRaw (⟨2, centre⟩ : RawStar σ), ?_, ?_⟩
    · rfl
    · change (0 : Nat) < 2
      decide
  · rintro ⟨e, he⟩
    rcases finTwoCases e with h | h
    · subst e
      have hleft :
          templateFan.diagram.presentation.leftPort (0 : Fin 2) ≠
            ⟨(0 : Fin 3), 0⟩ := by decide
      have hright :
          templateFan.diagram.presentation.rightPort (0 : Fin 2) ≠
            ⟨(0 : Fin 3), 0⟩ := by decide
      rcases he with he | he
      · exact hleft he
      · exact hright he
    · subst e
      have hleft :
          templateFan.diagram.presentation.leftPort (1 : Fin 2) ≠
            ⟨(0 : Fin 3), 0⟩ := by decide
      have hright :
          templateFan.diagram.presentation.rightPort (1 : Fin 2) ≠
            ⟨(0 : Fin 3), 0⟩ := by decide
      rcases he with he | he
      · exact hleft he
      · exact hright he

/-- The same neutral ground residual survives the source-valid fan. -/
private def fanFreeRay : templateFan.FreeRayWitness where
  port := ⟨(0 : Fin 3), 0⟩
  ray := {
    count := 2
    star := centre
    found := by rfl
    index := 0
  }
  position_eq := rfl
  free := template_fan_a_free

theorem template_fan_actualises_to_a :
    templateFanPrincipal.actualiseAt fanFreeRay =
      ScopedTerm.fromTerm (0 : Fin 3) a := by
  change ScopedTerm.subst ScopedTerm.identitySubst
    (ScopedTerm.fromTerm (0 : Fin 3) a) =
      ScopedTerm.fromTerm (0 : Fin 3) a
  exact ScopedTerm.subst_identity _

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
