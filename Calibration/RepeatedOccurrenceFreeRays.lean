import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.DiagramCorrectness
import TranscendentalSyntax.RayLinkInterpretations
import TranscendentalSyntax.DiagramIncidence

/-!
# Repeated star occurrences: diagram-local ray identity and source indexing

Source audit: Eng–Seiller 2022, Definition 2.16 and Notation 2.18.
IdRays(delta) is printed as {(delta(x), j) | x in V_Gdelta, j in I_delta(x)},
using source-template labels delta(x), rather than vertex occurrences x.

This file constructs a GENUINE connected and ray-injective diagram with
two distinct occurrences of the same source star, and proves that two
independently free ray occurrences project to the SAME displayed
(source-template-index, ray-position) pair.

No equivalence between that printed set and a repaired occurrence-level
ray linking graph is assumed.
-/

namespace TranscendentalSyntax.SourceStellar.RepeatedOccurrenceFreeRays

private def σ : Signature where
  arity := fun f => if f = 0 then 1 else 0
  colourable := fun f => f = 0

private def C : Bool → Nat → Prop := fun _ _ => True

private def posG : Term σ :=
  .app (.colour true 0 rfl) (fun _ => .var 0)

private def negG (x : Nat) : Term σ :=
  .app (.colour false 0 rfl) (fun _ => .var x)

/-- Both leaf occurrences share this ONE source template. Its
uncoloured X port (position 1) will be free in each occurrence. -/
private def leaf : Star σ 2 :=
  fun j => if j.val = 0 then posG else .var 0

/-- Two independently usable negative-g ports. -/
private def hub : Star σ 2 :=
  fun j => if j.val = 0 then negG 0 else negG 1

private def Φ : RawConstellation σ :=
  fun i => if i = 0 then some ⟨2, leaf⟩
    else if i = 1 then some ⟨2, hub⟩ else none

private def l : IndexedRay Φ 0 where
  count := 2
  star := leaf
  found := by simp [Φ]
  index := 0

private def h0 : IndexedRay Φ 1 where
  count := 2
  star := hub
  found := by simp [Φ]
  index := 0

private def h1 : IndexedRay Φ 1 where
  count := 2
  star := hub
  found := by simp [Φ]
  index := 1

private theorem dualG0 : Dual C posG (negG 0) := by
  refine ⟨Or.inl trivial, Or.inl trivial, (fun _ => .var 4), ?_⟩
  rfl

private theorem dualG1 : Dual C posG (negG 1) := by
  refine ⟨Or.inl trivial, Or.inl trivial, (fun _ => .var 4), ?_⟩
  rfl

private def edge0 : DependencyEdge Φ C where
  source := 0
  target := 1
  left := l
  right := h0
  dual := by
    simpa [IndexedRay.value, l, h0, leaf, hub] using dualG0

private def edge1 : DependencyEdge Φ C where
  source := 0
  target := 1
  left := l
  right := h1
  dual := by
    simpa [IndexedRay.value, l, h1, leaf, hub] using dualG1

/-- A three-vertex, two-edge path:
       leaf occurrence 0 -- hub occurrence 1 -- leaf occurrence 2.
Both leaves are labelled by *source template index 0*. -/
private def graph : FiniteMultigraph where
  vertexCount := 3
  edgeCount := 2
  source := fun e => if e.val = 0 then 0 else 2
  target := fun _ => 1

private theorem allVertices (v : Fin 3) :
    v = 0 ∨ v = 1 ∨ v = 2 := by
  have b : v.val < 3 := v.isLt
  have cases : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 := by omega
  rcases cases with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem toHub (v : Fin 3) :
    FiniteMultigraph.Walk graph v (1 : Fin 3) := by
  rcases allVertices v with hv | hv | hv
  · subst v
    exact .step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)
  · subst v
    exact .refl _
  · subst v
    exact .step (1 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (.refl _)

private theorem connected : graph.Connected := by
  constructor
  · decide
  · intro u v
    exact (toHub u).trans (toHub v).symm

private def graphMap : GraphHomomorphism Φ C graph where
  vertex := fun v => if v.val = 1 then 1 else 0
  vertexDefined := by
    intro v
    rcases allVertices v with hv | hv | hv
    · subst v; simp [Occurs, Φ]
    · subst v; simp [Occurs, Φ]
    · subst v; simp [Occurs, Φ]
  edge := fun e => if e.val = 0 then edge0 else edge1
  preservesSource := by
    intro e
    have b : e.val < 2 := by
      simpa [graph] using e.isLt
    have cases : e.val = 0 ∨ e.val = 1 := by omega
    rcases cases with h | h
    · have he : e = ⟨0, by decide⟩ := Fin.ext h
      subst e
      rfl
    · have he : e = ⟨1, by decide⟩ := Fin.ext h
      subst e
      rfl
  preservesTarget := by
    intro e
    have b : e.val < 2 := by
      simpa [graph] using e.isLt
    have cases : e.val = 0 ∨ e.val = 1 := by omega
    rcases cases with h | h
    · have he : e = ⟨0, by decide⟩ := Fin.ext h
      subst e
      rfl
    · have he : e = ⟨1, by decide⟩ := Fin.ext h
      subst e
      rfl

private def presentation : DiagramPresentation Φ C :=
  ⟨graph, graphMap⟩

private theorem simple : SimpleRayLinks presentation := by
  unfold SimpleRayLinks
  decide

/-- Even the stricter literal source-template-indexed RLG is a
simple graph: the two links share a template g ray but connect it
to DIFFERENT hub ray positions. There are no loops or parallel
pairs of template rays. -/
theorem template_simple : TemplateSimpleRayLinks presentation := by
  unfold TemplateSimpleRayLinks
  decide

private def presented : PresentedDiagram Φ C where
  presentation := presentation
  connected := connected
  rayLinksSimple := simple

/-- Real source-inspired diagram: two occurrences of template 0,
one of template 1, and TWO distinct g dependency links. -/
def δ : DiagramOver (quotientOfRaw Φ) C :=
  presentedDiagramOver presented

/-- The stronger 2020/thesis-style occurrence-wise distinct-edge-end
injection also holds: the four edge ends occupy four different ports.
This is in addition to both graph-simplicity checks. -/
theorem incidence_injective : δ.IncidencePortInjective := by
  intro ⟨e,side⟩ ⟨f,other⟩ h
  have edges (k : Fin δ.diagram.presentation.graph.edgeCount) :
      k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ := by
    have b : k.val < 2 := k.isLt
    have hk : k.val = 0 ∨ k.val = 1 := by omega
    rcases hk with hk | hk
    · exact Or.inl (Fin.ext hk)
    · exact Or.inr (Fin.ext hk)
  have hleft0 :
      δ.diagram.presentation.leftPort (0 : Fin 2) =
        ⟨(0 : Fin 3), 0⟩ := rfl
  have hright0 :
      δ.diagram.presentation.rightPort (0 : Fin 2) =
        ⟨(1 : Fin 3), 0⟩ := rfl
  have hleft1 :
      δ.diagram.presentation.leftPort (1 : Fin 2) =
        ⟨(2 : Fin 3), 0⟩ := rfl
  have hright1 :
      δ.diagram.presentation.rightPort (1 : Fin 2) =
        ⟨(1 : Fin 3), 1⟩ := rfl
  rcases edges e with he | he <;> rcases edges f with hf | hf
  all_goals subst e; subst f
  all_goals cases side <;> cases other
  all_goals first
    | rfl
    | (exfalso; revert h; decide)

theorem rayInjective : DiagramRayInjective δ :=
  δ.rayInjective_of_incidencePortInjective incidence_injective

def pLeft : RayPort δ.diagram.presentation.graph :=
  ⟨(0 : Fin 3), 1⟩

def pRight : RayPort δ.diagram.presentation.graph :=
  ⟨(2 : Fin 3), 1⟩

/-- Each leaf's X is locally unconnected, even though its g is used. -/
theorem left_free : FreePort δ pLeft := by
  constructor
  · refine ⟨alphaClassOfRaw (⟨2, leaf⟩ : RawStar σ), ?_, by decide⟩
    rfl
  · rintro ⟨e, he⟩
    have absent :
      ∀ e : Fin δ.diagram.presentation.graph.edgeCount,
        δ.diagram.presentation.leftPort e ≠ pLeft ∧
        δ.diagram.presentation.rightPort e ≠ pLeft := by decide
    rcases he with h | h
    · exact (absent e).1 h
    · exact (absent e).2 h

theorem right_free : FreePort δ pRight := by
  constructor
  · refine ⟨alphaClassOfRaw (⟨2, leaf⟩ : RawStar σ), ?_, by decide⟩
    rfl
  · rintro ⟨e, he⟩
    have absent :
      ∀ e : Fin δ.diagram.presentation.graph.edgeCount,
        δ.diagram.presentation.leftPort e ≠ pRight ∧
        δ.diagram.presentation.rightPort e ≠ pRight := by decide
    rcases he with h | h
    · exact (absent e).1 h
    · exact (absent e).2 h

theorem distinct_free_occurrences : pLeft ≠ pRight := by decide

/-- Literal projection used by the 2022 displayed set IdRays(delta):
(source-template-index, ray-position), NOT (diagram vertex, position). -/
def toTemplateRay (p : RayPort δ.diagram.presentation.graph) :
    Nat × Nat :=
  (δ.diagram.presentation.map.vertex p.vertex, p.position)

/-- Different free occurrences collapse to the SAME pair (0,1). -/
theorem two_free_rays_collide_under_source_index :
    toTemplateRay pLeft = toTemplateRay pRight := rfl

theorem source_ray_projection_not_injective :
    ¬ Function.Injective toTemplateRay := by
  intro hi
  exact distinct_free_occurrences
    (hi two_free_rays_collide_under_source_index)

/-- Source-local variable name X=0 has TWO distinct graph-vertex scopes.
Erasing the occurrence from the ray index does not identify these
scoped variables in the equation problem. -/
theorem distinct_free_variable_scopes :
    (ScopedTerm.fromTerm (0 : Fin 3) (.var 0 : Term σ)) ≠
    ScopedTerm.fromTerm (2 : Fin 3) (.var 0 : Term σ) := by
  change (ScopedTerm.var (0 : Fin 3) 0 : ScopedTerm σ (Fin 3)) ≠
    ScopedTerm.var (2 : Fin 3) 0
  apply ScopedTerm.variables_disjoint
  decide


/-!
## Two collapsed free rays survive to different actualised variables

The 2-edge unification problem is g(X_u)=g(Y_h) and
g(X_v)=g(Z_h). A PRINCIPAL solution sends X_u to Y_h and
X_v to Z_h, leaving Y_h and Z_h independent.

This is a stronger semantic witness than counting ports. The literal
source-index pair (0,1) has two different occurrence-scoped
actualisations in the same complete principal solution.
-/

private def μ : Fin 3 → Nat → ScopedTerm σ (Fin 3) :=
  fun v x =>
    if v = (0 : Fin 3) ∧ x = 0 then .var 1 0
    else if v = (2 : Fin 3) ∧ x = 0 then .var 1 1
    else .var v x

private theorem μSolves :
    ∀ e, ScopedEquation.Satisfied μ (δ.underlyingEquation e) := by
  intro e
  have bound : e.val < 2 := e.isLt
  have he : e.val = 0 ∨ e.val = 1 := by omega
  rcases he with he | he
  · have h : e = ⟨0, by decide⟩ := Fin.ext he
    subst e
    rfl
  · have h : e = ⟨1, by decide⟩ := Fin.ext he
    subst e
    rfl

private theorem anySolutionLeft
    (η : Fin 3 → Nat → ScopedTerm σ (Fin 3))
    (hη : ∀ e, ScopedEquation.Satisfied η (δ.underlyingEquation e)) :
    η 0 0 = η 1 0 := by
  have h := hη (0 : Fin 2)
  change ScopedTerm.app (.plain 0) (fun _ => η 0 0) =
    ScopedTerm.app (.plain 0) (fun _ => η 1 0) at h
  simp only [ScopedTerm.app.injEq] at h
  exact congrFun (eq_of_heq h.2) (0 : Fin 1)

private theorem anySolutionRight
    (η : Fin 3 → Nat → ScopedTerm σ (Fin 3))
    (hη : ∀ e, ScopedEquation.Satisfied η (δ.underlyingEquation e)) :
    η 2 0 = η 1 1 := by
  have h := hη (1 : Fin 2)
  change ScopedTerm.app (.plain 0) (fun _ => η 2 0) =
    ScopedTerm.app (.plain 0) (fun _ => η 1 1) at h
  simp only [ScopedTerm.app.injEq] at h
  exact congrFun (eq_of_heq h.2) (0 : Fin 1)

/-- A genuine principal whole-diagram unifier, not an arbitrary
handpicked solution. It preserves the independence of Y_h and Z_h. -/
def principal : δ.PrincipalProblemSolution where
  substitution := μ
  solves := μSolves
  principal := by
    intro η hη
    refine ⟨η, ?_⟩
    intro v x
    by_cases h0 : v = (0 : Fin 3) ∧ x = 0
    · obtain ⟨hv,hx⟩ := h0
      subst v
      subst x
      change η (0 : Fin 3) 0 = ScopedTerm.subst η (μ (0 : Fin 3) 0)
      rw [anySolutionLeft η hη]
      rfl
    · by_cases h2 : v = (2 : Fin 3) ∧ x = 0
      · obtain ⟨hv,hx⟩ := h2
        subst v
        subst x
        change η (2 : Fin 3) 0 = ScopedTerm.subst η (μ (2 : Fin 3) 0)
        rw [anySolutionRight η hη]
        rfl
      · change η v x = ScopedTerm.subst η (μ v x)
        have hμ : μ v x = ScopedTerm.var v x := by
          classical
          unfold μ
          split
          · rename_i hh
            exact False.elim (h0 hh)
          · split
            · rename_i hh
              exact False.elim (h2 hh)
            · rfl
        rw [hμ]
        rfl

theorem correct2022 : δ.correct2022 :=
  ⟨principal.substitution, principal.solves⟩

private def freeRayLeft : δ.FreeRayWitness where
  port := pLeft
  ray := {
    count := 2
    star := leaf
    found := by rfl
    index := 1
  }
  position_eq := rfl
  free := left_free

private def freeRayRight : δ.FreeRayWitness where
  port := pRight
  ray := {
    count := 2
    star := leaf
    found := by rfl
    index := 1
  }
  position_eq := rfl
  free := right_free

theorem actualise_left :
    principal.actualiseAt freeRayLeft =
      ScopedTerm.var (1 : Fin 3) 0 := by rfl

theorem actualise_right :
    principal.actualiseAt freeRayRight =
      ScopedTerm.var (1 : Fin 3) 1 := by rfl

/-- Both leaves project to source ray (0,1), but the actualisations
under ONE principal solution are DIFFERENT variables. -/
theorem same_source_ray_distinct_actualised_values :
    toTemplateRay pLeft = toTemplateRay pRight ∧
    principal.actualiseAt freeRayLeft ≠
      principal.actualiseAt freeRayRight := by
  constructor
  · exact two_free_rays_collide_under_source_index
  · rw [actualise_left, actualise_right]
    intro h
    cases h


/-- A source-template-ray-indexed value function CANNOT reproduce
both occurrence-indexed actualisations of this correct connected
diagram under its checked principal unifier.

If source-ray indexing alone were adequate, such an `output` function
would have to assign two different terms to the identical key (0,1).
-/
theorem no_template_indexed_actualisation :
    ¬ ∃ output : (Nat × Nat) → ScopedTerm σ (Fin 3),
      output (toTemplateRay pLeft) =
        principal.actualiseAt freeRayLeft ∧
      output (toTemplateRay pRight) =
        principal.actualiseAt freeRayRight := by
  rintro ⟨output, hLeft, hRight⟩
  have heq : principal.actualiseAt freeRayLeft =
      principal.actualiseAt freeRayRight :=
    hLeft.symm.trans
      ((congrArg output two_free_rays_collide_under_source_index).trans hRight)
  exact same_source_ray_distinct_actualised_values.2 heq

/-- The restriction is already impossible on the genuine subtype
of free occurrence ports; no auxiliary non-free port is involved. -/
theorem no_descended_actualisation_on_free_occurrences :
    ¬ ∃ output : (Nat × Nat) → ScopedTerm σ (Fin 3),
      (∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
         output (toTemplateRay p.val) =
           principal.actualisation p) := by
  rintro ⟨output, h⟩
  apply no_template_indexed_actualisation
  have hLeft := h (⟨pLeft, left_free⟩ :
    {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
  have hRight := h (⟨pRight, right_free⟩ :
    {p : RayPort δ.diagram.presentation.graph // FreePort δ p})
  refine ⟨output, ?_, ?_⟩
  · exact hLeft.trans (principal.actualisation_witness freeRayLeft)
  · exact hRight.trans (principal.actualisation_witness freeRayRight)


/-!
## The obstruction is not caused by the chosen principal unifier

Every OTHER principal solution must factor the exhibited solution
`μ`. If it identified the two free variable values, applying the
factorizing substitution would force `Y_h = Z_h` in `μ`, absurd.
Hence the non-descent does not disappear by selecting an alternative
principal unifier.
-/

/-- Any principal whole-problem solution must keep the two actualised
free occurrences distinct, because the equation problem does NOT
impose Y_h = Z_h. -/
theorem every_principal_keeps_free_values_distinct
    (u : δ.PrincipalProblemSolution) :
    u.actualiseAt freeRayLeft ≠
      u.actualiseAt freeRayRight := by
  intro h
  obtain ⟨θ, hθ⟩ := u.principal μ μSolves
  have hu : u.substitution (0 : Fin 3) 0 =
      u.substitution (2 : Fin 3) 0 := by
    exact h
  have hmu : μ (0 : Fin 3) 0 = μ (2 : Fin 3) 0 :=
    (hθ (0 : Fin 3) 0).trans
      ((congrArg (ScopedTerm.subst θ) hu).trans
        (hθ (2 : Fin 3) 0).symm)
  change ScopedTerm.var (1 : Fin 3) 0 =
    ScopedTerm.var (1 : Fin 3) 1 at hmu
  cases hmu

/-- No principal actualisation can descend to a single value per
source-template ray: the phenomenon is independent of the choice of
MGU presentation. -/
theorem no_template_indexed_actualisation_for_any_principal
    (u : δ.PrincipalProblemSolution) :
    ¬ ∃ output : (Nat × Nat) → ScopedTerm σ (Fin 3),
      output (toTemplateRay pLeft) = u.actualiseAt freeRayLeft ∧
      output (toTemplateRay pRight) = u.actualiseAt freeRayRight := by
  rintro ⟨output, hLeft, hRight⟩
  have heq : u.actualiseAt freeRayLeft =
      u.actualiseAt freeRayRight :=
    hLeft.symm.trans
      ((congrArg output two_free_rays_collide_under_source_index).trans hRight)
  exact every_principal_keeps_free_values_distinct u heq


/-!
## Canonical free-port accessors for contextual testing

The verified result above used private ray witnesses. These public
port-indexed equations let external B0 tests refer to the identical
genuine source free-ray occurrences without guessing a raw ray choice.
-/

/-- The actual original LEFT free-ray value at the public occurrence
port, before any global unification. -/
theorem canonical_freeRayTerm_left :
    δ.freeRayTerm ⟨pLeft, left_free⟩ =
      (ScopedTerm.var (0 : Fin 3) 0 : ScopedTerm σ (Fin 3)) := by
  exact (δ.freeRayTerm_witness freeRayLeft).trans rfl

/-- The actual original RIGHT free-ray value; it has a different
occurrence scope even though the raw source template is identical. -/
theorem canonical_freeRayTerm_right :
    δ.freeRayTerm ⟨pRight, right_free⟩ =
      (ScopedTerm.var (2 : Fin 3) 0 : ScopedTerm σ (Fin 3)) := by
  exact (δ.freeRayTerm_witness freeRayRight).trans rfl

/-- Principal canonical LEFT actualisation, on the same public
free-port index family used by the other source modules. -/
theorem canonical_principal_left :
    principal.actualisation ⟨pLeft, left_free⟩ =
      (ScopedTerm.var (1 : Fin 3) 0 : ScopedTerm σ (Fin 3)) :=
  (principal.actualisation_witness freeRayLeft).trans actualise_left

/-- Principal canonical RIGHT actualisation. -/
theorem canonical_principal_right :
    principal.actualisation ⟨pRight, right_free⟩ =
      (ScopedTerm.var (1 : Fin 3) 1 : ScopedTerm σ (Fin 3)) :=
  (principal.actualisation_witness freeRayRight).trans actualise_right


/-!
## Two different principal output presentations on the SAME source

The previously chosen MGU orients the first edge by X_left ↦ Y_hub(0).
The opposite variable orientation Y_hub(0) ↦ X_left is ALSO universally
principal, and not literally the same scoped output name. This is an
operationally relevant negative case for B0's proposed unquotiented
value equality, not a counterexample to stellar execution confluence.
-/

private def μAlternate : Fin 3 → Nat → ScopedTerm σ (Fin 3) :=
  fun v x =>
    if v = (1 : Fin 3) ∧ x = 0 then .var 0 0
    else if v = (2 : Fin 3) ∧ x = 0 then .var 1 1
    else .var v x

private theorem μAlternateSolves :
    ∀ e, ScopedEquation.Satisfied μAlternate (δ.underlyingEquation e) := by
  intro e
  have bound : e.val < 2 := e.isLt
  have he : e.val = 0 ∨ e.val = 1 := by omega
  rcases he with he | he
  · have h : e = (0 : Fin 2) := Fin.ext he
    subst e
    rfl
  · have h : e = (1 : Fin 2) := Fin.ext he
    subst e
    rfl

/-- Another MATHEMATICAL PRINCIPAL solution, with the first edge
variable orientation reversed and the second edge unchanged. -/
def alternatePrincipal : δ.PrincipalProblemSolution where
  substitution := μAlternate
  solves := μAlternateSolves
  principal := by
    intro η hη
    refine ⟨η, ?_⟩
    intro v x
    by_cases h1 : v = (1 : Fin 3) ∧ x = 0
    · obtain ⟨hv, hx⟩ := h1
      subst v
      subst x
      change η (1 : Fin 3) 0 = η (0 : Fin 3) 0
      exact (anySolutionLeft η hη).symm
    · by_cases h2 : v = (2 : Fin 3) ∧ x = 0
      · obtain ⟨hv, hx⟩ := h2
        subst v
        subst x
        change η (2 : Fin 3) 0 = η (1 : Fin 3) 1
        exact anySolutionRight η hη
      · change η v x = ScopedTerm.subst η (μAlternate v x)
        have hAlt : μAlternate v x = ScopedTerm.var v x := by
          classical
          unfold μAlternate
          split
          · rename_i hh
            exact False.elim (h1 hh)
          · split
            · rename_i hh
              exact False.elim (h2 hh)
            · rfl
        rw [hAlt]
        rfl

theorem alternate_principal_left :
    alternatePrincipal.actualisation ⟨pLeft, left_free⟩ =
      (ScopedTerm.var (0 : Fin 3) 0 : ScopedTerm σ (Fin 3)) := by
  exact (alternatePrincipal.actualisation_witness freeRayLeft).trans (by rfl)

theorem alternate_principal_right :
    alternatePrincipal.actualisation ⟨pRight, right_free⟩ =
      (ScopedTerm.var (1 : Fin 3) 1 : ScopedTerm σ (Fin 3)) := by
  exact (alternatePrincipal.actualisation_witness freeRayRight).trans (by rfl)


/-- The genuine principal solution of the connected repeated-template
source diagram always returns a bare variable at each scoped input.
The private presentation of this explicit witness is unfolded here,
inside its defining namespace, without exporting private MGU details. -/
theorem principal_variable_image (v : Fin 3) (x : Nat) :
    ∃ w y, principal.substitution v x =
      (ScopedTerm.var w y : ScopedTerm σ (Fin 3)) := by
  classical
  change ∃ w y, μ v x = (ScopedTerm.var w y : ScopedTerm σ (Fin 3))
  unfold μ
  split
  · exact ⟨1, 0, rfl⟩
  · split
    · exact ⟨1, 1, rfl⟩
    · exact ⟨v, x, rfl⟩

end TranscendentalSyntax.SourceStellar.RepeatedOccurrenceFreeRays
