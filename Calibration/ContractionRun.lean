import TranscendentalSyntax.ContractionSequence

/-!
# A contraction run, from a diagram to its actualisation

A calibration of `ContractionActualisation` and `ContractionSequence`, asked
for in the review of #139. It runs both contraction steps of a three-vertex
diagram. The first step has:
- a selected unifier that is not the identity: it sends `X` to `f(Y)`;
- an untouched vertex;
- a free ray on each side: one at an endpoint, which ends up at the fused
  vertex, and one at the untouched vertex.

**Fixture.** The constellation has a leaf `[+g(X), X]` and a hub
`[−g(f(Y)), −g(Z)]`, where `g` is a colour and `f` a plain function symbol.
The diagram is the path leaf — hub — leaf: the left leaf's `+g(X)` is linked
to `−g(f(Y))`, and the right leaf's to `−g(Z)`. Its free rays are the two
leaves' `X`.

- **Actualisation** (`principal`): the free rays become `f(Y)` and `Z`
  (`actualisation_left`, `actualisation_right`).
- **First step**, at the left link, with the unifier `X ↦ f(Y)`
  (`unifierLeft`): the left free ray becomes `f(Y)` at the fused vertex, and
  the right one stays `X` at the untouched vertex (`firstStep_freeRay_left`,
  `firstStep_freeRay_right`).
- **Second step**, at the remaining link, with a unifier that sends one
  variable to another (`unifierRight`): it identifies the right leaf's `X` with
  the fused vertex's `Z`. No edges remain.
- **The run** (`run`) has two moves, one per edge. So
  `Reaches.actualisation_of_terminal` applies: one vertex remains, and its free
  rays are the actualisation up to equivalence along the composite free-port
  bijection (`run_reaches_actualisation`). Computed directly, they are `f(V)`
  and `W` for two distinct variables `V` and `W` (`terminal_freeRays`), as
  `f(Y)` and `Z` are.

- **The thesis's update** (thesis §49.33) cannot take the first step: the
  untouched right leaf has the `leaf` template, as the contracted left leaf does
  (`firstStep_templatesShared`). At the second step no other occurrence is left,
  so its premise `ContractedTemplatesUnshared` holds, and thesis §49.37 holds
  for it with the run's principal solutions before and after
  (`secondStep_thesisUpdate_actualisation`). The premise holds there only
  because no untouched occurrence remains.

The diagram's shape is that of `RepeatedOccurrenceFreeRays`. Its hub
`[−g(X), −g(Y)]` gives only unifiers that send variables to variables.
-/

namespace TranscendentalSyntax.SourceStellar.ContractionRun

/-- `g` (symbol 0) is a colour, and `f` (symbol 1) a plain function symbol;
both are unary. -/
private def σ : Signature where
  arity := fun f => if f ≤ 1 then 1 else 0
  colourable := fun f => f = 0

private def C : Bool → Nat → Prop := fun _ _ => True

/-- `+g(X)`. -/
private def posG : Term σ :=
  .app (.colour true 0 rfl) (fun _ => .var 0)

/-- `−g(f(Y))`. -/
private def negGf : Term σ :=
  .app (.colour false 0 rfl) (fun _ => .app (.plain 1) (fun _ => .var 0))

/-- `−g(Z)`. -/
private def negGZ : Term σ :=
  .app (.colour false 0 rfl) (fun _ => .var 1)

/-- The leaf `[+g(X), X]`, used at both ends of the path. -/
private def leaf : Star σ 2 :=
  fun j => if j.val = 0 then posG else .var 0

/-- The hub `[−g(f(Y)), −g(Z)]`. -/
private def hub : Star σ 2 :=
  fun j => if j.val = 0 then negGf else negGZ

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

private theorem dual0 : Dual C posG negGf := by
  refine ⟨Or.inl trivial, Or.inl trivial,
    (fun x => if x = 0 then .app (.plain 1) (fun _ => .var 1) else .var x), ?_⟩
  rfl

private theorem dual1 : Dual C posG negGZ := by
  refine ⟨Or.inl trivial, Or.inl trivial, (fun _ => .var 4), ?_⟩
  rfl

private def edge0 : DependencyEdge Φ C where
  source := 0
  target := 1
  left := l
  right := h0
  dual := by
    simpa [IndexedRay.value, l, h0, leaf, hub] using dual0

private def edge1 : DependencyEdge Φ C where
  source := 0
  target := 1
  left := l
  right := h1
  dual := by
    simpa [IndexedRay.value, l, h1, leaf, hub] using dual1

/-- The path: left leaf 0, hub 1, right leaf 2. Edge 0 links the left leaf
to the hub, and edge 1 the right leaf. -/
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

private def presented : PresentedDiagram Φ C where
  presentation := presentation
  connected := connected
  rayLinksSimple := simple

/-- The diagram: leaf — hub — leaf. -/
def δ : DiagramOver (quotientOfRaw Φ) C :=
  presentedDiagramOver presented

private theorem incidence_injective : δ.IncidencePortInjective := by
  intro ⟨e,side⟩ ⟨f,other⟩ h
  have edges (k : Fin δ.diagram.presentation.graph.edgeCount) :
      k = ⟨0, by decide⟩ ∨ k = ⟨1, by decide⟩ := by
    have b : k.val < 2 := k.isLt
    have hk : k.val = 0 ∨ k.val = 1 := by omega
    rcases hk with hk | hk
    · exact Or.inl (Fin.ext hk)
    · exact Or.inr (Fin.ext hk)
  rcases edges e with he | he <;> rcases edges f with hf | hf
  all_goals subst e; subst f
  all_goals cases side <;> cases other
  all_goals first
    | rfl
    | (exfalso; revert h; decide)

/-- The left leaf's free ray `X`. -/
def pLeft : RayPort δ.diagram.presentation.graph :=
  ⟨(0 : Fin 3), 1⟩

/-- The right leaf's free ray `X`. -/
def pRight : RayPort δ.diagram.presentation.graph :=
  ⟨(2 : Fin 3), 1⟩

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

/-! ## The actualisation -/

/-- `f(t)`, scoped. -/
private abbrev fS {ι : Type} (t : ScopedTerm σ ι) : ScopedTerm σ ι :=
  .app (.plain 1) (fun _ => t)

/-- The left link forces the left leaf's `X` to be `f(Y)`. -/
private theorem solves_left (η : Fin 3 → Nat → ScopedTerm σ (Fin 3))
    (hη : ScopedEquation.Satisfied η (δ.underlyingEquation (0 : Fin 2))) :
    η 0 0 = fS (η 1 0) := by
  change ScopedTerm.app (.plain 0) (fun _ => η 0 0) =
    ScopedTerm.app (.plain 0) (fun _ => fS (η 1 0)) at hη
  simp only [ScopedTerm.app.injEq] at hη
  exact congrFun (eq_of_heq hη.2) (0 : Fin 1)

/-- The right link forces the right leaf's `X` to be `Z`. -/
private theorem solves_right (η : Fin 3 → Nat → ScopedTerm σ (Fin 3))
    (hη : ScopedEquation.Satisfied η (δ.underlyingEquation (1 : Fin 2))) :
    η 2 0 = η 1 1 := by
  change ScopedTerm.app (.plain 0) (fun _ => η 2 0) =
    ScopedTerm.app (.plain 0) (fun _ => η 1 1) at hη
  simp only [ScopedTerm.app.injEq] at hη
  exact congrFun (eq_of_heq hη.2) (0 : Fin 1)

private def μ : Fin 3 → Nat → ScopedTerm σ (Fin 3) :=
  fun v x =>
    if v = (0 : Fin 3) ∧ x = 0 then fS (.var 1 0)
    else if v = (2 : Fin 3) ∧ x = 0 then .var 1 1
    else .var v x

/-- The principal solution: `X` of the left leaf goes to `f(Y)`, and `X` of
the right leaf to `Z`. -/
def principal : δ.PrincipalProblemSolution where
  substitution := μ
  solves := by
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
  principal := by
    intro η hη
    refine ⟨η, fun v x => ?_⟩
    by_cases h0 : v = (0 : Fin 3) ∧ x = 0
    · obtain ⟨rfl, rfl⟩ := h0
      exact solves_left η (hη (0 : Fin 2))
    · by_cases h2 : v = (2 : Fin 3) ∧ x = 0
      · obtain ⟨rfl, rfl⟩ := h2
        exact solves_right η (hη (1 : Fin 2))
      · change η v x = ScopedTerm.subst η (μ v x)
        have hμ : μ v x = ScopedTerm.var v x := by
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

theorem objectiveLinks : δ.ObjectiveLinks := by
  intro e
  have he : e = (0 : Fin 2) ∨ e = (1 : Fin 2) := by
    have hb : e.val < 2 := e.isLt
    have hs : e.val = 0 ∨ e.val = 1 := by omega
    rcases hs with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases he with h | h
  · subst e
    refine ⟨true, 0, (by rfl),
      (fun _ => .var 0), (fun _ => .app (.plain 1) (fun _ => .var 0)),
      rfl, rfl, fun _ => PlainTerm.var 0,
      fun _ => PlainTerm.app 1 _ (fun _ => PlainTerm.var 0), trivial, trivial⟩
  · subst e
    refine ⟨true, 0, (by rfl), (fun _ => .var 0), (fun _ => .var 1),
      rfl, rfl, fun _ => PlainTerm.var 0, fun _ => PlainTerm.var 1, trivial, trivial⟩

theorem inDomain : δ.ContractionDomain :=
  ⟨correct2022,
    δ.rayInjective_of_incidencePortInjective incidence_injective,
    objectiveLinks⟩

private def freeRayLeft : δ.FreeRayWitness where
  port := pLeft
  ray := { count := 2, star := leaf, found := by rfl, index := 1 }
  position_eq := rfl
  free := left_free

private def freeRayRight : δ.FreeRayWitness where
  port := pRight
  ray := { count := 2, star := leaf, found := by rfl, index := 1 }
  position_eq := rfl
  free := right_free

theorem freeRayTerm_left :
    δ.freeRayTerm ⟨pLeft, left_free⟩ = (.var (0 : Fin 3) 0 : ScopedTerm σ (Fin 3)) :=
  (δ.freeRayTerm_witness freeRayLeft).trans rfl

theorem freeRayTerm_right :
    δ.freeRayTerm ⟨pRight, right_free⟩ = (.var (2 : Fin 3) 0 : ScopedTerm σ (Fin 3)) :=
  (δ.freeRayTerm_witness freeRayRight).trans rfl

/-- The left free ray actualises to `f(Y)`. -/
theorem actualisation_left :
    principal.actualisation ⟨pLeft, left_free⟩ =
      (fS (.var (1 : Fin 3) 0) : ScopedTerm σ (Fin 3)) :=
  (principal.actualisation_witness freeRayLeft).trans rfl

/-- The right free ray actualises to `Z`. -/
theorem actualisation_right :
    principal.actualisation ⟨pRight, right_free⟩ =
      (.var (1 : Fin 3) 1 : ScopedTerm σ (Fin 3)) :=
  (principal.actualisation_witness freeRayRight).trans rfl

/-! ## The first step -/

private def unifierLeftSubstitution : Fin 3 → Nat → ScopedTerm σ (Fin 3) :=
  fun v x => if v = (0 : Fin 3) ∧ x = 0 then fS (.var 1 0) else .var v x

/-- The left link's principal unifier: `X` of the left leaf goes to `f(Y)`. -/
def unifierLeft : ScopedEquation.PrincipalUnifier (δ.underlyingEquation (0 : Fin 2)) where
  substitution := unifierLeftSubstitution
  solves := rfl
  principal := by
    intro η hη
    refine ⟨η, fun v x => ?_⟩
    by_cases h0 : v = (0 : Fin 3) ∧ x = 0
    · obtain ⟨rfl, rfl⟩ := h0
      exact solves_left η hη
    · change η v x = ScopedTerm.subst η (unifierLeftSubstitution v x)
      have hu : unifierLeftSubstitution v x = ScopedTerm.var v x := by
        unfold unifierLeftSubstitution
        split
        · rename_i hh
          exact False.elim (h0 hh)
        · rfl
      rw [hu]
      rfl

/-- The first step: the left link, with `unifierLeft`. -/
def firstStep : δ.ContractionStep := ⟨inDomain, (0 : Fin 2), unifierLeft⟩

/-- The right leaf, which the first step leaves untouched. -/
private def rightLeaf : {v : Fin δ.diagram.presentation.graph.vertexCount //
    v ≠ δ.diagram.presentation.graph.source (0 : Fin 2) ∧
    v ≠ δ.diagram.presentation.graph.target (0 : Fin 2)} :=
  ⟨(2 : Fin 3), fun h => absurd (congrArg Fin.val h) (by decide),
    fun h => absurd (congrArg Fin.val h) (by decide)⟩

/-- The right link, which the first step keeps. -/
private def rightLink : δ.diagram.presentation.graph.ContractedEdges (0 : Fin 2) :=
  ⟨(1 : Fin 2), fun h => absurd (congrArg Fin.val h) (by decide)⟩

private noncomputable abbrev indices₁ :=
  δ.diagram.presentation.graph.canonicalContractionFinIndex (0 : Fin 2)

/-- The diagram after the first step. -/
private noncomputable abbrev Δ := firstStep.target

/-- The fused vertex after the first step. -/
private noncomputable abbrev root₁ : Fin Δ.diagram.presentation.graph.vertexCount :=
  indices₁.vertex.backward (.inr ())

/-- The right leaf after the first step. -/
private noncomputable abbrev leaf₁ : Fin Δ.diagram.presentation.graph.vertexCount :=
  indices₁.vertex.backward (.inl rightLeaf)

/-- **After the first step, the left free ray is `f(Y)`**, at the fused vertex:
the selected unifier has specialised it. -/
theorem firstStep_freeRay_left :
    Δ.freeRayTerm (firstStep.freePortBijection.forward ⟨pLeft, left_free⟩) =
      fS (.var root₁ 1) := by
  refine (δ.contractEdgeForward_freeRayTerm inDomain.rayInjective inDomain.objectiveLinks
    inDomain.correct (0 : Fin 2) unifierLeft ⟨pLeft, left_free⟩).symm.trans ?_
  rw [freeRayTerm_left]
  exact δ.contractEdgeForward_fromTerm_fused (0 : Fin 2) unifierLeft (0 : Fin 3)
    (Or.inl rfl) (.var 0)

/-- **After the first step, the right free ray is still `X`**, at the untouched
vertex. -/
theorem firstStep_freeRay_right :
    Δ.freeRayTerm (firstStep.freePortBijection.forward ⟨pRight, right_free⟩) =
      .var leaf₁ 0 := by
  refine (δ.contractEdgeForward_freeRayTerm inDomain.rayInjective inDomain.objectiveLinks
    inDomain.correct (0 : Fin 2) unifierLeft ⟨pRight, right_free⟩).symm.trans ?_
  rw [freeRayTerm_right]
  exact δ.contractEdgeForward_fromTerm_untouched (0 : Fin 2) unifierLeft rightLeaf (.var 0)

/-! ## The second step -/

/-- The remaining link, after the first step. -/
private noncomputable abbrev e₁ : Fin Δ.diagram.presentation.graph.edgeCount :=
  indices₁.edge.backward rightLink

private theorem edge_forward (e : Fin Δ.diagram.presentation.graph.edgeCount) :
    (indices₁.edge.forward e).val = (1 : Fin 2) := by
  have hne := (indices₁.edge.forward e).property
  have hb := (indices₁.edge.forward e).val.isLt
  have h0 : (indices₁.edge.forward e).val.val ≠ 0 := fun h => hne (Fin.ext h)
  apply Fin.ext
  change (indices₁.edge.forward e).val.val = 1
  change (indices₁.edge.forward e).val.val < 2 at hb
  omega

/-- After the first step, every equation is `g(X) = g(Z)`, with `X` at the
right leaf and `Z` at the fused vertex, where its name is now `4`. -/
private theorem equation_after (e : Fin Δ.diagram.presentation.graph.edgeCount) :
    (Δ.underlyingEquation e).lhs = .app (.plain 0) (fun _ => .var leaf₁ 0) ∧
    (Δ.underlyingEquation e).rhs = .app (.plain 0) (fun _ => .var root₁ 4) := by
  obtain ⟨hl, hr⟩ := δ.contractEdgeForward_underlyingEquation inDomain.rayInjective
    inDomain.objectiveLinks inDomain.correct (0 : Fin 2) unifierLeft e
  rw [edge_forward e] at hl hr
  refine ⟨hl.symm.trans ?_, hr.symm.trans ?_⟩
  · exact δ.contractEdgeForward_fromTerm_untouched (0 : Fin 2) unifierLeft rightLeaf
      (.app (.plain 0) (fun _ => .var 0))
  · exact δ.contractEdgeForward_fromTerm_fused (0 : Fin 2) unifierLeft (1 : Fin 3)
      (Or.inr rfl) (.app (.plain 0) (fun _ => .var 1))

private noncomputable def unifierRightSubstitution :
    Fin Δ.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin Δ.diagram.presentation.graph.vertexCount) :=
  fun w x => if x = 0 ∧ w = leaf₁ then .var root₁ 4 else .var w x

private theorem unifierRight_leaf : unifierRightSubstitution leaf₁ 0 = .var root₁ 4 := by
  unfold unifierRightSubstitution
  exact ite_eq_left ⟨rfl, rfl⟩

private theorem unifierRight_other {w : Fin Δ.diagram.presentation.graph.vertexCount}
    {x : Nat} (h : ¬(x = 0 ∧ w = leaf₁)) : unifierRightSubstitution w x = .var w x := by
  unfold unifierRightSubstitution
  exact ite_eq_right h

/-- The remaining link's principal unifier. It sends a variable to a variable,
but it is not a renaming: it identifies the right leaf's `X` with the fused
vertex's `Z`, which it leaves fixed. -/
noncomputable def unifierRight : ScopedEquation.PrincipalUnifier (Δ.underlyingEquation e₁) where
  substitution := unifierRightSubstitution
  solves := by
    unfold ScopedEquation.Satisfied
    rw [(equation_after e₁).1, (equation_after e₁).2]
    change ScopedTerm.app (.plain 0) (fun _ => unifierRightSubstitution leaf₁ 0) =
      ScopedTerm.app (.plain 0) (fun _ => unifierRightSubstitution root₁ 4)
    rw [unifierRight_leaf, unifierRight_other (fun h => absurd h.1 (by decide))]
  principal := by
    intro η hη
    refine ⟨η, fun w x => ?_⟩
    by_cases h : x = 0 ∧ w = leaf₁
    · obtain ⟨rfl, rfl⟩ := h
      change η leaf₁ 0 = ScopedTerm.subst η (unifierRightSubstitution leaf₁ 0)
      rw [unifierRight_leaf]
      unfold ScopedEquation.Satisfied at hη
      rw [(equation_after e₁).1, (equation_after e₁).2] at hη
      change ScopedTerm.app (.plain 0) (fun _ => η leaf₁ 0) =
        ScopedTerm.app (.plain 0) (fun _ => η root₁ 4) at hη
      simp only [ScopedTerm.app.injEq] at hη
      exact congrFun (eq_of_heq hη.2) (0 : Fin 1)
    · change η w x = ScopedTerm.subst η (unifierRightSubstitution w x)
      rw [unifierRight_other h]
      rfl

/-- The principal solution after the first step: `unifierRight`, since one
equation remains. -/
noncomputable def principalAfterFirst : Δ.PrincipalProblemSolution where
  substitution := unifierRightSubstitution
  solves := fun e => by
    have h := unifierRight.solves
    unfold ScopedEquation.Satisfied at h ⊢
    rw [(equation_after e₁).1, (equation_after e₁).2] at h
    rw [(equation_after e).1, (equation_after e).2]
    exact h
  principal := fun η hη => unifierRight.principal η (hη e₁)

/-- The second step: the remaining link, with `unifierRight`. -/
noncomputable def secondStep : Δ.ContractionStep :=
  ⟨firstStep.target_inDomain, e₁, unifierRight⟩

private theorem edgeCount_after : Δ.diagram.presentation.graph.edgeCount = 1 :=
  firstStep.target_edgeCount

theorem terminal_edgeCount : secondStep.target.diagram.presentation.graph.edgeCount = 0 := by
  have h := secondStep.target_edgeCount
  rw [edgeCount_after] at h
  exact h

/-! ## The run -/

/-- The diagram as a stage, with its principal solution. -/
noncomputable def stage : ContractionStage σ C := ⟨_, δ, inDomain, principal⟩

noncomputable def firstMove : stage.Move := ⟨firstStep, principalAfterFirst⟩

noncomputable def secondMove : firstMove.target.Move :=
  ⟨secondStep, DiagramOver.PrincipalProblemSolution.ofNoEdges _ terminal_edgeCount⟩

/-- **The run**: two moves, one per edge. -/
theorem run : stage.Reaches secondMove.target
    (firstMove.freePortBijection.trans (secondMove.freePortBijection.trans (IndexBijection.identity _))) 2 :=
  .cons firstMove (.cons secondMove (.refl _))

/-- **The run reaches the actualisation**: it has one move per edge, one vertex
remains, and its free rays are the actualisation up to equivalence along the
composite free-port bijection (`Reaches.actualisation_of_terminal`). -/
theorem run_reaches_actualisation :
    2 = stage.edgeCount ∧
      secondMove.target.diagram.diagram.presentation.graph.vertexCount = 1 ∧
      OutputEquivalentAlong
        (firstMove.freePortBijection.trans (secondMove.freePortBijection.trans (IndexBijection.identity _)))
        principal.actualisation secondMove.target.diagram.freeRayTerm :=
  run.actualisation_of_terminal terminal_edgeCount

/-- The fused vertex after the second step. -/
private noncomputable abbrev root₂ : Fin secondStep.target.diagram.presentation.graph.vertexCount :=
  (Δ.diagram.presentation.graph.canonicalContractionFinIndex e₁).vertex.backward (.inr ())

private theorem ends_after :
    Δ.diagram.presentation.graph.source e₁ = leaf₁ ∧
      Δ.diagram.presentation.graph.target e₁ = root₁ := by
  exact ⟨(indices₁.source_eq rightLink).trans (congrArg indices₁.vertex.backward
      (δ.diagram.presentation.graph.contractVertex_untouched (0 : Fin 2) rightLeaf)),
    (indices₁.target_eq rightLink).trans (congrArg indices₁.vertex.backward
      (δ.diagram.presentation.graph.contractVertex_target (0 : Fin 2)))⟩

/-- **The final free rays, computed directly**: `f(V)` and `W` for distinct
variables `V` and `W` at the remaining vertex, as the actualisation's `f(Y)`
and `Z`. -/
theorem terminal_freeRays :
    ∃ a b : Nat, a ≠ b ∧
      secondMove.target.diagram.freeRayTerm
          (secondMove.freePortBijection.forward (firstMove.freePortBijection.forward ⟨pLeft, left_free⟩)) =
        fS (.var root₂ a) ∧
      secondMove.target.diagram.freeRayTerm
          (secondMove.freePortBijection.forward (firstMove.freePortBijection.forward ⟨pRight, right_free⟩)) =
        .var root₂ b := by
  let code := ScopeCode.forFin Δ.diagram.presentation.graph.vertexCount
  refine ⟨code.encode root₁ 1, code.encode root₁ 4,
    fun h => absurd (code.injective h).2 (by decide), ?_, ?_⟩
  · refine (Δ.contractEdgeForward_freeRayTerm firstStep.target_inDomain.rayInjective
      firstStep.target_inDomain.objectiveLinks firstStep.target_inDomain.correct e₁ unifierRight
      (firstStep.freePortBijection.forward ⟨pLeft, left_free⟩)).symm.trans ?_
    rw [firstStep_freeRay_left]
    have h := Δ.contractEdgeForward_fromTerm_fused e₁ unifierRight root₁
      (Or.inr ends_after.2.symm) (.var 1)
    change ScopedTerm.substAcross (Δ.contractEdgeForward e₁ unifierRight) (.var root₁ 1) =
      ScopedTerm.fromTerm _ ((unifierRightSubstitution root₁ 1).toSource code) at h
    rw [unifierRight_other (fun h => absurd h.1 (by decide))] at h
    change ScopedTerm.app (.plain 1) (fun _ => ScopedTerm.substAcross
      (Δ.contractEdgeForward e₁ unifierRight) (.var root₁ 1)) = _
    rw [h]
    rfl
  · refine (Δ.contractEdgeForward_freeRayTerm firstStep.target_inDomain.rayInjective
      firstStep.target_inDomain.objectiveLinks firstStep.target_inDomain.correct e₁ unifierRight
      (firstStep.freePortBijection.forward ⟨pRight, right_free⟩)).symm.trans ?_
    rw [firstStep_freeRay_right]
    refine (Δ.contractEdgeForward_fromTerm_fused e₁ unifierRight leaf₁
      (Or.inl ends_after.1.symm) (.var 0)).trans ?_
    change ScopedTerm.fromTerm _ ((unifierRightSubstitution leaf₁ 0).toSource code) = _
    rw [unifierRight_leaf]
    rfl

/-! ## The thesis's update -/

/-- **The thesis's update cannot take the first step**: the untouched right
leaf has the `leaf` template, as the contracted left leaf does. -/
theorem firstStep_templatesShared : ¬ δ.ContractedTemplatesUnshared (0 : Fin 2) :=
  fun h => (h rightLeaf.val rightLeaf.property.1 rightLeaf.property.2).1 rfl

/-- A scoped term read off a source term has its variables in one scope. -/
private theorem fromTerm_hasVar {v w : Fin Δ.diagram.presentation.graph.vertexCount} {x : Nat} :
    ∀ t : Term σ, (ScopedTerm.fromTerm v t).HasVar w x → w = v
  | .var _, h => h.1.symm
  | .app _ args, ⟨i, h⟩ => fromTerm_hasVar (args i) h

/-- After the first step, the remaining link runs from the right leaf to the
fused vertex. -/
private theorem ends_e₁ : Δ.diagram.presentation.graph.source e₁ = leaf₁ ∧
    Δ.diagram.presentation.graph.target e₁ = root₁ := by
  have hl : (Δ.underlyingEquation e₁).lhs.HasVar leaf₁ 0 := by
    rw [(equation_after e₁).1]
    exact ⟨⟨0, by decide⟩, rfl, rfl⟩
  have hr : (Δ.underlyingEquation e₁).rhs.HasVar root₁ 4 := by
    rw [(equation_after e₁).2]
    exact ⟨⟨0, by decide⟩, rfl, rfl⟩
  exact ⟨(fromTerm_hasVar _ hl).symm, (fromTerm_hasVar _ hr).symm⟩

/-- After the first step, only the fused vertex and the right leaf remain. -/
private theorem vertices_after (w : Fin Δ.diagram.presentation.graph.vertexCount) :
    w = root₁ ∨ w = leaf₁ := by
  have hw := indices₁.vertex.leftInv w
  cases h : indices₁.vertex.forward w with
  | inr u =>
      left
      rw [h] at hw
      exact hw.symm
  | inl v =>
      right
      have hv : v = rightLeaf := by
        obtain ⟨v, h0, h1⟩ := v
        apply Subtype.ext
        have hlt := v.isLt
        have hv0 : v.val ≠ 0 := fun hz => h0 (Fin.ext hz)
        have hv1 : v.val ≠ 1 := fun hz => h1 (Fin.ext hz)
        change v = (2 : Fin 3)
        apply Fin.ext
        change v.val < 3 at hlt
        change v.val = 2
        omega
      rw [h, hv] at hw
      exact hw.symm

/-- At the second step no other occurrence is left, so none shares a
contracted template. -/
private theorem unshared : Δ.ContractedTemplatesUnshared e₁ := by
  intro v hs ht
  rcases vertices_after v with rfl | rfl
  · exact absurd ends_e₁.2.symm ht
  · exact absurd ends_e₁.1.symm hs

/-- Index 3 is unused after the first step. The second step is not at a
self-loop, so the thesis's update puts the fused star there. -/
private theorem fresh : Δ.raw 3 = none := rfl

/-- **Thesis §49.37 on the thesis's own update, at the second step**
(`thesisContractEdge_actualisation_instances`): the thesis's update applies
there, and with the principal solutions before and after the step, its
actualisation is the one before it, up to mutual instances along the free-port
bijection. -/
theorem secondStep_thesisUpdate_actualisation :
    OutputEquivalentAlong
      (Δ.thesisContractEdgeFreePortBijection secondStep.inDomain.rayInjective
        secondStep.inDomain.objectiveLinks secondStep.inDomain.correct e₁ unifierRight (fun _ => fresh)
        unshared)
      principalAfterFirst.actualisation
      (DiagramOver.PrincipalProblemSolution.ofNoEdges
        (Δ.thesisContractEdge secondStep.inDomain.rayInjective secondStep.inDomain.objectiveLinks
          secondStep.inDomain.correct e₁ unifierRight (fun _ => fresh) unshared)
        terminal_edgeCount).actualisation :=
  Δ.thesisContractEdge_actualisation_instances _ _ _ e₁ unifierRight (fun _ => fresh) unshared
    principalAfterFirst _

end TranscendentalSyntax.SourceStellar.ContractionRun
