import TranscendentalSyntax.EquationReduction
import TranscendentalSyntax.FreeRays

/-!
# Principal-solution actualisation of a source diagram

Eng–Seiller (2022), Definition 2.23. Actualisation takes the
*free ray occurrences* of a correct diagram and applies a principal
solution of its entire occurrence-scoped underlying equation problem.
The free rays are indexed per occurrence and ray position, as in ES2020
Def 25; ES2022 indexes them by star template (Notation 2.18; see `FreeRays`).

This module constructs a **witnessed** residual family:
- every residual has an actual diagram-vertex/ray-position identity;
- ray contents retain internal colours (equations alone erase colours);
- the witness of a principal solution is **explicit**, not selected
  through the mere fact that some solution exists;
- no executable unifier is imported.

The sources' `solution(P)` presupposes a principal solution, while
`equationsSolvable` only asserts that some solution exists, so defining
actualisation from it by `Classical.choose` would be unjustified. The
principal solution is therefore an input here. What depends on it is proved
in later modules:
- **Independence of the principal solution.** Two principal solutions give
  actualisations that are mutual instances (`actualisations_mutual_instances`,
  below), hence variants (`OutputEquivalent.variant`, in `Execution`).
  A principal solution and its transport along a diagram isomorphism give
  equivalent actualisations
  (`DiagramOverIsomorphism.actualisation_outputEquivalent`, in `Execution`),
  so every presentation of a ray-injective correct saturated class gives a variant output,
  and the same star up to α-equivalence and reindexing
  (`RayInjectiveCorrectSaturatedDiagram.Presentation.output_variant`,
  `RayInjectiveCorrectSaturatedDiagram.Presentation.outputStar_eq`).
- **Existence.** A correct diagram has a principal solution when single
  equations have principal unifiers
  (`DiagramOver.principalProblemSolution_exists_of_singleMGU`, in
  `FinitePrincipalMGUExistence`). The bridge proves this for every signature
  (`DiagramOver.principalProblemSolution_exists_certified`, in
  `BinaryUnifierCorrespondence`).
- **Contraction** (ES2022's fusion, Def 2.22, nondeleting). On ray-injective,
  objective, correct diagrams, a step preserves the actualisation
  (`DiagramOver.contractEdge_actualisation_instances`, in
  `ContractionActualisation`), and every sequence of steps that removes every
  edge reaches it, up to equivalence along the free-port bijection
  (`ContractionStage.Reaches.actualisation_of_terminal`, in
  `ContractionSequence`).
-/

namespace TranscendentalSyntax.SourceStellar

/-- The identity substitution on occurrence-scoped variables. -/
def ScopedTerm.identitySubst {σ : Signature} {ι : Type} :
    ι → Nat → ScopedTerm σ ι :=
  fun v x => .var v x

theorem ScopedTerm.subst_identity {σ : Signature} {ι : Type}
    (t : ScopedTerm σ ι) :
    ScopedTerm.subst ScopedTerm.identitySubst t = t := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.subst ScopedTerm.identitySubst (args i)) =
        ScopedTerm.app head args
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- A *principal* solution of the diagram's complete equation problem:
every other solution factors through its substitution. This stronger
predicate must not be confused with merely having some solution. -/
structure DiagramOver.PrincipalProblemSolution
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A) where
  substitution :
    Fin δ.diagram.presentation.graph.vertexCount →
      Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount)
  solves : ∀ e, ScopedEquation.Satisfied substitution
    (δ.underlyingEquation e)
  principal : ∀ η :
      Fin δ.diagram.presentation.graph.vertexCount →
        Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount),
    (∀ e, ScopedEquation.Satisfied η (δ.underlyingEquation e)) →
    ∃ μ :
        Fin δ.diagram.presentation.graph.vertexCount →
          Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount),
      ∀ v x, η v x = ScopedTerm.subst μ (substitution v x)

/-- An occurrence-indexed residual ray with its raw presentation
witness and a proof that no diagram edge consumes it. The index is
the *diagram vertex*, not merely the original source-star index. -/
structure DiagramOver.FreeRayWitness
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A) where
  port : RayPort δ.diagram.presentation.graph
  ray : IndexedRay δ.raw
    (δ.diagram.presentation.map.vertex port.vertex)
  position_eq : ray.index.val = port.position
  free : FreePort δ port

/-- The fully coloured source ray, renamed into the scope of this
particular diagram-vertex occurrence. -/
def DiagramOver.FreeRayWitness.scopedTerm
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    (r : δ.FreeRayWitness) :
    ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount) :=
  ScopedTerm.fromTerm r.port.vertex r.ray.value

/-- Witness-indexed big-step actualisation: retain *exactly* the
free ray occurrences and apply the principal whole-problem
substitution. No arbitrary orientation or erased colour is used. -/
def DiagramOver.PrincipalProblemSolution.actualiseAt
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution) (r : δ.FreeRayWitness) :
    ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount) :=
  ScopedTerm.subst u.substitution r.scopedTerm

/-- Every mathematical solution specialises the principal
actualisation by one **common** substitution across *all* free rays.
This is the key universal property of the witnessed residual family. -/
theorem DiagramOver.PrincipalProblemSolution.actualise_factor
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution)
    (η : Fin δ.diagram.presentation.graph.vertexCount →
       Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (hη : ∀ e, ScopedEquation.Satisfied η (δ.underlyingEquation e)) :
    ∃ μ : Fin δ.diagram.presentation.graph.vertexCount →
       Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount),
      ∀ r : δ.FreeRayWitness,
        ScopedTerm.subst μ (u.actualiseAt r) =
          ScopedTerm.subst η r.scopedTerm := by
  obtain ⟨μ, hμ⟩ := u.principal η hη
  refine ⟨μ, ?_⟩
  intro r
  unfold DiagramOver.PrincipalProblemSolution.actualiseAt
  rw [ScopedTerm.subst_comp]
  have hf :
      (fun v x => ScopedTerm.subst μ (u.substitution v x)) = η := by
    funext v x
    exact (hμ v x).symm
  rw [hf]

/-- With no edges to unify, the identity substitution is principal.
This validates the no-link base case of actualisation without a
choice of algorithm or any additional finite-model assumptions. -/
def DiagramOver.PrincipalProblemSolution.ofNoEdges
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A)
    (hzero : δ.diagram.presentation.graph.edgeCount = 0) :
    δ.PrincipalProblemSolution where
  substitution := ScopedTerm.identitySubst
  solves := by
    intro e
    have h : e.val < 0 := by simpa [hzero] using e.isLt
    omega
  principal := by
    intro η _
    refine ⟨η, ?_⟩
    intro v x
    rfl

/-- No-edge diagrams simply reproduce their free ray terms, tagged
by their individual vertex-occurrence scopes. -/
theorem DiagramOver.PrincipalProblemSolution.ofNoEdges_actualise
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A)
    (hzero : δ.diagram.presentation.graph.edgeCount = 0)
    (r : δ.FreeRayWitness) :
    (DiagramOver.PrincipalProblemSolution.ofNoEdges δ hzero).actualiseAt r =
      r.scopedTerm := by
  exact ScopedTerm.subst_identity r.scopedTerm


/-- Every available quotient-level port corresponds to a *real* indexed
ray at the same position in the chosen raw star presentation. This
step is essential before actualisation can be indexed by exactly the
source's `free(δ)` rather than an auxiliary list of ray witnesses. -/
theorem DiagramOver.rawRayAtAvailablePort
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A)
    (p : RayPort δ.diagram.presentation.graph)
    (hp : PortAvailable δ p) :
    ∃ r : IndexedRay δ.raw
        (δ.diagram.presentation.map.vertex p.vertex),
      r.index.val = p.position := by
  let i := δ.diagram.presentation.map.vertex p.vertex
  obtain ⟨s, hs, hlt⟩ := hp
  have hc : quotientOfRaw δ.raw i = some s := by
    rw [δ.identifies]
    exact hs
  have hq : (δ.raw i).map alphaClassOfRaw = some s := by
    simpa only [quotientOfRaw] using hc
  cases hraw : δ.raw i with
  | none =>
      simp [hraw] at hq
  | some raw =>
      obtain ⟨n, star⟩ := raw
      have hs' : alphaClassOfRaw (⟨n, star⟩ : RawStar σ) = s := by
        exact Option.some.inj (by simpa [hraw] using hq)
      have hn : n = s.1 := congrArg Sigma.fst hs'
      have hp' : p.position < n := by
        rw [hn]
        exact hlt
      refine ⟨{
        count := n
        star := star
        found := hraw
        index := ⟨p.position, hp'⟩
      }, rfl⟩

/-- The ray term selected by a port is independent of the lookup
witness. It is fixed by the raw source star and positional index. -/
theorem DiagramOver.rawRayValue_unique
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A)
    (p : RayPort δ.diagram.presentation.graph)
    (r s : IndexedRay δ.raw
      (δ.diagram.presentation.map.vertex p.vertex))
    (hr : r.index.val = p.position)
    (hs : s.index.val = p.position) :
    r.value = s.value :=
  IndexedRay.value_eq_of_position r s (hr.trans hs.symm)

/-- Source actualisation's intended index family: precisely the
quotient-level free ray ports. The selected *raw ray* is obtained from
the representative but shown unique above; no unifier is chosen here. -/
noncomputable def DiagramOver.freeRayTerm
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount) := by
  classical
  let r := Classical.choose (δ.rawRayAtAvailablePort p.val p.property.1)
  exact ScopedTerm.fromTerm p.val.vertex r.value

theorem DiagramOver.freeRayTerm_witness
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    (r : δ.FreeRayWitness) :
    δ.freeRayTerm ⟨r.port, r.free⟩ = r.scopedTerm := by
  classical
  unfold DiagramOver.freeRayTerm
  change ScopedTerm.fromTerm r.port.vertex
    (Classical.choose (δ.rawRayAtAvailablePort r.port r.free.1)).value =
    ScopedTerm.fromTerm r.port.vertex r.ray.value
  apply congrArg (ScopedTerm.fromTerm r.port.vertex)
  exact δ.rawRayValue_unique r.port
    (Classical.choose (δ.rawRayAtAvailablePort r.port r.free.1))
    r.ray
    (Classical.choose_spec (δ.rawRayAtAvailablePort r.port r.free.1))
    r.position_eq

/-- Actualisation as an indexed family over **exactly free(δ)**,
evaluating the source's full coloured ray (not its erased equation).
The principal solution remains explicit and evidence-bearing. -/
noncomputable def DiagramOver.PrincipalProblemSolution.actualisation
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution) :
    {p : RayPort δ.diagram.presentation.graph // FreePort δ p} →
      ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount) :=
  fun p => ScopedTerm.subst u.substitution (δ.freeRayTerm p)

/-- Any free-ray lookup certificate evaluates to the same ray as the
canonical index-family representation. -/
theorem DiagramOver.PrincipalProblemSolution.actualisation_witness
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution) (r : δ.FreeRayWitness) :
    u.actualisation ⟨r.port, r.free⟩ = u.actualiseAt r := by
  unfold DiagramOver.PrincipalProblemSolution.actualisation
    DiagramOver.PrincipalProblemSolution.actualiseAt
  rw [DiagramOver.freeRayTerm_witness]

/-- The residual family is principal as a *single coherent family*:
all solutions of P(δ) specialise every residual ray using one and
the same further substitution. -/
theorem DiagramOver.PrincipalProblemSolution.actualisation_factor
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution)
    (η : Fin δ.diagram.presentation.graph.vertexCount →
       Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount))
    (hη : ∀ e, ScopedEquation.Satisfied η (δ.underlyingEquation e)) :
    ∃ μ : Fin δ.diagram.presentation.graph.vertexCount →
       Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount),
      ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
        ScopedTerm.subst μ (u.actualisation p) =
          ScopedTerm.subst η (δ.freeRayTerm p) := by
  obtain ⟨μ, hμ⟩ := u.principal η hη
  refine ⟨μ, ?_⟩
  intro p
  unfold DiagramOver.PrincipalProblemSolution.actualisation
  rw [ScopedTerm.subst_comp]
  have hf :
      (fun v x => ScopedTerm.subst μ (u.substitution v x)) = η := by
    funext v x
    exact (hμ v x).symm
  rw [hf]

/-- A principal solution also factors every solution valued in another
finite scope (`ScopedEquation.PrincipalFamilySolution.factor_substAcross`). -/
theorem DiagramOver.PrincipalProblemSolution.factor_substAcross
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    (u : δ.PrincipalProblemSolution)
    (root : Fin δ.diagram.presentation.graph.vertexCount) {n : Nat}
    (ζ : Fin δ.diagram.presentation.graph.vertexCount → Nat →
      ScopedTerm σ (Fin n))
    (hζ : ∀ e, ScopedTerm.substAcross ζ (δ.underlyingEquation e).lhs =
      ScopedTerm.substAcross ζ (δ.underlyingEquation e).rhs) :
    ∃ ρ : Fin δ.diagram.presentation.graph.vertexCount → Nat →
        ScopedTerm σ (Fin n),
      ∀ v x, ζ v x = ScopedTerm.substAcross ρ (u.substitution v x) :=
  ScopedEquation.PrincipalFamilySolution.factor_substAcross
    ⟨u.substitution, u.solves, u.principal⟩ root ζ hζ

/-- The zero-edge actualisation is the unchanged occurrence-scoped
free-ray family. No principal-unifier algorithm is involved. -/
theorem DiagramOver.PrincipalProblemSolution.ofNoEdges_actualisation
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A)
    (hzero : δ.diagram.presentation.graph.edgeCount = 0)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    (DiagramOver.PrincipalProblemSolution.ofNoEdges δ hzero).actualisation p =
      δ.freeRayTerm p := by
  unfold DiagramOver.PrincipalProblemSolution.actualisation
  exact ScopedTerm.subst_identity (δ.freeRayTerm p)



/-- Two principal solutions need not produce literally equal
presentations of their residual stars, but each residual family is
a uniform substitution instance of the other. This is the precise
witness-relative statement available *before* quotienting residual
stars by a justified notion of output equivalence. -/
theorem DiagramOver.PrincipalProblemSolution.actualisations_mutual_instances
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
    (u v : δ.PrincipalProblemSolution) :
    (∃ μ : Fin δ.diagram.presentation.graph.vertexCount →
        Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount),
      ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
        ScopedTerm.subst μ (u.actualisation p) = v.actualisation p) ∧
    (∃ μ : Fin δ.diagram.presentation.graph.vertexCount →
        Nat → ScopedTerm σ (Fin δ.diagram.presentation.graph.vertexCount),
      ∀ p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
        ScopedTerm.subst μ (v.actualisation p) = u.actualisation p) := by
  constructor
  · exact u.actualisation_factor v.substitution v.solves
  · exact v.actualisation_factor u.substitution u.solves

/-- In a closed diagram there is no free-ray output index. This
remains true in the permissive 2022 theory, where a closed diagram
can nonetheless be correct (unlike under the 2020 criterion). -/
theorem DiagramOver.no_actualisation_index_of_closed
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop} (δ : DiagramOver Ψ A)
    (hc : DiagramClosed δ) :
    ∀ _p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p},
      False := by
  intro p
  exact hc ⟨p.val, p.property⟩


/-- If the equation remaining after a selected fusion step has a
principal solution, composing it with the selected edge's principal
unifier gives a principal solution of the *original diagram problem*.
This only composes the mathematical equation problems; it does not
postulate the existence of a fused source diagram. -/
def DiagramOver.PrincipalProblemSolution.afterEquationFusion
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u)) :
    δ.PrincipalProblemSolution := by
  let w := ScopedEquation.PrincipalFamilySolution.afterFusion
    (fun e => δ.underlyingEquation e) e₀ u r
  exact {
    substitution := w.substitution
    solves := w.solves
    principal := w.principal
  }

/-- The original diagram's *fully coloured free-ray* actualisation
computed from the composed principal solution agrees pointwise with
substituting the selected edge MGU first, then the principal residual
equation solution. This is a verified fragment of the small-step versus
big-step correspondence; no graph contraction or equality of residual
stars is asserted. -/
theorem DiagramOver.PrincipalProblemSolution.afterEquationFusion_actualisation
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (e₀ : Fin δ.diagram.presentation.graph.edgeCount)
    (u : ScopedEquation.PrincipalUnifier (δ.underlyingEquation e₀))
    (r : ScopedEquation.PrincipalFamilySolution
      (ScopedEquation.fusionRemainder
        (fun e => δ.underlyingEquation e) e₀ u))
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    (DiagramOver.PrincipalProblemSolution.afterEquationFusion
        δ e₀ u r).actualisation p =
      ScopedTerm.subst r.substitution
        (ScopedTerm.subst u.substitution (δ.freeRayTerm p)) := by
  change ScopedTerm.subst
    (fun v x => ScopedTerm.subst r.substitution (u.substitution v x))
      (δ.freeRayTerm p) =
    ScopedTerm.subst r.substitution
      (ScopedTerm.subst u.substitution (δ.freeRayTerm p))
  exact (ScopedTerm.subst_comp u.substitution r.substitution
    (δ.freeRayTerm p)).symm

end TranscendentalSyntax.SourceStellar
