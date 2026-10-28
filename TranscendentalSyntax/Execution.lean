import TranscendentalSyntax.ActualisationInvariance
import TranscendentalSyntax.ConstellationIdentity
import TranscendentalSyntax.FinitePrincipalMGUExistence
import TranscendentalSyntax.RayInjectiveSaturation

/-!
# Execution

The execution of a constellation (ES2022 Notation 2.26 and Def 2.27,
thesis §§49.41–49.42): its correct saturated diagrams, each actualised.
It is defined on a restricted domain, ray-injective diagrams, and the names
say so (`RayInjectiveCorrectSaturatedDiagram`): it is not the whole of ES2022's
`Ex`, whose Def 2.16 admits diagrams in which one ray carries several links.
Here the execution (`rayInjectiveExecution`) is the family indexed by these
classes whose entry at a class is the output of any of its presentations, as a
star up to α-equivalence and reindexing. A presentation can be chosen
(`RayInjectiveCorrectSaturatedDiagram.chosenPresentation`), but the chosen one
is a means of construction, not the execution.

Source scope:
- **Domain.** Diagrams are ray-injective (ES2020 Def 18, thesis §49.16),
  and saturation is maximality among ray-injective diagrams. ES2022's own
  reasoning assumes this: in Example 3.10(3) the ray `−c(X)` "leads to the
  formation of two diagrams", and in the proof of Lemma 3.11 rays "must be
  uniquely connected". With the ray ports of ES2022 Def 2.16 read per
  occurrence, saturation degenerates (`not_structurallySaturated_of_edge`).
- **Correctness** is ES2022's, so closed diagrams count. ES2020 Def 25
  excludes them; thesis §52.4 keeps the empty star they actualise to.
- **Indexing.** The execution is indexed by diagram classes, not by
  construction schedules or by output values, so two classes with the same
  output count twice. Thesis §52.3 prints
  `AEx([X, +c(X)] + [−c(X)] + [−c(X)]) = [X] + [X]` for this reason,
  although ES2022 Def 2.27 and thesis §49.42 write a set.
- **Outputs.** The output of a class is the actualisation of a
  representative under a principal solution (ES2022 Def 2.23), indexed by
  the representative's free ports. Every representative and
  every principal solution of a class give variant outputs
  (`RayInjectiveCorrectSaturatedDiagram.Presentation.output_variant`): one
  renaming of the variables that occur, injective and shared by every free ray,
  and a bijection of free ports (`OutputVariant`). This is the form α-equivalence
  with reindexing takes on scoped output families. The proof goes through
  mutual instances (`OutputEquivalent`), which are variants
  (`OutputEquivalent.variant`).
- **Stars.** Reified into `RawStar`s, output variants are exactly the stars
  equal up to α-equivalence and reindexing
  (`outputVariant_iff_outputRawStar_variant`), and equal in `AlphaStar` once
  their free ports are ordered compatibly (`outputVariant_iff_alphaStar`).
  ES2022 Def 2.3 and thesis §48.10 index a star by an arbitrary finite set (the
  thesis writes it as an unordered sequence), and ⇓δ is indexed by free(δ), so
  the execution's entries are stars up to both (`UnorderedAlphaStar`). A closed
  class's entry is the empty star (`rayInjectiveExecution_ofClosed`). Two classes,
  over any constellations, have the same entry when presentations of them have
  equivalent outputs (`rayInjectiveExecution_eq_of_outputEquivalent`).
- **Existence.** A class has a presentation when single equations have
  principal unifiers (`ScopedEquation.SingleEquationMGUExists`), which the
  bridge `BinaryUnifierCorrespondence` proves for every signature.

Not here: concealing and noise filtering (ES2022 Defs 2.28–2.29), and the
execution as a constellation, which ES2022 Lemma 3.17, Thm 3.18 and Def 5.1
use (#135). Enumerating the classes is not enough for that. The entries are
stars up to reindexing, while the stars of a `Constellation` keep their ray
positions (`IndexedAlphaStar`), to which the dependency graph and diagrams
refer. #135 takes a chosen order of each entry's rays, with later operations
shown invariant under changing the presentation. The correct saturated classes
and their entries are invariant under every equivalence of presentations
(`rayInjectiveExecution_transport`, in `PresentationExecution`), and the
execution is placed in a constellation, independently of the choices up to that
equivalence (`rayInjectiveExecutionConstellation`, in
`ExecutionConstellation`).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-! ## Equivalent outputs -/

/-- Two output families are **equivalent along** a bijection `e` of their
indices: one substitution carries each ray to an instance at its image, and
one carries each ray back. -/
def OutputEquivalentAlong {ι κ V W : Type} (e : IndexBijection ι κ)
    (f : ι → ScopedTerm σ V) (g : κ → ScopedTerm σ W) : Prop :=
  (∃ μ : V → Nat → ScopedTerm σ W,
      ∀ i, ScopedTerm.substAcross μ (f i) = g (e.forward i)) ∧
    (∃ ν : W → Nat → ScopedTerm σ V,
      ∀ j, ScopedTerm.substAcross ν (g j) = f (e.backward j))

/-- Two output families are **equivalent** when they are equivalent along some
bijection of their indices: each ray goes to an instance of the corresponding
ray, in both directions, by one substitution each way. -/
def OutputEquivalent {ι κ V W : Type}
    (f : ι → ScopedTerm σ V) (g : κ → ScopedTerm σ W) : Prop :=
  ∃ e : IndexBijection ι κ, OutputEquivalentAlong e f g

theorem OutputEquivalentAlong.refl {ι V : Type} (f : ι → ScopedTerm σ V) :
    OutputEquivalentAlong (IndexBijection.identity ι) f f :=
  ⟨⟨fun v x => .var v x, fun i => ScopedTerm.substAcross_var (f i)⟩,
    ⟨fun v x => .var v x, fun i => ScopedTerm.substAcross_var (f i)⟩⟩

theorem OutputEquivalentAlong.symm {ι κ V W : Type} {e : IndexBijection ι κ}
    {f : ι → ScopedTerm σ V} {g : κ → ScopedTerm σ W}
    (h : OutputEquivalentAlong e f g) : OutputEquivalentAlong e.symm g f :=
  ⟨h.2, h.1⟩

theorem OutputEquivalentAlong.trans {ι κ τ U V W : Type}
    {e₁ : IndexBijection ι κ} {e₂ : IndexBijection κ τ}
    {f : ι → ScopedTerm σ U} {g : κ → ScopedTerm σ V}
    {h : τ → ScopedTerm σ W}
    (hfg : OutputEquivalentAlong e₁ f g) (hgh : OutputEquivalentAlong e₂ g h) :
    OutputEquivalentAlong (e₁.trans e₂) f h := by
  obtain ⟨⟨μ₁, hμ₁⟩, ⟨ν₁, hν₁⟩⟩ := hfg
  obtain ⟨⟨μ₂, hμ₂⟩, ⟨ν₂, hν₂⟩⟩ := hgh
  refine ⟨⟨fun u x => ScopedTerm.substAcross μ₂ (μ₁ u x), fun i => ?_⟩,
    ⟨fun w x => ScopedTerm.substAcross ν₁ (ν₂ w x), fun k => ?_⟩⟩
  · rw [← ScopedTerm.substAcross_substAcross μ₁ μ₂ (f i), hμ₁ i, hμ₂]
    rfl
  · rw [← ScopedTerm.substAcross_substAcross ν₂ ν₁ (h k), hν₂ k, hν₁]
    rfl

theorem OutputEquivalent.refl {ι V : Type} (f : ι → ScopedTerm σ V) :
    OutputEquivalent f f :=
  ⟨_, OutputEquivalentAlong.refl f⟩

theorem OutputEquivalent.symm {ι κ V W : Type}
    {f : ι → ScopedTerm σ V} {g : κ → ScopedTerm σ W}
    (h : OutputEquivalent f g) : OutputEquivalent g f :=
  let ⟨_, he⟩ := h
  ⟨_, he.symm⟩

theorem OutputEquivalent.trans {ι κ τ U V W : Type}
    {f : ι → ScopedTerm σ U} {g : κ → ScopedTerm σ V}
    {h : τ → ScopedTerm σ W}
    (hfg : OutputEquivalent f g) (hgh : OutputEquivalent g h) :
    OutputEquivalent f h :=
  let ⟨_, h₁⟩ := hfg
  let ⟨_, h₂⟩ := hgh
  ⟨_, h₁.trans h₂⟩

/-- **Families equal along a bijection of their indices are equivalent**, by the identity
substitution both ways. -/
theorem OutputEquivalent.of_eq {ι κ V : Type} {f : ι → ScopedTerm σ V}
    {g : κ → ScopedTerm σ V} (e : IndexBijection ι κ) (h : ∀ i, f i = g (e.forward i)) :
    OutputEquivalent f g :=
  ⟨e, ⟨fun v x => .var v x, fun i => (ScopedTerm.substAcross_var _).trans (h i)⟩,
    ⟨fun v x => .var v x, fun j => (ScopedTerm.substAcross_var _).trans
      ((h _).trans (congrArg g (e.rightInv j))).symm⟩⟩

/-- Two output families are **variants**: a bijection of their indices, and one
renaming of the variables that occur, injective and shared by every ray,
carrying each ray to the corresponding one. This is the scoped-family form of
the α-equivalence of stars (ES2022 Convention 2.5) with reindexing. Reified into
`RawStar`s, it is equality up to α-equivalence and reindexing
(`outputVariant_iff_outputRawStar_variant`). -/
def OutputVariant {ι κ V W : Type}
    (f : ι → ScopedTerm σ V) (g : κ → ScopedTerm σ W) : Prop :=
  ∃ e : IndexBijection ι κ, ∃ μ : V → Nat → ScopedTerm σ W,
    (∀ i, ScopedTerm.substAcross μ (f i) = g (e.forward i)) ∧
    (∀ i v x, (f i).HasVar v x → ∃ w y, μ v x = ScopedTerm.var w y) ∧
    (∀ i i' v x v' x', (f i).HasVar v x → (f i').HasVar v' x' →
      μ v x = μ v' x' → v = v' ∧ x = x')

/-- **Mutual instances are variants.** If each family is an instance of the
other, the substitution one way renames the variables that occur, injectively
(`ScopedTerm.substAcross_roundTrip_var`). -/
theorem OutputEquivalent.variant {ι κ V W : Type}
    {f : ι → ScopedTerm σ V} {g : κ → ScopedTerm σ W}
    (h : OutputEquivalent f g) : OutputVariant f g := by
  obtain ⟨e, ⟨μ, hμ⟩, ⟨ν, hν⟩⟩ := h
  have hround : ∀ i,
      ScopedTerm.substAcross ν (ScopedTerm.substAcross μ (f i)) = f i := by
    intro i
    rw [hμ i, hν, e.leftInv]
  refine ⟨e, μ, hμ, ?_, ?_⟩
  · intro i v x hx
    obtain ⟨w, y, hw, -⟩ := ScopedTerm.substAcross_roundTrip_var μ ν (hround i) hx
    exact ⟨w, y, hw⟩
  · intro i i' v x v' x' hx hx' heq
    obtain ⟨w, y, hw, hνw⟩ := ScopedTerm.substAcross_roundTrip_var μ ν (hround i) hx
    obtain ⟨w', y', hw', hνw'⟩ :=
      ScopedTerm.substAcross_roundTrip_var μ ν (hround i') hx'
    rw [hw, hw'] at heq
    injection heq with hww hyy
    subst hww
    subst hyy
    rw [hνw] at hνw'
    injection hνw' with hv hx₂
    exact ⟨hv, hx₂⟩

/-- The joint α-renaming and reindexing of `representativeTransport` is a
cross-scope substitution by variables. -/
theorem ScopedTerm.representativeTransport_eq_substAcross {V W : Type}
    (f : IndexBijection V W) (ν : V → VariablePermutation) (t : ScopedTerm σ V) :
    ScopedTerm.representativeTransport f ν t =
      ScopedTerm.substAcross
        (fun v x => ScopedTerm.var (f.forward v) ((ν v).forward x)) t := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head
          (fun i => ScopedTerm.representativeTransport f ν (args i)) =
        ScopedTerm.app head
          (fun i => ScopedTerm.substAcross
            (fun v x => ScopedTerm.var (f.forward v) ((ν v).forward x)) (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-! ## Actualisations up to equivalence -/

/-- Every free port has a free-ray witness. -/
theorem DiagramOver.exists_freeRayWitness (δ : DiagramOver Ψ A)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    ∃ r : δ.FreeRayWitness, r.port = p.val := by
  obtain ⟨r, hr⟩ := δ.rawRayAtAvailablePort p.val p.property.1
  exact ⟨⟨p.val, r, hr, p.property⟩, rfl⟩

/-- The free ports of two isomorphic diagrams correspond. -/
def DiagramOverIsomorphism.freePortBijection {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIsomorphism δ ε) :
    IndexBijection {p : RayPort δ.diagram.presentation.graph // FreePort δ p}
      {q : RayPort ε.diagram.presentation.graph // FreePort ε q} where
  forward p := ⟨mapRayPort h.vertex p.val, (freePort_iso_iff h p.val).mp p.property⟩
  backward q := ⟨mapRayPort h.vertex.symm q.val,
    (freePort_iso_iff h.symm q.val).mp q.property⟩
  leftInv p := Subtype.ext (mapRayPort_symm h.vertex p.val)
  rightInv q := Subtype.ext (mapRayPort_symm h.vertex.symm q.val)

/-- Two principal solutions of one diagram give equivalent actualisations,
each an instance of the other (`actualisations_mutual_instances`). -/
theorem DiagramOver.PrincipalProblemSolution.actualisation_outputEquivalent
    {δ : DiagramOver Ψ A} (u v : δ.PrincipalProblemSolution) :
    OutputEquivalent u.actualisation v.actualisation := by
  obtain ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩ := u.actualisations_mutual_instances v
  refine ⟨IndexBijection.identity _, ⟨μ, fun p => ?_⟩, ⟨ν, fun p => ?_⟩⟩
  · rw [ScopedTerm.substAcross_sameScope]
    exact hμ p
  · rw [ScopedTerm.substAcross_sameScope]
    exact hν p

/-- **A transported principal solution actualises a free ray to the transport of
its actualisation**: at the corresponding free port, along the isomorphism's
free-port bijection, the actualised ray is the original one, renamed locally and
moved along the isomorphism (`principalActualiseAt_transport`). -/
theorem DiagramOverIsomorphism.actualisation_transport
    {δ ε : DiagramOver Ψ A} (h : DiagramOverIsomorphism δ ε)
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ δ.raw = ε.raw)
    (u : δ.PrincipalProblemSolution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    (h.principalProblemSolution_transport ρ hraw u).actualisation (h.freePortBijection.forward p) =
      ScopedTerm.representativeTransport h.vertex
        (fun v => ρ (δ.diagram.presentation.map.vertex v)) (u.actualisation p) := by
  let u' := h.principalProblemSolution_transport ρ hraw u
  obtain ⟨r, hr⟩ := δ.exists_freeRayWitness p
  obtain ⟨s, hs⟩ := ε.exists_freeRayWitness (h.freePortBijection.forward p)
  have hu : u.actualisation p = u.actualiseAt r := by
    have hp : p = ⟨r.port, r.free⟩ := Subtype.ext hr.symm
    rw [hp]
    exact u.actualisation_witness r
  have hu' : u'.actualisation (h.freePortBijection.forward p) = u'.actualiseAt s := by
    have hq : h.freePortBijection.forward p = ⟨s.port, s.free⟩ := Subtype.ext hs.symm
    rw [hq]
    exact u'.actualisation_witness s
  rw [hu', hu]
  exact h.principalActualiseAt_transport ρ hraw u r s (by rw [hr, hs]; rfl)

/-- A principal solution transported along a diagram isomorphism and a
renaming of the raw stars (`principalProblemSolution_transport`) has an
actualisation equivalent to the original, along the isomorphism's
free-port bijection. -/
theorem DiagramOverIsomorphism.actualisation_outputEquivalent
    {δ ε : DiagramOver Ψ A} (h : DiagramOverIsomorphism δ ε)
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ δ.raw = ε.raw)
    (u : δ.PrincipalProblemSolution) :
    OutputEquivalent u.actualisation
      (h.principalProblemSolution_transport ρ hraw u).actualisation := by
  let ν : Fin δ.diagram.presentation.graph.vertexCount → VariablePermutation :=
    fun v => ρ (δ.diagram.presentation.map.vertex v)
  let u' := h.principalProblemSolution_transport ρ hraw u
  have hpoint : ∀ p, u'.actualisation (h.freePortBijection.forward p) =
      ScopedTerm.representativeTransport h.vertex ν (u.actualisation p) :=
    h.actualisation_transport ρ hraw u
  refine ⟨h.freePortBijection,
    ⟨fun v x => ScopedTerm.var (h.vertex.forward v) ((ν v).forward x), fun p => ?_⟩,
    ⟨fun w x => ScopedTerm.var (h.vertex.backward w)
      ((ν (h.vertex.backward w)).backward x), fun q => ?_⟩⟩
  · rw [hpoint p, ScopedTerm.representativeTransport_eq_substAcross]
  · have hq : u'.actualisation q = ScopedTerm.representativeTransport h.vertex ν
        (u.actualisation (h.freePortBijection.backward q)) := by
      have := hpoint (h.freePortBijection.backward q)
      rwa [h.freePortBijection.rightInv] at this
    have hinv : ∀ t : ScopedTerm σ (Fin ε.diagram.presentation.graph.vertexCount),
        ScopedTerm.substAcross
        (fun w x => ScopedTerm.var (h.vertex.backward w)
          ((ν (h.vertex.backward w)).backward x)) t =
        ScopedTerm.representativeTransport h.vertex.symm
          (fun w => (ν (h.vertex.backward w)).symm) t :=
      fun t => (ScopedTerm.representativeTransport_eq_substAcross h.vertex.symm
        (fun w => (ν (h.vertex.backward w)).symm) t).symm
    rw [hq, hinv]
    exact ScopedTerm.representativeTransport_leftInverse h.vertex ν _

/-! ## Correct saturated diagrams -/

/-- **Correct saturated diagram classes** (ES2022 Notation 2.26,
`CSatDiags_A(Φ)`; thesis §49.41), on the ray-injective domain: the
source-diagram classes that are ray-injective, saturated among
ray-injective diagrams, and correct in the ES2022 sense. The execution is
indexed by them: it counts diagram classes, not construction schedules or
output values. Saturation is over every ray-injective extension, correct or
not. -/
abbrev RayInjectiveCorrectSaturatedDiagram (Ψ : Constellation σ) (A : Bool → Nat → Prop) :=
  {d : RayInjectiveDiagram Ψ A // RayInjectiveSaturated d ∧ d.val.correct2022}

/-- **A representative of a class is ray-injective**, as the class is. -/
theorem RayInjectiveCorrectSaturatedDiagram.rayInjective_of_class
    (d : RayInjectiveCorrectSaturatedDiagram Ψ A) {δ : DiagramOver Ψ A}
    (hδ : sourceDiagramOf δ = d.val.val) : DiagramRayInjective δ := by
  have h := d.val.property
  rw [← hδ] at h
  exact h

/-- **And correct.** -/
theorem RayInjectiveCorrectSaturatedDiagram.correct_of_class
    (d : RayInjectiveCorrectSaturatedDiagram Ψ A) {δ : DiagramOver Ψ A}
    (hδ : sourceDiagramOf δ = d.val.val) : δ.correct2022 := by
  have h := d.property.2
  rw [← hδ] at h
  exact h

/-- **And saturated.** -/
theorem RayInjectiveCorrectSaturatedDiagram.saturated_of_class
    (d : RayInjectiveCorrectSaturatedDiagram Ψ A) {δ : DiagramOver Ψ A}
    (hδ : sourceDiagramOf δ = d.val.val) :
    RayInjectiveSaturated
      (⟨sourceDiagramOf δ, d.rayInjective_of_class hδ⟩ : RayInjectiveDiagram Ψ A) := by
  have h := d.property.1
  rwa [show d.val = ⟨sourceDiagramOf δ, d.rayInjective_of_class hδ⟩ from
    Subtype.ext hδ.symm] at h

/-- A **presentation** of a correct saturated class: a representative
diagram and a principal solution of its equations. -/
structure RayInjectiveCorrectSaturatedDiagram.Presentation (d : RayInjectiveCorrectSaturatedDiagram Ψ A) where
  diagram : DiagramOver Ψ A
  represents : sourceDiagramOf diagram = d.val.val
  solution : diagram.PrincipalProblemSolution

/-- The **output** of a presentation: its actualisation (ES2022 Def 2.23),
indexed by the free ports of its representative. -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.Presentation.output
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (P : d.Presentation) :
    {p : RayPort P.diagram.diagram.presentation.graph // FreePort P.diagram p} →
      ScopedTerm σ (Fin P.diagram.diagram.presentation.graph.vertexCount) :=
  P.solution.actualisation

/-- **Every presentation of a class gives the same output**, up to
`OutputEquivalent`: neither the representative nor the principal solution
matters. -/
theorem RayInjectiveCorrectSaturatedDiagram.Presentation.output_equivalent
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (P Q : d.Presentation) :
    OutputEquivalent P.output Q.output := by
  have hclass : sourceDiagramOf P.diagram = sourceDiagramOf Q.diagram :=
    P.represents.trans Q.represents.symm
  obtain ⟨h⟩ := Quotient.exact hclass
  obtain ⟨ρ, hraw⟩ := (quotientOfRaw_eq_iff_renaming P.diagram.raw Q.diagram.raw).mp
    (P.diagram.identifies.trans Q.diagram.identifies.symm)
  exact (h.actualisation_outputEquivalent ρ hraw P.solution).trans
    ((h.principalProblemSolution_transport ρ hraw P.solution).actualisation_outputEquivalent
      Q.solution)

/-- **Every presentation of a class gives a variant output** (`OutputVariant`):
one renaming of the variables, shared by all free rays, and a bijection of free
ports. -/
theorem RayInjectiveCorrectSaturatedDiagram.Presentation.output_variant
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (P Q : d.Presentation) :
    OutputVariant P.output Q.output :=
  (P.output_equivalent Q).variant

/-- Every correct saturated class has a presentation, given principal
unifiers for single equations (ES2020 Thm 6). -/
theorem RayInjectiveCorrectSaturatedDiagram.presentation_nonempty
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (d : RayInjectiveCorrectSaturatedDiagram Ψ A) : Nonempty d.Presentation := by
  obtain ⟨δ, hδ⟩ := Quotient.exists_rep d.val.val
  obtain ⟨u⟩ :=
    δ.principalProblemSolution_exists_of_singleMGU (d.correct_of_class hδ) (hMGU _)
  exact ⟨⟨δ, hδ, u⟩⟩

/-- A presentation of a correct saturated class, chosen given principal
unifiers for single equations. It is a means of construction, not the
execution: the execution's entry at the class is the output of any
presentation, and every two give variant outputs (`Presentation.output_variant`). -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.chosenPresentation
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (d : RayInjectiveCorrectSaturatedDiagram Ψ A) : d.Presentation :=
  Classical.choice (d.presentation_nonempty hMGU)

/-! ## Closed diagrams -/

/-- A closed, correct, ray-injective diagram is a correct saturated class:
nothing can be linked to it (`rayInjective_closed_implies_saturated`). -/
def RayInjectiveCorrectSaturatedDiagram.ofClosed (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ) (hclosed : DiagramClosed δ)
    (hc : δ.correct2022) : RayInjectiveCorrectSaturatedDiagram Ψ A :=
  ⟨⟨sourceDiagramOf δ, hi⟩,
    rayInjective_closed_implies_saturated ⟨sourceDiagramOf δ, hi⟩ hclosed, hc⟩

/-- The output of a closed class has no rays: its index type is empty. As a star
it is the empty star (`rayInjectiveExecution_ofClosed`). -/
theorem RayInjectiveCorrectSaturatedDiagram.ofClosed_output_empty (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ) (hclosed : DiagramClosed δ)
    (hc : δ.correct2022) (P : (ofClosed δ hi hclosed hc).Presentation)
    (p : {p : RayPort P.diagram.diagram.presentation.graph // FreePort P.diagram p}) :
    False := by
  have hclass : sourceDiagramOf P.diagram = sourceDiagramOf δ := P.represents
  obtain ⟨h⟩ := Quotient.exact hclass
  exact hclosed ⟨mapRayPort h.vertex p.val, (freePort_iso_iff h p.val).mp p.property⟩

/-! ## Reified outputs -/

/-- The scoped variables of a term, in order of occurrence. -/
private def ScopedTerm.varList {V : Type} : ScopedTerm σ V → List (V × Nat)
  | .var v x => [(v, x)]
  | .app _ args => (List.finRange _).flatMap fun i => varList (args i)

private theorem ScopedTerm.mem_varList {V : Type} {v : V} {x : Nat} :
    ∀ {t : ScopedTerm σ V}, t.HasVar v x → (v, x) ∈ t.varList
  | .var w y, h => by
      obtain ⟨rfl, rfl⟩ := h
      exact List.mem_singleton.mpr rfl
  | .app _ args, ⟨i, h⟩ => List.mem_flatMap.mpr ⟨i, List.mem_finRange i, mem_varList h⟩

private theorem ScopedTerm.hasVar_of_mem_varList {V : Type} {v : V} {x : Nat} :
    ∀ {t : ScopedTerm σ V}, (v, x) ∈ t.varList → t.HasVar v x
  | .var w y, h => by
      cases List.mem_singleton.mp h
      exact ⟨rfl, rfl⟩
  | .app _ args, h => by
      obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp h
      exact ⟨i, hasVar_of_mem_varList hi⟩

/-- The code of a scoped variable, and `0` for an application. -/
private def ScopedTerm.varCode {W : Type} (c : ScopeCode W) : ScopedTerm σ W → Nat
  | .var w y => c.encode w y
  | .app _ _ => 0

/-- Reifying, then renaming the codes, is reifying after a substitution by
variables that matches the renaming. -/
private theorem ScopedTerm.rename_toSource {V W : Type} (c : ScopeCode V) (c' : ScopeCode W)
    (μ : V → Nat → ScopedTerm σ W) (ρ : Nat → Nat) :
    ∀ t : ScopedTerm σ V,
      (∀ v x, t.HasVar v x → ∃ w y, μ v x = .var w y ∧ ρ (c.encode v x) = c'.encode w y) →
      Term.rename ρ (t.toSource c) = (ScopedTerm.substAcross μ t).toSource c'
  | .var v x, h => by
      obtain ⟨w, y, hμ, hρ⟩ := h v x ⟨rfl, rfl⟩
      change Term.var (ρ (c.encode v x)) = (μ v x).toSource c'
      rw [hμ, hρ]
      rfl
  | .app head args, h => by
      change Term.app head (fun i => Term.rename ρ ((args i).toSource c)) =
        Term.app head (fun i => (ScopedTerm.substAcross μ (args i)).toSource c')
      exact congrArg (Term.app head) (funext fun i =>
        rename_toSource c c' μ ρ (args i) fun v x hv => h v x ⟨i, hv⟩)

/-- The **star of an output family**: its rays in the order `o`, each scoped
variable recoded injectively by `c` (`ScopedTerm.toSource`). This is how an
actualisation, indexed by free ray occurrences (ES2022 Def 2.23), becomes a
`RawStar`. -/
def outputRawStar {ι V : Type} {n : Nat} (o : IndexBijection (Fin n) ι) (c : ScopeCode V)
    (f : ι → ScopedTerm σ V) : RawStar σ :=
  ⟨n, fun i => (f (o.forward i)).toSource c⟩

/-- **Variant outputs reify to variant stars**, whatever the orders of their
indices and the codes of their variables. The renaming of the variables that
occur extends to a permutation of all of them
(`VariablePermutation.exists_extending`). -/
theorem OutputVariant.outputRawStar_variant {ι κ V W : Type} {n m : Nat}
    {f : ι → ScopedTerm σ V} {g : κ → ScopedTerm σ W} (h : OutputVariant f g)
    (o : IndexBijection (Fin n) ι) (o' : IndexBijection (Fin m) κ)
    (c : ScopeCode V) (c' : ScopeCode W) :
    (outputRawStar o c f).Variant (outputRawStar o' c' g) := by
  obtain ⟨e, μ, hμ, hvar, hinj⟩ := h
  let L : List (Nat × Nat) := (List.finRange n).flatMap fun i =>
    (f (o.forward i)).varList.map fun p => (c.encode p.1 p.2, ScopedTerm.varCode c' (μ p.1 p.2))
  have hmem : ∀ q ∈ L, ∃ i v x, (f i).HasVar v x ∧
      q = (c.encode v x, ScopedTerm.varCode c' (μ v x)) := by
    intro q hq
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hq
    obtain ⟨⟨v, x⟩, hvx, rfl⟩ := List.mem_map.mp hi
    exact ⟨o.forward i, v, x, ScopedTerm.hasVar_of_mem_varList hvx, rfl⟩
  have hL : ∀ p ∈ L, ∀ q ∈ L, p.1 = q.1 ↔ p.2 = q.2 := by
    intro p hp q hq
    obtain ⟨i, v, x, hvx, rfl⟩ := hmem p hp
    obtain ⟨i', v', x', hvx', rfl⟩ := hmem q hq
    obtain ⟨w, y, hw⟩ := hvar i v x hvx
    obtain ⟨w', y', hw'⟩ := hvar i' v' x' hvx'
    constructor
    · intro h
      obtain ⟨rfl, rfl⟩ := c.injective h
      rfl
    · intro h
      change ScopedTerm.varCode c' (μ v x) = ScopedTerm.varCode c' (μ v' x') at h
      rw [hw, hw'] at h
      obtain ⟨rfl, rfl⟩ := c'.injective h
      obtain ⟨rfl, rfl⟩ := hinj i i' v x v' x' hvx hvx' (hw.trans hw'.symm)
      rfl
  obtain ⟨ρ, hρ⟩ := VariablePermutation.exists_extending L hL
  refine ⟨o.trans (e.trans o'.symm), ρ, fun i => ?_⟩
  change Term.rename ρ.forward ((f (o.forward i)).toSource c) =
    (g (o'.forward (o'.backward (e.forward (o.forward i))))).toSource c'
  rw [o'.rightInv, ← hμ]
  apply ScopedTerm.rename_toSource
  intro v x hvx
  obtain ⟨w, y, hw⟩ := hvar _ v x hvx
  refine ⟨w, y, hw, ?_⟩
  have hq : (c.encode v x, ScopedTerm.varCode c' (μ v x)) ∈ L :=
    List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
      List.mem_map.mpr ⟨(v, x), ScopedTerm.mem_varList hvx, rfl⟩⟩
  rw [hρ _ hq, hw]
  rfl

/-- A substitution by variables read off a renaming of the codes. -/
private noncomputable def ScopedTerm.codeSubstitution {V W : Type} [Nonempty W]
    (c : ScopeCode V) (c' : ScopeCode W) (ρ : Nat → Nat) : V → Nat → ScopedTerm σ W :=
  fun v x => open Classical in
    if h : ∃ p : W × Nat, c'.encode p.1 p.2 = ρ (c.encode v x) then
      .var (Classical.choose h).1 (Classical.choose h).2
    else .var (Classical.choice inferInstance) 0

private theorem ScopedTerm.codeSubstitution_eq {V W : Type} [Nonempty W]
    {c : ScopeCode V} {c' : ScopeCode W} {ρ : Nat → Nat} {v : V} {x : Nat} {w : W} {y : Nat}
    (h : c'.encode w y = ρ (c.encode v x)) :
    ScopedTerm.codeSubstitution (σ := σ) c c' ρ v x = .var w y := by
  have hex : ∃ p : W × Nat, c'.encode p.1 p.2 = ρ (c.encode v x) := ⟨(w, y), h⟩
  unfold ScopedTerm.codeSubstitution
  rw [dite_eq_left hex]
  obtain ⟨hw, hy⟩ := c'.injective ((Classical.choose_spec hex).trans h.symm)
  rw [hw, hy]

/-- If renaming the codes of one reified term gives another, the code
substitution carries the first term to the second, sending each of its
variables to a variable whose code is the renamed one. -/
private theorem ScopedTerm.substAcross_of_rename_toSource {V W : Type} [Nonempty W]
    (c : ScopeCode V) (c' : ScopeCode W) (ρ : Nat → Nat) :
    ∀ (t : ScopedTerm σ V) (t' : ScopedTerm σ W),
      Term.rename ρ (t.toSource c) = t'.toSource c' →
      ScopedTerm.substAcross (ScopedTerm.codeSubstitution c c' ρ) t = t' ∧
        ∀ v x, t.HasVar v x → ∃ w y, c'.encode w y = ρ (c.encode v x)
  | .var v x, .var w y, h => by
      have hc : c'.encode w y = ρ (c.encode v x) := by
        injection h with h
        exact h.symm
      exact ⟨ScopedTerm.codeSubstitution_eq hc, fun v' x' hv => by
        obtain ⟨rfl, rfl⟩ := hv
        exact ⟨w, y, hc⟩⟩
  | .var _ _, .app _ _, h => by cases h
  | .app _ _, .var _ _, h => by cases h
  | .app head args, .app head' args', h => by
      injection h with hhead hargs
      subst hhead
      have hargs := eq_of_heq hargs
      have hi : ∀ i, Term.rename ρ ((args i).toSource c) = (args' i).toSource c' :=
        fun i => congrFun hargs i
      refine ⟨?_, ?_⟩
      · change ScopedTerm.app head (fun i => ScopedTerm.substAcross _ (args i)) =
          ScopedTerm.app head args'
        exact congrArg (ScopedTerm.app head) (funext fun i =>
          (substAcross_of_rename_toSource c c' ρ (args i) (args' i) (hi i)).1)
      · rintro v x ⟨i, hv⟩
        exact (substAcross_of_rename_toSource c c' ρ (args i) (args' i) (hi i)).2 v x hv

/-- **Variant stars come from variant outputs.** -/
private theorem outputVariant_of_outputRawStar_variant {ι κ V W : Type} {n m : Nat} [Nonempty W]
    {f : ι → ScopedTerm σ V} {g : κ → ScopedTerm σ W}
    (o : IndexBijection (Fin n) ι) (o' : IndexBijection (Fin m) κ)
    (c : ScopeCode V) (c' : ScopeCode W)
    (h : (outputRawStar o c f).Variant (outputRawStar o' c' g)) : OutputVariant f g := by
  obtain ⟨π, ρ, hρ⟩ := h
  have hj : ∀ j, Term.rename ρ.forward ((f j).toSource c) =
      (g (o'.forward (π.forward (o.backward j)))).toSource c' := by
    intro j
    have := hρ (o.backward j)
    change Term.rename ρ.forward ((f (o.forward (o.backward j))).toSource c) = _ at this
    rwa [o.rightInv] at this
  let μ := ScopedTerm.codeSubstitution (σ := σ) c c' ρ.forward
  refine ⟨o.symm.trans (π.trans o'), μ, fun j => ?_, ?_, ?_⟩
  · exact (ScopedTerm.substAcross_of_rename_toSource c c' ρ.forward _ _ (hj j)).1
  · intro j v x hv
    obtain ⟨w, y, hw⟩ :=
      (ScopedTerm.substAcross_of_rename_toSource c c' ρ.forward _ _ (hj j)).2 v x hv
    exact ⟨w, y, ScopedTerm.codeSubstitution_eq hw⟩
  · intro j j' v x v' x' hv hv' heq
    obtain ⟨w, y, hw⟩ :=
      (ScopedTerm.substAcross_of_rename_toSource c c' ρ.forward _ _ (hj j)).2 v x hv
    obtain ⟨w', y', hw'⟩ :=
      (ScopedTerm.substAcross_of_rename_toSource c c' ρ.forward _ _ (hj j')).2 v' x' hv'
    change ScopedTerm.codeSubstitution c c' ρ.forward v x =
      ScopedTerm.codeSubstitution c c' ρ.forward v' x' at heq
    rw [ScopedTerm.codeSubstitution_eq hw, ScopedTerm.codeSubstitution_eq hw'] at heq
    injection heq with hww hyy
    subst hww
    subst hyy
    have hcode : ρ.forward (c.encode v x) = ρ.forward (c.encode v' x') := hw.symm.trans hw'
    have := congrArg ρ.backward hcode
    rw [ρ.leftInv, ρ.leftInv] at this
    exact c.injective this

/-- **Output variants are exactly variant stars**: in any orders of the indices
and any codes of the variables, two output families are variants
(`OutputVariant`) exactly when their stars are (`RawStar.Variant`). The second
family's scope is nonempty, so that its substitution has a value at each
variable that does not occur. -/
theorem outputVariant_iff_outputRawStar_variant {ι κ V W : Type} {n m : Nat} [Nonempty W]
    {f : ι → ScopedTerm σ V} {g : κ → ScopedTerm σ W}
    (o : IndexBijection (Fin n) ι) (o' : IndexBijection (Fin m) κ)
    (c : ScopeCode V) (c' : ScopeCode W) :
    OutputVariant f g ↔ (outputRawStar o c f).Variant (outputRawStar o' c' g) :=
  ⟨fun h => h.outputRawStar_variant o o' c c',
    outputVariant_of_outputRawStar_variant o o' c c'⟩

/-- **Output variants are equal in `AlphaStar` once their indices are ordered
compatibly**: two output families are variants exactly when, for some
reordering `π` of the first family's indices, their stars are equal as
α-classes (ES2022 Convention 2.5, thesis §48.13). -/
theorem outputVariant_iff_alphaStar {ι κ V W : Type} {n m : Nat} [Nonempty W]
    {f : ι → ScopedTerm σ V} {g : κ → ScopedTerm σ W}
    (o : IndexBijection (Fin n) ι) (o' : IndexBijection (Fin m) κ)
    (c : ScopeCode V) (c' : ScopeCode W) :
    OutputVariant f g ↔ ∃ π : IndexBijection (Fin n) (Fin m),
      Quotient.mk (alphaSetoid σ m) (fun j => (f (o.forward (π.backward j))).toSource c) =
        Quotient.mk (alphaSetoid σ m) (fun j => (g (o'.forward j)).toSource c') := by
  rw [outputVariant_iff_outputRawStar_variant o o' c c', RawStar.variant_iff_alphaEq]
  exact ⟨fun ⟨π, h⟩ => ⟨π, Quotient.sound h⟩, fun ⟨π, h⟩ => ⟨π, Quotient.exact h⟩⟩

/-! ## The execution's entries -/

/-- The **output star** of a presentation: its output reified with the free
ports in `freePortOrder` and the occurrences coded by `ScopeCode.forFin`, up to
α-equivalence and reindexing (`UnorderedAlphaStar`). -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.Presentation.outputStar
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (P : d.Presentation) :
    UnorderedAlphaStar σ :=
  Quotient.mk _ (outputRawStar P.diagram.freePortOrder (ScopeCode.forFin _) P.output)

/-- **Every presentation of a class has the same output star**: neither the
representative, nor the principal solution, nor the order of the free ports
matters (`Presentation.output_variant`). -/
theorem RayInjectiveCorrectSaturatedDiagram.Presentation.outputStar_eq
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (P Q : d.Presentation) :
    P.outputStar = Q.outputStar :=
  Quotient.sound ((P.output_variant Q).outputRawStar_variant _ _ _ _)

/-- The **ray-injective execution** (ES2022 Def 2.27, thesis §49.42, on the
ray-injective domain): the family indexed by the correct saturated classes whose
entry at a class is the output star of any of its presentations
(`rayInjectiveExecution_eq`). Two classes with the same star count twice
(thesis §52.3). The hypothesis supplies principal unifiers for single
equations, which the bridge proves for every signature
(`ScopedEquation.singleMGUExists_fin_certified`). -/
noncomputable def rayInjectiveExecution
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (d : RayInjectiveCorrectSaturatedDiagram Ψ A) : UnorderedAlphaStar σ :=
  (d.chosenPresentation hMGU).outputStar

/-- The execution's entry at a class is the output star of each of its
presentations. -/
theorem rayInjectiveExecution_eq
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} (P : d.Presentation) :
    rayInjectiveExecution hMGU d = P.outputStar :=
  (d.chosenPresentation hMGU).outputStar_eq P

/-- **Classes with presentations of equivalent outputs have the same entry**, over any
two constellations and selections: equivalent outputs are variants
(`OutputEquivalent.variant`). -/
theorem rayInjectiveExecution_eq_of_outputEquivalent
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    {Ψ' : Constellation σ} {A' : Bool → Nat → Prop}
    {d : RayInjectiveCorrectSaturatedDiagram Ψ A} {d' : RayInjectiveCorrectSaturatedDiagram Ψ' A'}
    (P : d.Presentation) (P' : d'.Presentation)
    (h : OutputEquivalent P'.output P.output) :
    rayInjectiveExecution hMGU d' = rayInjectiveExecution hMGU d := by
  rw [rayInjectiveExecution_eq hMGU P', rayInjectiveExecution_eq hMGU P]
  exact Quotient.sound (h.variant.outputRawStar_variant _ _ _ _)

/-- **A closed class's entry is the empty star** `[]`, which thesis §52.4 keeps
in the execution and ES2022 obtains from closed cyclic diagrams (p. 42). -/
theorem rayInjectiveExecution_ofClosed
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (δ : DiagramOver Ψ A) (hi : DiagramRayInjective δ) (hclosed : DiagramClosed δ)
    (hc : δ.correct2022) :
    rayInjectiveExecution hMGU (RayInjectiveCorrectSaturatedDiagram.ofClosed δ hi hclosed hc) =
      UnorderedAlphaStar.empty := by
  let P := (RayInjectiveCorrectSaturatedDiagram.ofClosed δ hi hclosed hc).chosenPresentation hMGU
  have hlen : P.diagram.freePortList.length = 0 := by
    cases hl : P.diagram.freePortList with
    | nil => rfl
    | cons p _ =>
        exact (RayInjectiveCorrectSaturatedDiagram.ofClosed_output_empty δ hi hclosed hc P
          ⟨p, DiagramOver.mem_freePortList.mp (hl ▸ List.mem_cons_self)⟩).elim
  exact Quotient.sound (RawStar.variant_empty hlen)

end TranscendentalSyntax.SourceStellar
