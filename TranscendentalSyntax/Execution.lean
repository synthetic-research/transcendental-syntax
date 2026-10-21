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
Here the execution is the family indexed by these classes whose entry at a
class is the output of any of its presentations. A presentation can be chosen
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
  with reindexing takes on scoped output families. Identifying it with equality
  in `AlphaStar` needs the outputs reified into `RawStar`s, a later step (#135).
  The proof goes through mutual instances (`OutputEquivalent`), which are
  variants (`OutputEquivalent.variant`).
- **Existence.** A class has a presentation when single equations have
  principal unifiers (`ScopedEquation.SingleEquationMGUExists`), which the
  bridge `BinaryUnifierCorrespondence` proves for every signature.

Not here: concealing and noise filtering (ES2022 Defs 2.28–2.29), and the
execution as a constellation, which needs an enumeration of the classes and
is what ES2022 Lemma 3.17, Thm 3.18 and Def 5.1 use (#135).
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

/-- Two output families are **variants**: a bijection of their indices, and one
renaming of the variables that occur, injective and shared by every ray,
carrying each ray to the corresponding one. This is the scoped-family form of
the α-equivalence of stars (ES2022 Convention 2.5) with reindexing. It is not
yet equality in `AlphaStar`: that needs the families reified into `RawStar`s. -/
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
      ScopedTerm.representativeTransport h.vertex ν (u.actualisation p) := by
    intro p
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
  have hc : δ.correct2022 := by
    have h := d.property.2
    rw [← hδ] at h
    exact h
  obtain ⟨u⟩ := δ.principalProblemSolution_exists_of_singleMGU hc (hMGU _)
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
it is the empty star, which thesis §52.4 keeps in the execution and ES2022
obtains from closed cyclic diagrams (p. 42); constructing it as a `RawStar`
waits for the reification of outputs. -/
theorem RayInjectiveCorrectSaturatedDiagram.ofClosed_output_empty (δ : DiagramOver Ψ A)
    (hi : DiagramRayInjective δ) (hclosed : DiagramClosed δ)
    (hc : δ.correct2022) (P : (ofClosed δ hi hclosed hc).Presentation)
    (p : {p : RayPort P.diagram.diagram.presentation.graph // FreePort P.diagram p}) :
    False := by
  have hclass : sourceDiagramOf P.diagram = sourceDiagramOf δ := P.represents
  obtain ⟨h⟩ := Quotient.exact hclass
  exact hclosed ⟨mapRayPort h.vertex p.val, (freePort_iso_iff h p.val).mp p.property⟩

end TranscendentalSyntax.SourceStellar
