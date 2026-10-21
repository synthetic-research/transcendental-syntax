import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.Execution
import TranscendentalSyntax.PresentationTransport

/-!
# Actualisation across equivalent presentations

#135, gate 2 (actualisation). ES2022 Def 2.23 actualises a correct diagram by
applying a principal solution of its equations to its free rays. Along an
equivalence of presentations (`DiagramOver.transport`), each vertex's variables
are renamed by its star's permutation
(`DiagramOver.transport_underlyingEquation`), so:
- a principal solution of the original equations, read through each vertex's
  inverse permutation, is a principal solution of the transported ones
  (`DiagramOver.PrincipalProblemSolution.transport`), and one of the
  transported equations, read through the permutations, is one of the original
  ones (`DiagramOver.PrincipalProblemSolution.untransport`);
- a transported free ray is the original one, renamed by its star's
  permutation (`DiagramOver.transport_freeRayTerm`);
- so the transported solution actualises each transported free ray to exactly
  the original actualisation
  (`DiagramOver.PrincipalProblemSolution.transport_actualisation`). Whatever
  principal solutions are chosen on the two sides, the two actualisations are
  equivalent along the free-port bijection
  (`DiagramOver.transport_outputEquivalentAlong`), so they are variants
  (`DiagramOver.transport_outputVariant`): one renaming of the variables,
  injective and shared by every free ray.

Extension and saturation, so the correspondence of the execution's classes,
and coherence under composition, are later parts of gate 2.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-- Substituting after a local renaming is substituting with the renamed
substitution. -/
private theorem subst_renameLocal_forward {ι : Type} (ρ : ι → VariablePermutation)
    (η : ι → Nat → ScopedTerm σ ι) (t : ScopedTerm σ ι) :
    ScopedTerm.subst η (ScopedTerm.renameLocal ρ t) =
      ScopedTerm.subst (fun v x => η v ((ρ v).forward x)) t := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head
          (fun i => ScopedTerm.subst η (ScopedTerm.renameLocal ρ (args i))) =
        ScopedTerm.app head (fun i => ScopedTerm.subst (fun v x => η v ((ρ v).forward x)) (args i))
      exact congrArg (ScopedTerm.app head) (funext ih)

variable {Ψ : Constellation σ} {A : Bool → Nat → Prop} {δ : DiagramOver Ψ A}
  {Φ' : RawConstellation σ} (e : δ.raw.PresentationEquiv Φ')

/-! ## Principal solutions -/

namespace DiagramOver.PrincipalProblemSolution

/-- A **principal solution, transported**: each vertex's variables are read
through its star's inverse permutation. -/
def transport (u : δ.PrincipalProblemSolution) : (δ.transport e).PrincipalProblemSolution where
  substitution v x :=
    u.substitution v ((e.vertexPermutation δ.diagram.presentation.map v).backward x)
  solves f := by
    unfold ScopedEquation.Satisfied
    rw [δ.transport_underlyingEquation e f]
    exact (ScopedTerm.subst_renameLocal _ _ _).trans
      ((u.solves f).trans (ScopedTerm.subst_renameLocal _ _ _).symm)
  principal η hη := by
    have hη₀ : ∀ f, ScopedEquation.Satisfied
        (fun v x => η v ((e.vertexPermutation δ.diagram.presentation.map v).forward x))
        (δ.underlyingEquation f) := by
      intro f
      have h := hη f
      unfold ScopedEquation.Satisfied at h ⊢
      rw [δ.transport_underlyingEquation e f] at h
      exact (subst_renameLocal_forward _ _ _).symm.trans (h.trans (subst_renameLocal_forward _ _ _))
    obtain ⟨μ, hμ⟩ := u.principal _ hη₀
    refine ⟨μ, fun v x => ?_⟩
    have h : η v ((e.vertexPermutation δ.diagram.presentation.map v).forward
        ((e.vertexPermutation δ.diagram.presentation.map v).backward x)) =
        ScopedTerm.subst μ (u.substitution v
          ((e.vertexPermutation δ.diagram.presentation.map v).backward x)) := hμ v _
    rwa [(e.vertexPermutation δ.diagram.presentation.map v).rightInv] at h

/-- A principal solution of the transported diagram, moved back: each vertex's
variables are read through its star's permutation. -/
def untransport (w : (δ.transport e).PrincipalProblemSolution) : δ.PrincipalProblemSolution where
  substitution v x :=
    w.substitution v ((e.vertexPermutation δ.diagram.presentation.map v).forward x)
  solves f := by
    have h := w.solves f
    unfold ScopedEquation.Satisfied at h ⊢
    rw [δ.transport_underlyingEquation e f] at h
    exact (subst_renameLocal_forward _ _ _).symm.trans (h.trans (subst_renameLocal_forward _ _ _))
  principal η hη := by
    have hη' : ∀ f, ScopedEquation.Satisfied
        (fun v x => η v ((e.vertexPermutation δ.diagram.presentation.map v).backward x))
        ((δ.transport e).underlyingEquation f) := by
      intro f
      unfold ScopedEquation.Satisfied
      rw [δ.transport_underlyingEquation e f]
      exact (ScopedTerm.subst_renameLocal _ _ _).trans
        ((hη f).trans (ScopedTerm.subst_renameLocal _ _ _).symm)
    obtain ⟨μ, hμ⟩ := w.principal _ hη'
    refine ⟨μ, fun v x => ?_⟩
    have h : η v ((e.vertexPermutation δ.diagram.presentation.map v).backward
        ((e.vertexPermutation δ.diagram.presentation.map v).forward x)) =
        ScopedTerm.subst μ (w.substitution v
          ((e.vertexPermutation δ.diagram.presentation.map v).forward x)) := hμ v _
    rwa [(e.vertexPermutation δ.diagram.presentation.map v).leftInv] at h

end DiagramOver.PrincipalProblemSolution

/-- **A diagram has a principal solution exactly when its transport does.** -/
theorem DiagramOver.transport_principal_iff :
    Nonempty δ.PrincipalProblemSolution ↔ Nonempty (δ.transport e).PrincipalProblemSolution :=
  ⟨fun ⟨u⟩ => ⟨u.transport e⟩, fun ⟨w⟩ => ⟨w.untransport e⟩⟩

/-! ## Free rays and actualisations -/

/-- The term at a free port: its star's ray at that position, in the port's
vertex scope. -/
theorem DiagramOver.freeRayTerm_eq (δ : DiagramOver Ψ A)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    δ.freeRayTerm p = ScopedTerm.fromTerm p.val.vertex
      ((δ.raw.starAt (RawConstellation.PresentationEquiv.vertexOccurrence
        δ.diagram.presentation.map p.val.vertex)).2
          ⟨p.val.position, (δ.portAvailable_iff p.val).mp p.property.1⟩) :=
  DiagramOver.freeRayTerm_witness
    ⟨p.val, δ.raw.rayAt _ ⟨p.val.position, (δ.portAvailable_iff p.val).mp p.property.1⟩,
      rfl, p.property⟩

/-- The ray at an available port depends only on the port. -/
private theorem starTerm_congr {Φ : RawConstellation σ} {g : FiniteMultigraph}
    (m : GraphHomomorphism Φ A g) {q q' : RayPort g} (h : q = q')
    (hq : q.position <
      (Φ.starAt (RawConstellation.PresentationEquiv.vertexOccurrence m q.vertex)).1)
    (hq' : q'.position <
      (Φ.starAt (RawConstellation.PresentationEquiv.vertexOccurrence m q'.vertex)).1) :
    ScopedTerm.fromTerm q.vertex
        ((Φ.starAt (RawConstellation.PresentationEquiv.vertexOccurrence m q.vertex)).2
          ⟨q.position, hq⟩) =
      ScopedTerm.fromTerm q'.vertex
        ((Φ.starAt (RawConstellation.PresentationEquiv.vertexOccurrence m q'.vertex)).2
          ⟨q'.position, hq'⟩) := by
  subst h
  rfl

/-- **A transported free ray is the original one, renamed** by its star's
permutation. -/
theorem DiagramOver.transport_freeRayTerm
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    (δ.transport e).freeRayTerm ((δ.transportFreePortBijection e).forward p) =
      ScopedTerm.renameLocal (e.vertexPermutation δ.diagram.presentation.map)
        (δ.freeRayTerm p) := by
  have hlt := (δ.portAvailable_iff p.val).mp p.property.1
  have hport : e.port δ.diagram.presentation p.val =
      ⟨p.val.vertex, ((e.star (RawConstellation.PresentationEquiv.vertexOccurrence
        δ.diagram.presentation.map p.val.vertex)).rays.forward ⟨p.val.position, hlt⟩).val⟩ := by
    unfold RawConstellation.PresentationEquiv.port
    rw [dite_eq_left hlt]
  rw [DiagramOver.freeRayTerm_eq, DiagramOver.freeRayTerm_eq, ScopedTerm.renameLocal_fromTerm]
  refine (starTerm_congr (e.homomorphism δ.diagram.presentation.map) hport _
    (Fin.isLt _)).trans ?_
  exact congrArg (ScopedTerm.fromTerm _) ((e.star _).maps _).symm

/-- **The transported solution actualises a transported free ray to the
original actualisation**, literally. -/
theorem DiagramOver.PrincipalProblemSolution.transport_actualisation
    (u : δ.PrincipalProblemSolution)
    (p : {p : RayPort δ.diagram.presentation.graph // FreePort δ p}) :
    (u.transport e).actualisation ((δ.transportFreePortBijection e).forward p) =
      u.actualisation p := by
  unfold DiagramOver.PrincipalProblemSolution.actualisation
  rw [δ.transport_freeRayTerm e p]
  exact ScopedTerm.subst_renameLocal _ _ _

/-- **Any principal solutions on the two sides give equivalent outputs** along
the free-port bijection: each actualisation is an instance of the other, by
one substitution each way. -/
theorem DiagramOver.transport_outputEquivalentAlong (u : δ.PrincipalProblemSolution)
    (w : (δ.transport e).PrincipalProblemSolution) :
    OutputEquivalentAlong (δ.transportFreePortBijection e) u.actualisation w.actualisation := by
  obtain ⟨⟨μ, hμ⟩, ⟨ν, hν⟩⟩ := (u.transport e).actualisations_mutual_instances w
  refine ⟨⟨μ, fun p => ?_⟩, ⟨ν, fun q => ?_⟩⟩
  · exact (ScopedTerm.substAcross_sameScope μ _).trans
      ((congrArg (ScopedTerm.subst μ) (u.transport_actualisation e p).symm).trans (hμ _))
  · exact (ScopedTerm.substAcross_sameScope ν _).trans ((hν q).trans
      ((congrArg (u.transport e).actualisation
        ((δ.transportFreePortBijection e).rightInv q).symm).trans
        (u.transport_actualisation e _)))

/-- **So they are variants**: one renaming of the variables, injective and
shared by every free ray, with the free-port bijection. -/
theorem DiagramOver.transport_outputVariant (u : δ.PrincipalProblemSolution)
    (w : (δ.transport e).PrincipalProblemSolution) :
    OutputVariant u.actualisation w.actualisation :=
  OutputEquivalent.variant ⟨_, δ.transport_outputEquivalentAlong e u w⟩

end TranscendentalSyntax.SourceStellar
