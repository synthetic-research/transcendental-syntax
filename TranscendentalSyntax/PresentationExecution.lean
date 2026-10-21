import TranscendentalSyntax.Execution
import TranscendentalSyntax.PresentationActualisation
import TranscendentalSyntax.PresentationSaturation

/-!
# The execution across equivalent presentations

#135, gate 3. The ray-injective execution (`rayInjectiveExecution`, ES2022
Def 2.27 and thesis §49.42 on the ray-injective domain) is indexed by the correct
saturated classes, and its entry at a class is the class's output star, up to α
and reindexing (`UnorderedAlphaStar`). Along an equivalence of presentations
(`RawConstellation.PresentationEquiv`):
- the correct saturated classes correspond one to one
  (`RayInjectiveCorrectSaturatedDiagram.transportBijection`), since saturation
  (`RayInjectiveSaturated.transport_iff`) and correctness
  (`SourceDiagram.correct2022_transport_iff`) are transported;
- a presentation of a class, a representative with a principal solution, is
  transported to one of the corresponding class
  (`RayInjectiveCorrectSaturatedDiagram.Presentation.transport`), whose output is
  a variant of the original
  (`RayInjectiveCorrectSaturatedDiagram.Presentation.transport_output_variant`);
- so **corresponding classes have equal entries**
  (`rayInjectiveExecution_transport`).

The identity acts trivially on the classes, and composites act in turn
(`RayInjectiveCorrectSaturatedDiagram.transport_refl`, `transport_trans`).

The execution is therefore the same family, reindexed by a bijection of its
classes, in every equivalent presentation. The bijection depends on the
equivalence (`Calibration.PresentationClasses`), and it keeps classes with equal
entries apart, as thesis §52.3's multiplicity needs.

Not here: an enumeration of the classes, to present the execution as a
constellation (gate 4), and composition (gate 5).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {A : Bool → Nat → Prop} {Φ Φ' : RawConstellation σ}

/-- **Correctness of a class is transported.** -/
theorem SourceDiagram.correct2022_transport_iff (e : Φ.PresentationEquiv Φ')
    (d : SourceDiagram (quotientOfRaw Φ) A) :
    (SourceDiagram.transport e d).correct2022 ↔ d.correct2022 := by
  induction d using Quotient.inductionOn with
  | _ δ => exact δ.transport_correct2022_iff _

/-- A **correct saturated class, transported.** -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.transport (e : Φ.PresentationEquiv Φ')
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ') A :=
  ⟨RayInjectiveDiagram.transport e d.val,
    (RayInjectiveSaturated.transport_iff e d.val).mpr d.property.1,
    (SourceDiagram.correct2022_transport_iff e d.val.val).mpr d.property.2⟩

/-- **The correct saturated classes correspond one to one.** -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.transportBijection
    (e : Φ.PresentationEquiv Φ') :
    IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A)
      (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ') A) where
  forward := RayInjectiveCorrectSaturatedDiagram.transport e
  backward := RayInjectiveCorrectSaturatedDiagram.transport e.symm
  leftInv d := Subtype.ext (Subtype.ext (SourceDiagram.transport_symm_transport e d.val.val))
  rightInv d := Subtype.ext (Subtype.ext (SourceDiagram.transport_transport_symm e d.val.val))

/-- **Transporting along the identity changes no class.** -/
theorem RayInjectiveCorrectSaturatedDiagram.transport_refl
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A) :
    d.transport (RawConstellation.PresentationEquiv.refl Φ) = d :=
  Subtype.ext (Subtype.ext (SourceDiagram.transport_refl d.val.val))

/-- **Transporting along a composite is transporting along each in turn.** -/
theorem RayInjectiveCorrectSaturatedDiagram.transport_trans {Φ'' : RawConstellation σ}
    (e₁ : Φ.PresentationEquiv Φ') (e₂ : Φ'.PresentationEquiv Φ'')
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A) :
    d.transport (e₁.trans e₂) = (d.transport e₁).transport e₂ :=
  Subtype.ext (Subtype.ext (SourceDiagram.transport_trans e₁ e₂ d.val.val))

/-- A **presentation, transported**: the representative re-presented and
transported, with its principal solution. -/
noncomputable def RayInjectiveCorrectSaturatedDiagram.Presentation.transport
    {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A} (P : d.Presentation)
    (e : Φ.PresentationEquiv Φ') : (d.transport e).Presentation where
  diagram := P.diagram.transportVia e
  represents := by
    change SourceDiagram.transport e (sourceDiagramOf P.diagram) = SourceDiagram.transport e d.val.val
    rw [P.represents]
  solution := P.solution.transport ((P.diagram.represent rfl).trans e)

/-- **A transported presentation's output is a variant of the original's**: one
renaming of the variables, injective and shared by every free ray, and a
bijection of the free ports. -/
theorem RayInjectiveCorrectSaturatedDiagram.Presentation.transport_output_variant
    {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A} (P : d.Presentation)
    (e : Φ.PresentationEquiv Φ') : OutputVariant P.output (P.transport e).output :=
  DiagramOver.transport_outputVariant _ P.solution _

/-- **Corresponding classes have equal entries in the execution.** -/
theorem rayInjectiveExecution_transport
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (e : Φ.PresentationEquiv Φ') (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A) :
    rayInjectiveExecution hMGU (d.transport e) = rayInjectiveExecution hMGU d := by
  let P := d.chosenPresentation hMGU
  rw [rayInjectiveExecution_eq hMGU (P.transport e), rayInjectiveExecution_eq hMGU P]
  exact (Quotient.sound ((P.transport_output_variant e).outputRawStar_variant _ _ _ _)).symm

/-- **The execution is the same family in every equivalent presentation**: a
bijection of the classes that keeps every entry. -/
theorem rayInjectiveExecution_presentationEquiv
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (e : Φ.PresentationEquiv Φ') :
    ∃ b : IndexBijection (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) A)
        (RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ') A),
      ∀ d, rayInjectiveExecution hMGU (b.forward d) = rayInjectiveExecution hMGU d :=
  ⟨RayInjectiveCorrectSaturatedDiagram.transportBijection e,
    rayInjectiveExecution_transport hMGU e⟩

end TranscendentalSyntax.SourceStellar
