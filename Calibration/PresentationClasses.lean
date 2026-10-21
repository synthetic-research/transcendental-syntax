import TranscendentalSyntax.DiagramCodes
import TranscendentalSyntax.PresentationSaturation

/-!
# Classes of diagrams across equivalent presentations

A calibration of `SourceDiagram.transport` (#135, gate 2) on `[+c] + [+c]`, one
star at two occurrences. Swapping the occurrences is an equivalence of the
presentation with itself (`swap`). The one-vertex diagrams on the two
occurrences are different classes (`single_ne`), and transporting along the swap
exchanges them (`duplicate_transport_exchanges`), while transporting along the
identity keeps them (`refl_transport`). So the correspondence of classes depends
on the equivalence chosen, and repeated stars keep the classes built on them
apart, as thesis §52.3's multiplicity needs. Their codes differ in the
occurrence labelling the vertex (`single_codes`), so their classes get different
numbers (`single_natCode_ne`).
-/

namespace TranscendentalSyntax.SourceStellar.PresentationClasses

/-- One colour `c`, with no arguments. -/
private def σ : Signature where
  arity := fun _ => 0
  colourable := fun f => f = 0

/-- `[+c]`. -/
def c : RawStar σ := ⟨1, fun _ => .app (.colour true 0 rfl) Fin.elim0⟩

/-- `[+c] + [+c]`. -/
def twice : RawConstellation σ := fun i => if i = 0 then some c else if i = 1 then some c else none

private theorem occurrence_twice {i : Nat} (h : (twice i).isSome) : i = 0 ∨ i = 1 := by
  by_cases h0 : i = 0
  · exact Or.inl h0
  · by_cases h1 : i = 1
    · exact Or.inr h1
    · simp [twice, h0, h1] at h

private theorem starAt_twice (i : twice.Occurrence) : twice.starAt i = c := by
  obtain ⟨i, hi⟩ := i
  rcases occurrence_twice hi with rfl | rfl <;> rfl

private def swapOcc (i : twice.Occurrence) : twice.Occurrence :=
  if i.val = 0 then ⟨1, rfl⟩ else ⟨0, rfl⟩

/-- **Swapping the two occurrences** of `[+c]`. -/
def swap : twice.PresentationEquiv twice where
  occurrence :=
    { forward := swapOcc
      backward := swapOcc
      leftInv := by
        rintro ⟨i, hi⟩
        rcases occurrence_twice hi with rfl | rfl <;> rfl
      rightInv := by
        rintro ⟨i, hi⟩
        rcases occurrence_twice hi with rfl | rfl <;> rfl }
  star i := RawStar.VariantMap.ofEq ((starAt_twice i).trans (starAt_twice _).symm)

private def A : Bool → Nat → Prop := fun _ _ => True

/-- The one-vertex diagram on the occurrence `i`. -/
def single (i : Nat) (hi : (twice i).isSome) : DiagramOver (quotientOfRaw twice) A :=
  presentedDiagramOver
    { presentation :=
        { graph := ⟨1, 0, Fin.elim0, Fin.elim0⟩
          map :=
            { vertex := fun _ => i
              vertexDefined := fun _ => hi
              edge := Fin.elim0
              preservesSource := fun f => Fin.elim0 f
              preservesTarget := fun f => Fin.elim0 f } }
      connected := FiniteMultigraph.singleton_connected
      rayLinksSimple := ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩ }

/-- **The two occurrences give different classes**: an isomorphism keeps each
vertex's occurrence. -/
theorem single_ne : sourceDiagramOf (single 0 rfl) ≠ sourceDiagramOf (single 1 rfl) := by
  intro h
  obtain ⟨iso⟩ := Quotient.exact h
  have h01 : (0 : Nat) = 1 := iso.starLabel ⟨0, by decide⟩
  exact absurd h01 (by decide)

/-- The one vertex of a transported one-vertex diagram carries the image of its
occurrence. -/
private theorem transport_single {i j : Nat} (hi : (twice i).isSome) (hj : (twice j).isSome)
    (e : twice.PresentationEquiv twice)
    (he : ∀ o : twice.Occurrence, o.val = i → (e.occurrence.forward o).val = j) :
    SourceDiagram.transport e (sourceDiagramOf (single i hi)) = sourceDiagramOf (single j hj) :=
  sourceDiagram_eq_of_iso
    { vertex := IndexBijection.identity _
      edge := IndexBijection.identity _
      starLabel := fun _ =>
        he _ (((single i hi).represent_fixes rfl).occurrence ⟨i, hi⟩)
      rayLink := fun f => Fin.elim0 f }

/-- **Transporting along the swap exchanges the two classes.** -/
theorem duplicate_transport_exchanges :
    SourceDiagram.transport swap (sourceDiagramOf (single 0 rfl)) =
        sourceDiagramOf (single 1 rfl) ∧
      SourceDiagram.transport swap (sourceDiagramOf (single 1 rfl)) =
        sourceDiagramOf (single 0 rfl) :=
  ⟨transport_single rfl rfl swap fun o ho => by
      obtain ⟨o, hoc⟩ := o
      subst ho
      rfl,
    transport_single rfl rfl swap fun o ho => by
      obtain ⟨o, hoc⟩ := o
      subst ho
      rfl⟩

/-- **Transporting along the identity keeps them.** -/
theorem refl_transport :
    SourceDiagram.transport (RawConstellation.PresentationEquiv.refl twice)
        (sourceDiagramOf (single 0 rfl)) = sourceDiagramOf (single 0 rfl) :=
  transport_single rfl rfl _ fun _ ho => ho

/-- **The two one-vertex diagrams have different codes**: one vertex, no edges,
and the occurrence `0` or `1`. -/
theorem single_codes :
    (single 0 rfl).diagram.code = [1, 0, 0] ∧ (single 1 rfl).diagram.code = [1, 0, 1] :=
  ⟨rfl, rfl⟩

/-- **So their classes get different numbers**, although their stars are equal:
coding keeps classes apart as the execution's multiplicity needs. -/
theorem single_natCode_ne :
    (sourceDiagramOf (single 0 rfl)).natCode ≠ (sourceDiagramOf (single 1 rfl)).natCode :=
  fun h => single_ne (SourceDiagram.natCode_injective h)

end TranscendentalSyntax.SourceStellar.PresentationClasses
