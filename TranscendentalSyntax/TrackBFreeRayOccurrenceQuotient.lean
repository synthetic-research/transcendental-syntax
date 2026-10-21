import TranscendentalSyntax.TrackBQuotientOutputEquivariance
import TranscendentalSyntax.FreeRays

/-!
# Track B — quotient-level output ray occurrences over diagram classes

ES2022 Definition 2.23 actualises each correct diagram to a
residual STAR, indexed internally by the free rays of that
diagram. Definition 2.27 indexes the execution collection by
correct saturated diagrams. A free-ray occurrence is NOT by
itself a separate execution-output STAR.

The source calculus gives two identity layers:
1. SourceDiagram: a full source-labelled diagram-isomorphism class;
2. a ray-port occurrence INSIDE that class, transported by the
   labelled graph isomorphism's graph vertex bijection.

This file defines a genuine quotient of pairs
(diagram representative, free occurrence port) by an actual
DiagramOverIsomorphism transporting the specified ray port, and proves
its projection to SourceDiagram is well defined. We then prove
the full source-index involution acts on those occurrence
classes and commutes with the projection to diagram classes.

The resulting quotient is a candidate OCCURRENCE-INDEXED RAY
carrier, not a claim that the source's printed Ex uses each
free ray as an independently counted output star. No output
value quotient or derivation-history equivalence is chosen.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- A ray position belonging to the residual star of one
actual source-labelled diagram presentation. -/
structure FreeRayOccurrencePresentation
    {τ : Signature} (Ψ : Constellation τ)
    (A : Bool → Nat → Prop) where
  diagram : DiagramOver Ψ A
  port : RayPort diagram.diagram.presentation.graph
  free : FreePort diagram port

/-- Equality of a free-ray occurrence means: an isomorphism
of the labelled source diagrams carries precisely the
distinguished vertex/ray-position port to the other one.
Merely equal ray VALUES do not imply this equivalence. -/
def freeRayOccurrenceRel
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (w z : FreeRayOccurrencePresentation Ψ A) : Prop :=
  ∃ h : DiagramOverIsomorphism w.diagram z.diagram,
    mapRayPort h.vertex w.port = z.port

theorem freeRayOccurrenceRel_refl
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (w : FreeRayOccurrencePresentation Ψ A) :
    freeRayOccurrenceRel w w := by
  exact ⟨DiagramOverIsomorphism.refl w.diagram, mapRayPort_identity w.port⟩

theorem freeRayOccurrenceRel_symm
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    {w z : FreeRayOccurrencePresentation Ψ A}
    (h : freeRayOccurrenceRel w z) :
    freeRayOccurrenceRel z w := by
  obtain ⟨iso, hport⟩ := h
  refine ⟨DiagramOverIsomorphism.symm iso, ?_⟩
  rw [← hport]
  exact mapRayPort_symm iso.vertex w.port

theorem freeRayOccurrenceRel_trans
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    {w z t : FreeRayOccurrencePresentation Ψ A}
    (h : freeRayOccurrenceRel w z)
    (k : freeRayOccurrenceRel z t) :
    freeRayOccurrenceRel w t := by
  obtain ⟨iso, hp⟩ := h
  obtain ⟨j, hq⟩ := k
  refine ⟨DiagramOverIsomorphism.trans iso j, ?_⟩
  change mapRayPort (iso.vertex.trans j.vertex) w.port = t.port
  rw [mapRayPort_comp, hp]
  exact hq

def freeRayOccurrenceSetoid
    {τ : Signature}
    (Ψ : Constellation τ) (A : Bool → Nat → Prop) :
    Setoid (FreeRayOccurrencePresentation Ψ A) where
  r := freeRayOccurrenceRel
  iseqv := {
    refl := freeRayOccurrenceRel_refl
    symm := by
      intro w z h
      exact freeRayOccurrenceRel_symm h
    trans := by
      intro w z t h k
      exact freeRayOccurrenceRel_trans h k
  }

/-- The candidate genuine occurrence-quotient carrier,
independent of graph vertex and edge numbering, diagram
orientations and alpha-renamed source representatives. -/
abbrev FreeRayOccurrenceClass
    {τ : Signature}
    (Ψ : Constellation τ) (A : Bool → Nat → Prop) :=
  Quotient (freeRayOccurrenceSetoid Ψ A)

def freeRayOccurrenceOf
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (w : FreeRayOccurrencePresentation Ψ A) :
    FreeRayOccurrenceClass Ψ A :=
  Quotient.mk (freeRayOccurrenceSetoid Ψ A) w

/-- Every residual ray occurrence belongs to precisely one
source-diagram class: this does NOT assert that distinct
occurrences map to distinct diagram classes. -/
def occurrenceDiagramClass
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop} :
    FreeRayOccurrenceClass Ψ A → SourceDiagram Ψ A :=
  fun w => Quotient.liftOn w
    (fun x => sourceDiagramOf x.diagram)
    (by
      intro x y h
      obtain ⟨iso, _⟩ := h
      exact sourceDiagram_eq_of_iso iso)

@[simp] theorem occurrenceDiagramClass_of
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (w : FreeRayOccurrencePresentation Ψ A) :
    occurrenceDiagramClass (freeRayOccurrenceOf w) =
      sourceDiagramOf w.diagram := rfl

/-- Reindex the entire RAW presentation and labelled graph map
while keeping the same actual ray port and its occurrence
position. No raw representative must be fixed by π. -/
def FreeRayOccurrencePresentation.permuteRaw
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (w : FreeRayOccurrencePresentation Ψ A) :
    FreeRayOccurrencePresentation Ψ A where
  diagram := DiagramOver.permuteRaw π hinv hΨ w.diagram
  port := w.port
  free := (permuteRaw_freePort_iff π hinv hΨ w.diagram w.port).mpr w.free

/-- Reindexing respects the EXACT ray-occurrence equivalence,
not only the diagram-class equivalence. -/
theorem freeRayOccurrenceRel_permute
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    {w z : FreeRayOccurrencePresentation Ψ A}
    (h : freeRayOccurrenceRel w z) :
    freeRayOccurrenceRel
      (w.permuteRaw π hinv hΨ) (z.permuteRaw π hinv hΨ) := by
  obtain ⟨iso, hp⟩ := h
  exact ⟨DiagramOverIsomorphism.permuteRaw π hinv hΨ iso, hp⟩

/-- Well-defined source-index action on the entire quotient
of diagram/free-ray occurrences. -/
def freeRayOccurrencePermute
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i) :
    FreeRayOccurrenceClass Ψ A → FreeRayOccurrenceClass Ψ A :=
  fun q => Quotient.liftOn q
    (fun w => freeRayOccurrenceOf (w.permuteRaw π hinv hΨ))
    (by
      intro w z h
      exact Quotient.sound (freeRayOccurrenceRel_permute π hinv hΨ h))

/-- The action is involutive at the genuine free-occurrence
quotient even though it may not restore the same RAW variable
presentation judgmentally. -/
theorem freeRayOccurrencePermute_involutive
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (q : FreeRayOccurrenceClass Ψ A) :
    freeRayOccurrencePermute π hinv hΨ
      (freeRayOccurrencePermute π hinv hΨ q) = q := by
  induction q using Quotient.inductionOn with
  | _ w =>
      apply Quotient.sound
      refine ⟨{
        vertex := IndexBijection.identity _
        edge := IndexBijection.identity _
        starLabel := by
          intro v
          change π (π (w.diagram.diagram.presentation.map.vertex v)) =
            w.diagram.diagram.presentation.map.vertex v
          exact hinv _
        rayLink := by
          intro e
          exact SameUndirectedLink.refl _ _
      }, ?_⟩
      exact mapRayPort_identity w.port

/-- Source index symmetry does not change which complete
diagram output STAR contains a given free-ray occurrence. -/
theorem occurrenceDiagramClass_permute
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (q : FreeRayOccurrenceClass Ψ A) :
    occurrenceDiagramClass (freeRayOccurrencePermute π hinv hΨ q) =
      sourceDiagramPermute π hinv hΨ (occurrenceDiagramClass q) := by
  induction q using Quotient.inductionOn with
  | _ w => rfl

/-- The source index symmetry is bijective on the complete
free-ray occurrence family independent of diagram graph
enumeration and raw alpha representatives. -/
theorem freeRayOccurrencePermute_bijective
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i) :
    Function.Injective
      (freeRayOccurrencePermute π hinv hΨ :
        FreeRayOccurrenceClass Ψ A → FreeRayOccurrenceClass Ψ A) ∧
    Function.Surjective
      (freeRayOccurrencePermute π hinv hΨ :
        FreeRayOccurrenceClass Ψ A → FreeRayOccurrenceClass Ψ A) := by
  constructor
  · intro w z hwz
    have h := congrArg (freeRayOccurrencePermute π hinv hΨ) hwz
    simpa only [freeRayOccurrencePermute_involutive] using h
  · intro z
    exact ⟨freeRayOccurrencePermute π hinv hΨ z,
      freeRayOccurrencePermute_involutive π hinv hΨ z⟩

/-- An output ray occurrence whose containing diagram class
satisfies the explicit 2020 qualified output predicate.
This is a two-level candidate: class is output-STAR index,
the ray port is an index INTERNAL to that star. -/
abbrev QualifiedRayOccurrenceCarrier
    {τ : Signature}
    (Ψ : Constellation τ) (A : Bool → Nat → Prop) :=
  {w : FreeRayOccurrenceClass Ψ A //
    QualifiedRayInjectiveOutputClass (occurrenceDiagramClass w)}

def qualifiedRayOccurrencePermute
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (w : QualifiedRayOccurrenceCarrier Ψ A) :
    QualifiedRayOccurrenceCarrier Ψ A :=
  ⟨freeRayOccurrencePermute π hinv hΨ w.val, by
    rw [occurrenceDiagramClass_permute]
    exact (qualifiedRayInjectiveOutputClass_permute_iff
      π hinv hΨ (occurrenceDiagramClass w.val)).mpr w.property⟩

theorem qualifiedRayOccurrencePermute_involutive
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (w : QualifiedRayOccurrenceCarrier Ψ A) :
    qualifiedRayOccurrencePermute π hinv hΨ
      (qualifiedRayOccurrencePermute π hinv hΨ w) = w := by
  apply Subtype.ext
  exact freeRayOccurrencePermute_involutive π hinv hΨ w.val

/-- Two-level source-index equivariance of candidate qualified
output *stars* and their independently indexed free-ray ports.
This does not add a history quotient to the paper. -/
theorem qualifiedRayOccurrencePermute_bijective
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i) :
    Function.Injective
      (qualifiedRayOccurrencePermute π hinv hΨ :
        QualifiedRayOccurrenceCarrier Ψ A →
          QualifiedRayOccurrenceCarrier Ψ A) ∧
    Function.Surjective
      (qualifiedRayOccurrencePermute π hinv hΨ :
        QualifiedRayOccurrenceCarrier Ψ A →
          QualifiedRayOccurrenceCarrier Ψ A) := by
  constructor
  · intro w z hwz
    have h := congrArg (qualifiedRayOccurrencePermute π hinv hΨ) hwz
    simpa only [qualifiedRayOccurrencePermute_involutive] using h
  · intro w
    exact ⟨qualifiedRayOccurrencePermute π hinv hΨ w,
      qualifiedRayOccurrencePermute_involutive π hinv hΨ w⟩


/-- The fibre of the free-ray occurrence quotient over a diagram
class is inhabited EXACTLY when that diagram has a free ray.
The proof uses the actual source-labelled diagram isomorphism:
an unrelated free port from an isomorphic raw representative
is transported to the chosen class representative. -/
theorem occurrence_fibre_nonempty_iff_not_closed
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (q : SourceDiagram Ψ A) :
    (∃ w : FreeRayOccurrenceClass Ψ A,
      occurrenceDiagramClass w = q) ↔ ¬ q.closed := by
  induction q using Quotient.inductionOn with
  | _ d =>
      constructor
      · rintro ⟨w, hw⟩
        induction w using Quotient.inductionOn with
        | _ x =>
            change sourceDiagramOf x.diagram = sourceDiagramOf d at hw
            obtain ⟨h⟩ : Nonempty (DiagramOverIsomorphism x.diagram d) :=
              Quotient.exact hw
            have hp : FreePort d (mapRayPort h.vertex x.port) :=
              (freePort_iso_iff h x.port).mp x.free
            change ¬ DiagramClosed d
            intro hc
            exact hc ⟨_, hp⟩
      · intro hnot
        have hf : HasFreePort d :=
          Classical.byContradiction (by
            intro hn
            exact hnot hn)
        obtain ⟨p, hp⟩ := hf
        exact ⟨freeRayOccurrenceOf ⟨d, p, hp⟩, rfl⟩

/-- In the 2022 correctness convention, a solved CLOSED diagram
is still correct, but its output-star free-ray fibre is EMPTY.
Consequently an indexed family of free rays alone cannot be
used as the 2022 output-STAR index carrier. The theorem does
not assume a new concrete closed fixture or that this diagram
is saturated. -/
theorem correct2022_closed_has_empty_ray_fibre
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (d : DiagramOver Ψ A)
    (hs : d.equationsSolvable)
    (hc : DiagramClosed d) :
    d.correct2022 ∧
      ¬ ∃ w : FreeRayOccurrenceClass Ψ A,
        occurrenceDiagramClass w = sourceDiagramOf d := by
  constructor
  · exact hs
  · intro he
    have hn : ¬ (sourceDiagramOf d).closed := by
      exact (occurrence_fibre_nonempty_iff_not_closed
        (sourceDiagramOf d)).mp he
    exact hn hc

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
