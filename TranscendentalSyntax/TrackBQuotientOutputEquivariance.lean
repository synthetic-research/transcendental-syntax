import TranscendentalSyntax.TrackBRestrictedSaturationPermutation
import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.DiagramCorrectness

/-!
# Track B — quotient-level correctness and principal output equivariance

Source-index permutation changes the RAW REPRESENTATIVE of any
DiagramOver, so it works for alpha-equivalent raw constellations that
are not pointwise fixed by the input symmetry. The graph and edge
identities remain unchanged, as do all edge-term equations.

We prove version-relative correctness, principal whole-problem
solution transport, actual free-ray witness transport, and equality
of selected principal actualisation TERMS for every diagram.

We then define a candidate output-producing source-diagram-class
predicate with a representative having 2020 correctness, a principal
whole problem solution and a free-ray witness. Its truth is invariant
under the full SourceDiagram permutation. This does not prove that
the printed Ex chooses this class-indexed output carrier.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- The *entire indexed unification equation system* is identical
for a graph and its source-index permuted raw presentation. -/
theorem permuteRaw_underlyingEquation
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (d : DiagramOver Ψ A)
    (e : Fin d.diagram.presentation.graph.edgeCount) :
    (DiagramOver.permuteRaw π hinv hΨ d).underlyingEquation e =
      d.underlyingEquation e := rfl

theorem permuteRaw_equationsSolvable_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (d : DiagramOver Ψ A) :
    (DiagramOver.permuteRaw π hinv hΨ d).equationsSolvable ↔
      d.equationsSolvable := Iff.rfl

/-- Unlike the old fixed-raw proof, this uses directly the invariance
of the ambient ALPHA-QUOTIENT constellation Ψ. -/
theorem permuteRaw_portAvailable_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (d : DiagramOver Ψ A)
    (p : RayPort d.diagram.presentation.graph) :
    PortAvailable (DiagramOver.permuteRaw π hinv hΨ d) p ↔
      PortAvailable d p := by
  unfold PortAvailable
  change (∃ s : IndexedAlphaStar τ,
    Ψ (π (d.diagram.presentation.map.vertex p.vertex)) =
      some s ∧ p.position < s.1) ↔
    (∃ s : IndexedAlphaStar τ,
      Ψ (d.diagram.presentation.map.vertex p.vertex) =
        some s ∧ p.position < s.1)
  rw [hΨ]

theorem permuteRaw_freePort_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (d : DiagramOver Ψ A)
    (p : RayPort d.diagram.presentation.graph) :
    FreePort (DiagramOver.permuteRaw π hinv hΨ d) p ↔
      FreePort d p := by
  unfold FreePort
  exact and_congr
    (permuteRaw_portAvailable_iff π hinv hΨ d p)
    (not_congr Iff.rfl)

theorem permuteRaw_correct2020_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (d : DiagramOver Ψ A) :
    (DiagramOver.permuteRaw π hinv hΨ d).correct2020 ↔
      d.correct2020 := by
  unfold DiagramOver.correct2020 HasFreePort
  exact and_congr
    (exists_congr (fun p => permuteRaw_freePort_iff π hinv hΨ d p))
    (permuteRaw_equationsSolvable_iff π hinv hΨ d)

theorem permuteRaw_correct2022_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (d : DiagramOver Ψ A) :
    (DiagramOver.permuteRaw π hinv hΨ d).correct2022 ↔
      d.correct2022 :=
  permuteRaw_equationsSolvable_iff π hinv hΨ d

def DiagramOver.PrincipalProblemSolution.permuteRaw
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop} {d : DiagramOver Ψ A}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (u : d.PrincipalProblemSolution) :
    (DiagramOver.permuteRaw π hinv hΨ d).PrincipalProblemSolution where
  substitution := u.substitution
  solves := u.solves
  principal := u.principal

def DiagramOver.FreeRayWitness.permuteRaw
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop} {d : DiagramOver Ψ A}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (w : d.FreeRayWitness) :
    (DiagramOver.permuteRaw π hinv hΨ d).FreeRayWitness where
  port := w.port
  ray := IndexedRay.permuteRaw π hinv w.ray
  position_eq := w.position_eq
  free := (permuteRaw_freePort_iff π hinv hΨ d w.port).mpr w.free

/-- Fully coloured principal actualisation is literally unchanged
at every output-producing free occurrence, for any raw representative. -/
theorem permuteRaw_actualiseAt
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop} {d : DiagramOver Ψ A}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (u : d.PrincipalProblemSolution) (w : d.FreeRayWitness) :
    (DiagramOver.PrincipalProblemSolution.permuteRaw π hinv hΨ u).actualiseAt
      (DiagramOver.FreeRayWitness.permuteRaw π hinv hΨ w) =
        u.actualiseAt w := rfl

/-- Candidate class-level witness for nonclosed 2020 execution:
requires a correct representative, a principal whole-problem
solution, and a concrete free-ray occurrence. This is NOT defined
as the source's unrestricted output occurrence family. -/
def HasPrincipalCorrectFreeRepresentative
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (q : SourceDiagram Ψ A) : Prop :=
  ∃ d : DiagramOver Ψ A,
    sourceDiagramOf d = q ∧ d.correct2020 ∧
      Nonempty d.PrincipalProblemSolution ∧ Nonempty d.FreeRayWitness

theorem hasPrincipalCorrectFreeRepresentative_permute_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (q : SourceDiagram Ψ A) :
    HasPrincipalCorrectFreeRepresentative
        (sourceDiagramPermute π hinv hΨ q) ↔
      HasPrincipalCorrectFreeRepresentative q := by
  constructor
  · rintro ⟨d, hd, hc, ⟨u⟩, ⟨w⟩⟩
    refine ⟨DiagramOver.permuteRaw π hinv hΨ d, ?_, ?_, ?_, ?_⟩
    · have h := congrArg (sourceDiagramPermute π hinv hΨ) hd
      exact h.trans (sourceDiagramPermute_involutive π hinv hΨ q)
    · exact (permuteRaw_correct2020_iff π hinv hΨ d).mpr hc
    · exact ⟨DiagramOver.PrincipalProblemSolution.permuteRaw π hinv hΨ u⟩
    · exact ⟨DiagramOver.FreeRayWitness.permuteRaw π hinv hΨ w⟩
  · rintro ⟨d, hd, hc, ⟨u⟩, ⟨w⟩⟩
    refine ⟨DiagramOver.permuteRaw π hinv hΨ d, ?_, ?_, ?_, ?_⟩
    · exact congrArg (sourceDiagramPermute π hinv hΨ) hd
    · exact (permuteRaw_correct2020_iff π hinv hΨ d).mpr hc
    · exact ⟨DiagramOver.PrincipalProblemSolution.permuteRaw π hinv hΨ u⟩
    · exact ⟨DiagramOver.FreeRayWitness.permuteRaw π hinv hΨ w⟩

/-- A fully qualified **candidate** 2020-style output-class carrier
combines admissibility, restricted saturation, and real principal
free-ray production; output multiplicity remains class-indexed. -/
def QualifiedRayInjectiveOutputClass
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (q : SourceDiagram Ψ A) : Prop :=
  q.rayInjective ∧
  RestrictedSaturation SourceDiagram.rayInjective q ∧
  HasPrincipalCorrectFreeRepresentative q

theorem qualifiedRayInjectiveOutputClass_permute_iff
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (q : SourceDiagram Ψ A) :
    QualifiedRayInjectiveOutputClass
        (sourceDiagramPermute π hinv hΨ q) ↔
      QualifiedRayInjectiveOutputClass q := by
  unfold QualifiedRayInjectiveOutputClass
  exact and_congr
    (rayInjective_permute_iff π hinv hΨ q)
    (and_congr
      (restrictedSaturation_permute_iff π hinv hΨ
        SourceDiagram.rayInjective
        (rayInjective_permute_iff π hinv hΨ) q)
      (hasPrincipalCorrectFreeRepresentative_permute_iff π hinv hΨ q))

/-- The source-index permutation maps the **entire** qualified
source-DIAGRAM CLASS carrier to itself bijectively, rather than
only preserving the original two picked representatives. -/
abbrev QualifiedRayInjectiveOutputCarrier
    {τ : Signature} (Ψ : Constellation τ)
    (A : Bool → Nat → Prop) :=
  {q : SourceDiagram Ψ A // QualifiedRayInjectiveOutputClass q}

def qualifiedRayInjectiveOutputPermute
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (w : QualifiedRayInjectiveOutputCarrier Ψ A) :
    QualifiedRayInjectiveOutputCarrier Ψ A :=
  ⟨sourceDiagramPermute π hinv hΨ w.val,
    (qualifiedRayInjectiveOutputClass_permute_iff π hinv hΨ w.val).mpr
      w.property⟩

theorem qualifiedRayInjectiveOutputPermute_involutive
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i)
    (w : QualifiedRayInjectiveOutputCarrier Ψ A) :
    qualifiedRayInjectiveOutputPermute π hinv hΨ
      (qualifiedRayInjectiveOutputPermute π hinv hΨ w) = w := by
  apply Subtype.ext
  exact sourceDiagramPermute_involutive π hinv hΨ w.val


/-- An involutive map of the complete qualified carrier is
simultaneously injective and surjective. This is a literal candidate
source-witness CLASS multiplicity preservation theorem, not a
claim about distinct derivation histories or free-ray occurrence
multiplicity in the printed Ex operator. -/
theorem qualifiedRayInjectiveOutputPermute_bijective
    {τ : Signature} {Ψ : Constellation τ}
    {A : Bool → Nat → Prop}
    (π : Nat → Nat) (hinv : ∀ i, π (π i) = i)
    (hΨ : ∀ i, Ψ (π i) = Ψ i) :
    Function.Injective
      (qualifiedRayInjectiveOutputPermute π hinv hΨ :
        QualifiedRayInjectiveOutputCarrier Ψ A →
        QualifiedRayInjectiveOutputCarrier Ψ A) ∧
    Function.Surjective
      (qualifiedRayInjectiveOutputPermute π hinv hΨ :
        QualifiedRayInjectiveOutputCarrier Ψ A →
        QualifiedRayInjectiveOutputCarrier Ψ A) := by
  constructor
  · intro x y h
    have hh := congrArg
      (qualifiedRayInjectiveOutputPermute π hinv hΨ) h
    simpa only [qualifiedRayInjectiveOutputPermute_involutive] using hh
  · intro y
    exact ⟨qualifiedRayInjectiveOutputPermute π hinv hΨ y,
      qualifiedRayInjectiveOutputPermute_involutive π hinv hΨ y⟩

/-- For ANY star adjoined to the ground constellation, source
index symmetry acts bijectively on ALL qualified, correct,
ray-injective-saturated and principal-free-output-producing
source-DIAGRAM CLASSES, including those using the new context.
The carrier is explicitly our selected qualified 2020 candidate,
not the author's unrestricted execution indexed family. -/
theorem context_qualifiedRayInjectiveOutput_bijective
    (context : RawStar σ) :
    ∃ hΨ : ∀ i,
      (quotientOfRaw (sourceIndicesWithFusedStar Φ context))
        (swapUnderContext i) =
      (quotientOfRaw (sourceIndicesWithFusedStar Φ context)) i,
      Function.Injective
        (qualifiedRayInjectiveOutputPermute swapUnderContext
          swapUnderContext_involutive hΨ :
          QualifiedRayInjectiveOutputCarrier
            (quotientOfRaw (sourceIndicesWithFusedStar Φ context)) C →
          QualifiedRayInjectiveOutputCarrier
            (quotientOfRaw (sourceIndicesWithFusedStar Φ context)) C) ∧
      Function.Surjective
        (qualifiedRayInjectiveOutputPermute swapUnderContext
          swapUnderContext_involutive hΨ :
          QualifiedRayInjectiveOutputCarrier
            (quotientOfRaw (sourceIndicesWithFusedStar Φ context)) C →
          QualifiedRayInjectiveOutputCarrier
            (quotientOfRaw (sourceIndicesWithFusedStar Φ context)) C) := by
  obtain ⟨hΨ, _⟩ := context_full_sourceDiagram_permutation context
  exact ⟨hΨ, qualifiedRayInjectiveOutputPermute_bijective
    swapUnderContext swapUnderContext_involutive hΨ⟩

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
