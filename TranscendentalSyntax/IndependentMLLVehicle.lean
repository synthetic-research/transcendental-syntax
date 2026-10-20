import TranscendentalSyntax.IndependentMLLAddress

/-!
# Computational vehicle of an independent MLL proof structure

Track C2: a source-shaped, occurrence-indexed intermediate translation of
Eng--Seiller 2022 Definition 4.17.

The vehicle consists of a positive-coloured binary star for every axiom
link, with rays carrying the endpoint atoms' cut-free addresses.
The cut component consists of a negative-coloured binary star for every
cut link, using the two endpoint locations at path variable X.

This layer does NOT assert that these intermediate rays are terms of the
selected SourceStellar grammar, that the induced constellation is
executable, or any part of Theorems 4.18--4.19. Those are independent
translation/correctness obligations. Axioms and cuts remain indexed
*lists*: identical values do not collapse distinct link occurrences.
-/

namespace TranscendentalSyntax.IndependentMLL

variable {n : Nat}

/-- The single interaction family used for the source's computational
constellation: +c for vehicle rays, -c for cuts. -/
inductive ComputationalPolarity where
  | positive
  | negative
  deriving DecidableEq, Repr

/-- Binary source-shaped star. The polarity is shared by both rays. -/
structure ComputationalStar (n : Nat) where
  polarity : ComputationalPolarity
  first : LocatedPathTerm n
  second : LocatedPathTerm n
  deriving DecidableEq, Repr

namespace ProofStructure

/-- The unique source-shaped star for one axiom occurrence, when both
endpoint atoms have computed cut-free addresses. -/
def axiomStar? (p : ProofStructure n) (edge : Edge n) :
    Option (ComputationalStar n) := do
  let a ← p.atomAddress? edge.1
  let b ← p.atomAddress? edge.2
  pure { polarity := .positive
         first := a.encode
         second := b.encode }

/-- Occurrence-preserving vehicle. An unresolved atom address makes
the translation explicitly partial; it is not silently discarded. -/
def axiomVehicle? (p : ProofStructure n) :
    Option (List (ComputationalStar n)) :=
  let p0 := p.withoutCuts
  p0.axioms.mapM (p0.axiomStar?)

/-- One -c star per cut occurrence, with bare location terms p_v(X). -/
def cutVehicle (p : ProofStructure n) :
    List (ComputationalStar n) :=
  p.cuts.map (fun edge =>
    { polarity := .negative
      first := ⟨edge.1, .variable⟩
      second := ⟨edge.2, .variable⟩ })

/-- A concrete symbolic version of Φ_comp = +c.Φ_ax ⊎ -c.Φ_cut
(ES2022 Definition 4.17). Stars remain indexed by their list
positions; this is not yet stellar execution. -/
def computationalContent? (p : ProofStructure n) :
    Option (List (ComputationalStar n)) := do
  let axiomStars ← p.axiomVehicle?
  pure (axiomStars ++ p.cutVehicle)

/-- The axiom vehicle does not change merely by adding/removing cut
links: its addresses are computed in the cut-free structure. -/
theorem axiomVehicle_ignoresCuts (p : ProofStructure n)
    (newCuts : List (Edge n)) :
    ({ p with cuts := newCuts }).axiomVehicle? =
      p.axiomVehicle? := by
  rfl

end ProofStructure

namespace ComputationalExamples

theorem tensor_vehicle_two :
    (Examples.tensorNet.axiomVehicle?).map List.length = some 2 := by
  decide

theorem disconnected_vehicle_two :
    (Examples.mixOnly.axiomVehicle?).map List.length = some 2 := by
  decide

theorem atomic_content_three :
    (Examples.axiomCut.computationalContent?).map List.length =
      some 3 := by decide

theorem atomic_reduct_content_one :
    (Examples.axiomCutReduced.computationalContent?).map List.length =
      some 1 := by decide

theorem multiplicative_content_five :
    (Examples.multiplicativeCut.computationalContent?).map List.length =
      some 5 := by decide

theorem multiplicative_reduct_content_six :
    (Examples.multiplicativeReduced.computationalContent?).map List.length =
      some 6 := by decide

/-- Cut endpoint orientation can reorder the two rays of a cut star,
but does not change the number of indexed component occurrences. -/
theorem reversed_atomic_content_three :
    (Examples.reversedAxiomCut.computationalContent?).map List.length =
      some 3 := by decide

end ComputationalExamples
end TranscendentalSyntax.IndependentMLL
