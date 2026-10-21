import TranscendentalSyntax.TrackBWitnessMultiplicity
import TranscendentalSyntax.DiagramExtension
import TranscendentalSyntax.Actualisation
import TranscendentalSyntax.TrackBZeroEdgeGraph

/-!
# Track B — a genuine 2022 two-class equal-output source fixture

The literal ES2022 diagram/structural-saturation domain permits
disconnected components. Select NO colours for the existing raw
ground constellation Φ=[a,+c]+[-c]₁+[-c]₂.

All ray-linking edges are forbidden because no colour is selected.
Consequently every nonempty connected diagram consists of a single
star occurrence with zero edges. In particular, source labels 1 and
2 provide distinct 2022-correct, globally structurally saturated
source diagram classes with the same actualised one-ray star [-c].

This is a *degenerate colour-silent* but legitimate relative-colour
counterexample. It does not construct two different ACTIVE connected
interactions, nor decide whether published Ex output identity is a
set of values or an indexed family of diagram outputs.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

private def silentColours : Bool → Nat → Prop := fun _ _ => False

/-- With no selected colours and a signature with only nullary heads,
there cannot be a selected-colour occurrence in any term. -/
private theorem silent_term (t : Term σ) :
    ¬ HasSelectedColour silentColours t := by
  induction t with
  | var _ => intro h; exact h
  | app head args ih =>
    cases head with
    | plain f =>
        intro h
        obtain ⟨i, hi⟩ := h
        exact ih i hi
    | colour p f hc =>
        intro h
        rcases h with h | ⟨i, hi⟩
        · exact h
        · exact ih i hi

/-- Every presentation (not merely the two displayed ones) over the
ground signature with the empty selected-colour set has zero graph
edges, since each dependency edge would provide a selected-colour
duality witness. -/
theorem silent_anyDiagram_hasNoEdges
    (δ : DiagramOver (quotientOfRaw Φ) silentColours) :
    δ.diagram.presentation.graph.edgeCount = 0 := by
  by_cases h : δ.diagram.presentation.graph.edgeCount = 0
  · exact h
  · exfalso
    have hp : 0 < δ.diagram.presentation.graph.edgeCount :=
      Nat.pos_of_ne_zero h
    let e : Fin δ.diagram.presentation.graph.edgeCount := ⟨0, hp⟩
    exact silent_term (δ.diagram.presentation.map.edge e).left.value
      (δ.diagram.presentation.map.edge e).dual.1

private def silentGraph : FiniteMultigraph where
  vertexCount := 1
  edgeCount := 0
  source := Fin.elim0
  target := Fin.elim0

/-- A zero-link diagram containing negative source occurrence 1 or 2.
These indices are distinct even though their source stars are equal. -/
def silentNegativeDiagram (first : Bool) :
    DiagramOver (quotientOfRaw Φ) silentColours where
  raw := Φ
  identifies := rfl
  diagram := {
    presentation := {
      graph := silentGraph
      map := {
        vertex := fun _ => if first then 1 else 2
        vertexDefined := by
          intro v
          cases first <;> simp [Φ, Occurs]
        edge := Fin.elim0
        preservesSource := by intro e; exact Fin.elim0 e
        preservesTarget := by intro e; exact Fin.elim0 e
      }
    }
    connected := by simpa [silentGraph] using
      FiniteMultigraph.singleton_connected
    rayLinksSimple := by
      constructor
      · intro e
        exact Fin.elim0 e
      · intro e
        exact Fin.elim0 e
  }

/-- Every extension of ANY source diagram in this completely silent
selected-colour theory can be reversed. The target has no edges,
hence its connected graph has only one vertex; the given embedding
fixes the sole source label. The result is GLOBAL structural
saturation, not maximisation of two hand-picked candidates. -/
theorem silent_everySourceClass_structurallySaturated
    (d : SourceDiagram (quotientOfRaw Φ) silentColours) :
    StructurallySaturated d := by
  intro e he
  obtain ⟨δ, ε, hd, heq, ⟨f⟩⟩ := he
  have hz : ε.diagram.presentation.graph.edgeCount = 0 :=
    silent_anyDiagram_hasNoEdges ε
  let r : Fin δ.diagram.presentation.graph.vertexCount :=
    ⟨0, δ.diagram.connected.1⟩
  let reverse : DiagramEmbedding ε δ := {
    vertex := {
      forward := fun _ => r
      injective := by
        intro u v _
        exact connected_zero_edge_vertices_equal
          ε.diagram.presentation.graph ε.diagram.connected hz u v
    }
    edge := {
      forward := fun i => Fin.elim0 (hz ▸ i)
      injective := by
        intro i j _
        exact Fin.elim0 (hz ▸ i)
    }
    starLabel := by
      intro v
      calc
        ε.diagram.presentation.map.vertex v =
            ε.diagram.presentation.map.vertex (f.vertex.forward r) :=
          congrArg ε.diagram.presentation.map.vertex
            (connected_zero_edge_vertices_equal
              ε.diagram.presentation.graph ε.diagram.connected hz
              v (f.vertex.forward r))
        _ = δ.diagram.presentation.map.vertex r := (f.starLabel r).symm
    rayLink := by
      intro e
      exact Fin.elim0 (hz ▸ e)
  }
  exact ⟨ε, δ, heq, hd, ⟨reverse⟩⟩

/-- Both candidate source diagrams are globally saturated even in
the unrestricted structural extension domain, so in particular
they are saturated under the 2022 template-simple restriction. -/
theorem silentNegative_structurallySaturated (first : Bool) :
    StructurallySaturated
      (sourceDiagramOf (silentNegativeDiagram first)) :=
  silent_everySourceClass_structurallySaturated _

/-- Source-labelled graph quotient distinguishes the two negative
source indices, notwithstanding the equal raw stars [-c]. -/
theorem silentNegative_distinctSourceClasses :
    sourceDiagramOf (silentNegativeDiagram true) ≠
    sourceDiagramOf (silentNegativeDiagram false) := by
  intro h
  obtain ⟨iso⟩ : Nonempty
      (DiagramOverIsomorphism (silentNegativeDiagram true)
        (silentNegativeDiagram false)) := Quotient.exact h
  have hv := iso.starLabel (0 : Fin 1)
  simp [silentNegativeDiagram, silentGraph] at hv

/-- The zero-edge diagram has an actual principal whole-diagram
unifier: the identity substitution, not only an arbitrary solution. -/
def silentNegativePrincipal (first : Bool) :
    (silentNegativeDiagram first).PrincipalProblemSolution :=
  DiagramOver.PrincipalProblemSolution.ofNoEdges
    (silentNegativeDiagram first) rfl

private def silentNegativeRay (first : Bool) :
    IndexedRay Φ (if first then 1 else 2) where
  count := 1
  star := negative
  found := by cases first <;> simp [Φ]
  index := 0

/-- There is an actual isolated source-ray occurrence at the only
vertex, indexed by ray position zero of the negative star. -/
theorem silentNegative_free (first : Bool) :
    FreePort (silentNegativeDiagram first)
      ⟨(0 : Fin 1), 0⟩ := by
  constructor
  · refine ⟨alphaClassOfRaw (⟨1, negative⟩ : RawStar σ), ?_, ?_⟩
    · cases first <;> rfl
    · change (0 : Nat) < 1
      decide
  · rintro ⟨e, he⟩
    exact Fin.elim0 e

def silentNegativeWitness (first : Bool) :
    (silentNegativeDiagram first).FreeRayWitness where
  port := ⟨(0 : Fin 1), 0⟩
  ray := silentNegativeRay first
  position_eq := rfl
  free := silentNegative_free first

/-- BOTH distinct saturated source classes have the same principal
actualisation value [-c]; the source indices are not erased from the
diagram quotient merely because their output stars coincide. -/
theorem silentNegative_actualisesToSameGroundRay (first : Bool) :
    (silentNegativePrincipal first).actualiseAt
      (silentNegativeWitness first) =
    ScopedTerm.fromTerm (0 : Fin 1) minus := by
  cases first <;>
    change ScopedTerm.subst ScopedTerm.identitySubst
        (ScopedTerm.fromTerm (0 : Fin 1) minus) =
      ScopedTerm.fromTerm (0 : Fin 1) minus
  all_goals exact ScopedTerm.subst_identity _

/-- An ACTUAL same-output collision within the source 2022
structurally-saturated and correct diagram domain, with the
empty selected-colour set. Its two source indices are different,
but both yield the identical [-c] residual ray. -/
theorem silent_2022_twoCorrectSaturatedSameOutput :
    StructurallySaturated
      (sourceDiagramOf (silentNegativeDiagram true)) ∧
    StructurallySaturated
      (sourceDiagramOf (silentNegativeDiagram false)) ∧
    (silentNegativeDiagram true).correct2022 ∧
    (silentNegativeDiagram false).correct2022 ∧
    sourceDiagramOf (silentNegativeDiagram true) ≠
      sourceDiagramOf (silentNegativeDiagram false) ∧
    (silentNegativePrincipal true).actualiseAt
      (silentNegativeWitness true) =
    (silentNegativePrincipal false).actualiseAt
      (silentNegativeWitness false) := by
  refine ⟨silentNegative_structurallySaturated true,
    silentNegative_structurallySaturated false, ?_, ?_,
    silentNegative_distinctSourceClasses, ?_⟩
  · exact ⟨(silentNegativePrincipal true).substitution,
      (silentNegativePrincipal true).solves⟩
  · exact ⟨(silentNegativePrincipal false).substitution,
      (silentNegativePrincipal false).solves⟩
  · rw [silentNegative_actualisesToSameGroundRay true,
        silentNegative_actualisesToSameGroundRay false]

/-!
## Two indexed source witnesses versus singleton extensional support

The following does not need an arbitrary postulated output-indexing
convention. The two source diagrams are distinguishable by their
literal source indices, and their actualised rays are equal.
The image/support of this specific indexed pair therefore forgets
a genuine source-diagram occurrence distinction.
-/

def silentSourceIndex (b : Bool) :
    SourceDiagram (quotientOfRaw Φ) silentColours :=
  sourceDiagramOf (silentNegativeDiagram b)

def silentOutputValue (b : Bool) : ScopedTerm σ (Fin 1) :=
  (silentNegativePrincipal b).actualiseAt (silentNegativeWitness b)

/-- The actual source class index is injectively labelled by Bool,
even though both source stars have the same term-valued ray. -/
theorem silentSourceIndex_injective :
    Function.Injective silentSourceIndex := by
  intro b c heq
  cases b <;> cases c
  · rfl
  · exact False.elim (silentNegative_distinctSourceClasses heq.symm)
  · exact False.elim (silentNegative_distinctSourceClasses heq)
  · rfl

/-- The value pushforward is non-injective: the two distinct 2022
source witnesses collapse to the same actualised ground negative
ray. This is a theorem in the literal 2022 admissible domain, but
does not choose the paper's published Ex quotient. -/
theorem silentOutputValue_not_injective :
    ¬ Function.Injective silentOutputValue := by
  intro hi
  have h : (true : Bool) = false := hi
    ((silentNegative_actualisesToSameGroundRay true).trans
      (silentNegative_actualisesToSameGroundRay false).symm)
  cases h

def silentExtensionalValueSupport
    (t : ScopedTerm σ (Fin 1)) : Prop :=
  ∃ b : Bool, silentOutputValue b = t

/-- While the 2022-admissible indexed source family has two
distinct classes, its actualised value *support* is exactly the
singleton ground ray [-c]. -/
theorem silentExtensionalValueSupport_iff_singleton
    (t : ScopedTerm σ (Fin 1)) :
    silentExtensionalValueSupport t ↔
      t = ScopedTerm.fromTerm (0 : Fin 1) minus := by
  constructor
  · rintro ⟨b, hb⟩
    exact hb.symm.trans (silentNegative_actualisesToSameGroundRay b)
  · intro ht
    exact ⟨true, (silentNegative_actualisesToSameGroundRay true).trans ht.symm⟩


end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
