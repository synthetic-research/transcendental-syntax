import TranscendentalSyntax.FiniteModel.ChordCoverage

/-!
# Fully reindexed source diagram and edge-membership bookkeeping

The previous theorem generates every original source link as either a
selected tree link or a subsequent chord. To prove an actual diagram
isomorphism, the *whole original input* must also be reindexed.

We define that independent object here, retaining the entire source
wiring rather than only the selected tree and chord phases.
-/

namespace TranscendentalSyntax
namespace FullSourceReindexing

def translateLink (order : List Nat) (e : Link) : Link :=
  ⟨ReindexedTree.translatedPort order e.left,
    ReindexedTree.translatedPort order e.right⟩

def diagram (source : OccurrenceDiagram) (order : List Nat) :
    OccurrenceDiagram :=
  { instances := FiniteReindexing.instancesInOrder source order,
    wiring := source.wiring.map (translateLink order) }

noncomputable def assembled (source : OccurrenceDiagram) (order : List Nat)
    (chosen : List (Port × Port)) : OccurrenceDiagram :=
  TreeGeneration.installChords
    (ReindexedTree.diagram source order chosen)
    (ChordSequence.candidates order chosen source.wiring)

/-- Installing chords appends exactly the links represented by the
    independent chord list; the occurrence inventory does not change. -/
theorem installChords_wiring
    (start : OccurrenceDiagram) (cs : List TreeGeneration.Chord) :
    (TreeGeneration.installChords start cs).wiring =
      start.wiring ++ cs.map (fun c => Link.mk c.first c.second) := by
  induction cs generalizing start with
  | nil =>
      simp [TreeGeneration.installChords]
  | cons c rest ih =>
      have h := ih (start.extendInternal c.first c.second)
      simpa [TreeGeneration.installChords, List.foldl_cons,
        OccurrenceDiagram.extendInternal, List.map_cons,
        List.append_assoc] using h

theorem assembled_wiring (source : OccurrenceDiagram)
    (order : List Nat) (chosen : List (Port × Port)) :
    (assembled source order chosen).wiring =
      chosen.map (ReindexedTree.translatedLink order) ++
      (ChordSequence.candidates order chosen source.wiring).map
        (fun c => Link.mk c.first c.second) := by
  simp [assembled, installChords_wiring, ReindexedTree.diagram]

theorem assembled_instances (source : OccurrenceDiagram)
    (order : List Nat) (chosen : List (Port × Port)) :
    (assembled source order chosen).instances =
      (diagram source order).instances := by
  simp [assembled, diagram,
    ChordPersistence.instances_after_chords, ReindexedTree.diagram]

/-- The two translations agree for each of the two ray endpoint ports. -/
theorem translate_pair (order : List Nat) (p q : Port) :
    ReindexedTree.translatedLink order (p,q) =
      translateLink order ⟨p,q⟩ := rfl

theorem translate_chord (order : List Nat) (e : Link) :
    (fun c : TreeGeneration.Chord => Link.mk c.first c.second)
        (ChordCertification.translate order e) =
      translateLink order e := rfl

/-- Equality up to individual edge reversals. -/
def SameEnds (e f : Link) : Prop :=
  (e.left = f.left ∧ e.right = f.right) ∨
  (e.left = f.right ∧ e.right = f.left)

theorem sameEnds_refl (e : Link) : SameEnds e e :=
  Or.inl ⟨rfl,rfl⟩

theorem sameEnds_symm {e f : Link} (h : SameEnds e f) :
    SameEnds f e := by
  rcases h with h | h
  · exact Or.inl ⟨h.1.symm,h.2.symm⟩
  · exact Or.inr ⟨h.2.symm,h.1.symm⟩

theorem sameEnds_translate (order : List Nat) (e f : Link)
    (h : SameEnds e f) :
    SameEnds (translateLink order e) (translateLink order f) := by
  rcases h with h | h
  · exact Or.inl ⟨congrArg (ReindexedTree.translatedPort order) h.1, congrArg (ReindexedTree.translatedPort order) h.2⟩
  · exact Or.inr ⟨congrArg (ReindexedTree.translatedPort order) h.1, congrArg (ReindexedTree.translatedPort order) h.2⟩

/-- Every selected tree ray pair corresponds to a literal original edge,
    which may have the opposite serialised orientation. -/
theorem tree_link_from_original {Symbol : Type}
    (catalog : List (Star Symbol)) (source : OccurrenceDiagram)
    {xs ys : List Nat} {chosen : List (Port × Port)}
    (history : RayTrace.History catalog source xs chosen ys)
    (pair : Port × Port) (hp : pair ∈ chosen) :
    ∃ e ∈ source.wiring,
      SameEnds (ReindexedTree.translatedLink ys pair)
        (translateLink ys e) := by
  obtain ⟨e,he,hor⟩ :=
    ChordSelection.pair_selected catalog source history pair hp
  refine ⟨e,he,?_⟩
  rcases hor with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact Or.inl ⟨congrArg (ReindexedTree.translatedPort ys) hl.symm,congrArg (ReindexedTree.translatedPort ys) hr.symm⟩
  · exact Or.inr ⟨congrArg (ReindexedTree.translatedPort ys) hr.symm,congrArg (ReindexedTree.translatedPort ys) hl.symm⟩

end FullSourceReindexing
end TranscendentalSyntax
