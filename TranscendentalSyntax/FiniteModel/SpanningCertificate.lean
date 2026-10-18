import TranscendentalSyntax.FiniteModel.TreeGeneration

/-!
# Certified internal chords and finite spanning-tree decompositions

A connected diagram can be assembled by growing a tree of fresh occurrences,
then installing the remaining (non-tree) edges. This module supplies an
independent *finite certificate format* for both phases and proves it
is realized by the stellar extension semantics.

The certificate has only local template lookup, free-port, and
compatibility obligations. It does NOT assume `StructuralStep` or
`StructuralGrowth` as a field.

Important boundary: an arbitrary connected ray-injective graph is not yet
proved to admit an equivalent certificate. This is the central outstanding
spanning-tree/renaming completeness obligation from Study 20.
-/

namespace TranscendentalSyntax
namespace TreeGeneration

structure Chord where
  first : Port
  second : Port
  deriving Repr

/-- Close the extra edges after every occurrence has been introduced. -/
def installChords (start : OccurrenceDiagram)
    (chords : List Chord) : OccurrenceDiagram :=
  chords.foldl
    (fun d c => d.extendInternal c.first c.second) start

@[simp] theorem installChords_nil (d : OccurrenceDiagram) :
    installChords d [] = d := rfl

@[simp] theorem installChords_snoc
    (d : OccurrenceDiagram) (cs : List Chord) (c : Chord) :
    installChords d (cs ++ [c]) =
      (installChords d cs).extendInternal c.first c.second := by
  simp [installChords, List.foldl_append]

/-- Certificate for installing a list of internal chords.
    This uses independent port and template predicates. -/
inductive CertifiedChords {Symbol : Type}
    (templates : List (Star Symbol)) (start : OccurrenceDiagram) :
    List Chord → Prop where
  | empty : CertifiedChords templates start []
  | append {cs : List Chord} (c : Chord)
      (src dst : Nat)
      (previous : CertifiedChords templates start cs)
      (hsrc : (installChords start cs).instances[c.first.occurrence]? = some src)
      (hdst : (installChords start cs).instances[c.second.occurrence]? = some dst)
      (hdifferent : c.first.occurrence ≠ c.second.occurrence)
      (hfree₁ : (installChords start cs).Free c.first)
      (hfree₂ : (installChords start cs).Free c.second)
      (hcompat : TemplateCompatible templates
        ⟨src, c.first.ray⟩ ⟨dst, c.second.ray⟩) :
      CertifiedChords templates start (cs ++ [c])

/-- Every independently certified chord list gives an operational sequence. -/
theorem chords_reachable {Symbol : Type}
    (templates : List (Star Symbol)) (start : OccurrenceDiagram)
    {cs : List Chord} (h : CertifiedChords templates start cs) :
    Reachable templates start (installChords start cs) := by
  induction h with
  | empty => exact Reachable.refl _
  | append c src dst previous hsrc hdst hdifferent hfree₁ hfree₂ hcompat ih =>
      rw [installChords_snoc]
      exact Reachable.snoc ih
        (StructuralStep.internal _ c.first c.second src dst
          hsrc hdst hdifferent hfree₁ hfree₂ hcompat)

/-- Sequential reachability composes. -/
theorem reachable_trans {Symbol : Type}
    (templates : List (Star Symbol))
    {a b c : OccurrenceDiagram}
    (first : Reachable templates a b)
    (second : Reachable templates b c) :
    Reachable templates a c := by
  induction second with
  | refl => exact first
  | snoc previous next ih => exact Reachable.snoc ih next

/-- A separate certificate, not an inductive stellar derivation. -/
structure SpanningCertificate (Symbol : Type) where
  templates : List (Star Symbol)
  root : Nat
  tree : List TreeBranch
  treeValid : CertifiedTree templates root tree
  chords : List Chord
  chordsValid : CertifiedChords templates (realize root tree) chords

def SpanningCertificate.diagram {Symbol : Type}
    (c : SpanningCertificate Symbol) : OccurrenceDiagram :=
  installChords (realize c.root c.tree) c.chords

/-- Completeness *relative to an explicit spanning-tree certificate*.
    This is not an unrestricted graph spanning-tree existence theorem. -/
theorem certificate_generates {Symbol : Type}
    (c : SpanningCertificate Symbol) :
    Reachable c.templates (Generation.seed c.root) c.diagram := by
  exact reachable_trans c.templates
    (certified_reachable c.templates c.root c.treeValid)
    (chords_reachable c.templates (realize c.root c.tree) c.chordsValid)

/-- The generated target is connected in the independent occurrence graph. -/
theorem certificate_connected {Symbol : Type}
    (c : SpanningCertificate Symbol) :
    OccurrenceGraph.Connected c.diagram := by
  exact reachable_connected c.templates (certificate_generates c)
    (OccurrenceGraph.connected_seed c.root)

end TreeGeneration
end TranscendentalSyntax
