import TranscendentalSyntax.AlphaClass
import TranscendentalSyntax.SpanningCertificate

namespace TranscendentalSyntax
namespace IndexedExecutionWitnesses

structure Candidate (Symbol : Type) (catalog : List (Star Symbol)) where
  certificate : TreeGeneration.SpanningCertificate Symbol
  catalogue : certificate.templates = catalog
  wellFormed : ScopedUnification.WellFormedLinks catalog certificate.diagram


variable {Symbol : Type}

theorem candidate_generated (catalog : List (Star Symbol))
    (w : Candidate Symbol catalog) :
    TreeGeneration.Reachable catalog
      (Generation.seed w.certificate.root) w.certificate.diagram := by
  have h := TreeGeneration.certificate_generates w.certificate
  simpa only [w.catalogue] using h

def output [DecidableEq Symbol] {catalog : List (Star Symbol)}
    (w : Candidate Symbol catalog) :
    Option (AlphaClass.ResidualAlphaClass Symbol) :=
  AlphaClass.actualiseAlpha catalog w.certificate.diagram

theorem output_some_iff_correct [DecidableEq Symbol]
    {catalog : List (Star Symbol)} (w : Candidate Symbol catalog) :
    (∃ α : AlphaClass.ResidualAlphaClass Symbol,
      output w = some α) ↔
      JointlyCorrect catalog w.certificate.diagram := by
  exact AlphaClass.actualiseAlpha_some_iff_jointlyCorrect
    catalog w.certificate.diagram w.wellFormed


def censusFrom [DecidableEq Symbol] {catalog : List (Star Symbol)}
    (start : Nat) :
    List (Candidate Symbol catalog) →
      List (Nat × AlphaClass.ResidualAlphaClass Symbol)
  | [] => []
  | w :: ws =>
      match output w with
      | some α => (start, α) :: censusFrom (start + 1) ws
      | none => censusFrom (start + 1) ws


def census [DecidableEq Symbol] {catalog : List (Star Symbol)}
    (ws : List (Candidate Symbol catalog)) :
    List (Nat × AlphaClass.ResidualAlphaClass Symbol) :=
  censusFrom 0 ws


def multiplicity [DecidableEq Symbol] {catalog : List (Star Symbol)}
    (ws : List (Candidate Symbol catalog)) : Nat :=
  (census ws).length

def successfulCandidates [DecidableEq Symbol]
    {catalog : List (Star Symbol)}
    (ws : List (Candidate Symbol catalog)) :
    List (Candidate Symbol catalog) :=
  ws.filter (fun w => (output w).isSome)


theorem censusFrom_length [DecidableEq Symbol]
    {catalog : List (Star Symbol)}
    (start : Nat) (ws : List (Candidate Symbol catalog)) :
    (censusFrom start ws).length =
      (successfulCandidates ws).length := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih =>
      cases h : output w with
      | none =>
          simpa [censusFrom, successfulCandidates, h]
            using ih (start + 1)
      | some α =>
          simp [censusFrom, successfulCandidates, h, ih (start + 1)]

theorem multiplicity_eq_successful_count [DecidableEq Symbol]
    {catalog : List (Star Symbol)}
    (ws : List (Candidate Symbol catalog)) :
    multiplicity ws = (successfulCandidates ws).length :=
  censusFrom_length 0 ws

end IndexedExecutionWitnesses
end TranscendentalSyntax
