import TranscendentalSyntax.FiniteModel.AlphaClass
import TranscendentalSyntax.FiniteModel.SpanningCertificate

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


theorem censusFrom_index_lower_bound [DecidableEq Symbol]
    {catalog : List (Star Symbol)}
    (start : Nat) (ws : List (Candidate Symbol catalog)) :
    ∀ item ∈ censusFrom start ws, start ≤ item.1 := by
  induction ws generalizing start with
  | nil =>
      intro item h
      cases h
  | cons w ws ih =>
      cases h : output w with
      | none =>
          intro item hm
          exact Nat.le_trans (Nat.le_succ start)
            (ih (start+1) item (by simpa [censusFrom,h] using hm))
      | some α =>
          intro item hm
          have hh : item = (start,α) ∨
              item ∈ censusFrom (start+1) ws := by
            simpa [censusFrom,h] using hm
          rcases hh with heq | ht
          · subst item
            exact Nat.le_refl start
          · exact Nat.le_trans (Nat.le_succ start)
              (ih (start+1) item ht)


/-- Equal residual outputs do not identify distinct candidate indices. -/
theorem censusFrom_indices_nodup [DecidableEq Symbol]
    {catalog : List (Star Symbol)}
    (start : Nat) (ws : List (Candidate Symbol catalog)) :
    ((censusFrom start ws).map Prod.fst).Nodup := by
  induction ws generalizing start with
  | nil =>
      exact List.nodup_nil
  | cons w ws ih =>
      cases h : output w with
      | none =>
          simpa [censusFrom,h] using ih (start+1)
      | some α =>
          simp only [censusFrom,h,List.map_cons]
          apply List.nodup_cons.mpr
          constructor
          · intro hm
            obtain ⟨item,hitem,heq⟩ := List.mem_map.mp hm
            have hbound := censusFrom_index_lower_bound
              (start+1) ws item hitem
            omega
          · exact ih (start+1)

/-- One output per successfully actualised candidate position. -/
theorem census_indices_nodup [DecidableEq Symbol]
    {catalog : List (Star Symbol)}
    (ws : List (Candidate Symbol catalog)) :
    ((census ws).map Prod.fst).Nodup :=
  censusFrom_indices_nodup 0 ws


/-- Every counted successful candidate is jointly correct. -/
theorem successful_candidate_correct [DecidableEq Symbol]
    {catalog : List (Star Symbol)}
    (ws : List (Candidate Symbol catalog))
    (w : Candidate Symbol catalog)
    (h : w ∈ successfulCandidates ws) :
    JointlyCorrect catalog w.certificate.diagram := by
  have hs : (output w).isSome = true :=
    (List.mem_filter.mp h).2
  cases ho : output w with
  | none =>
      simp [ho] at hs
  | some α =>
      exact (output_some_iff_correct w).mp ⟨α,ho⟩

/-- Jointly correct supplied candidates cannot disappear from the
    finite successful-candidate census. -/
theorem correct_candidate_counted [DecidableEq Symbol]
    {catalog : List (Star Symbol)}
    (ws : List (Candidate Symbol catalog))
    (w : Candidate Symbol catalog)
    (hmem : w ∈ ws)
    (hc : JointlyCorrect catalog w.certificate.diagram) :
    w ∈ successfulCandidates ws := by
  obtain ⟨α,ho⟩ := (output_some_iff_correct w).mpr hc
  apply List.mem_filter.mpr
  exact ⟨hmem, by simp [ho]⟩

end IndexedExecutionWitnesses
end TranscendentalSyntax
