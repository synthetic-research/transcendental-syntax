import TranscendentalSyntax.FiniteModel.ReindexedLinks

/-!
# Parent-before-child ordering for discovery indices

The generated stellar tree assigns fresh occurrences the next integer
index. We show that the explicit discovery reindexing does the same:
appending a previously absent child at the end allocates the index
equal to the old discovery-list length; previously discovered parent
positions remain unchanged and are strictly smaller.

These are exact list-index invariants needed to compile ray traces into
TreeGeneration.CertifiedTree, not yet that compilation itself.
-/

namespace TranscendentalSyntax
namespace FiniteReindexing

/-- Extending an order cannot change the first position of a vertex
    that was already present. -/
theorem position_append_stable
    (xs ys : List Nat) (old : Nat) (hmem : old ∈ xs) :
    position (xs ++ ys) old = position xs old := by
  induction xs with
  | nil => cases hmem
  | cons x tail ih =>
      by_cases heq : old = x
      · simp [position, heq]
      · have htail : old ∈ tail := by
          simpa [heq] using hmem
        simp [position, heq, ih htail]

/-- A newly appended occurrence takes the next unused ordinal. -/
theorem position_snoc_fresh
    (xs : List Nat) (child : Nat) (hfresh : child ∉ xs) :
    position (xs ++ [child]) child = some xs.length := by
  induction xs with
  | nil => simp [position]
  | cons x tail ih =>
      have hx : child ≠ x := by
        intro heq
        exact hfresh (by simp [heq])
      have ht : child ∉ tail := by
        intro hm
        exact hfresh (by simp [hm])
      simpa [position, hx] using congrArg (Option.map Nat.succ) (ih ht)

/-- Every successful position lookup points inside the current list. -/
theorem position_in_bounds (xs : List Nat)
    (old index : Nat) (h : position xs old = some index) :
    index < xs.length := by
  have hread := position_sound xs old index h
  by_cases hb : index < xs.length
  · exact hb
  · have hnone : xs[index]? = none := by
      simp [List.getElem?_eq_none, hb]
    rw [hnone] at hread
    cases hread

/-- Every original parent in a discovered prefix is assigned an index
    strictly before the newly appended child. This needs no connectedness
    or source compatibility: those are provided by the ray trace. -/
theorem parent_before_new_child
    (xs : List Nat) (parent child : Nat)
    (hparent : parent ∈ xs) (hfresh : child ∉ xs) :
    ∃ i,
      position (xs ++ [child]) parent = some i ∧
      position (xs ++ [child]) child = some xs.length ∧
      i < xs.length := by
  obtain ⟨i, hi⟩ := position_complete xs parent hparent
  refine ⟨i, ?_, position_snoc_fresh xs child hfresh, ?_⟩
  · exact (position_append_stable xs [child] parent hparent).trans hi
  · exact position_in_bounds xs parent i hi

end FiniteReindexing
end TranscendentalSyntax
