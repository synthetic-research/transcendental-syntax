import TranscendentalSyntax.FiniteModel.DiscoveryOrder

/-!
# Well-formedness of complete discovery orders (Study 20)

The independent graph traversal of `DiscoveryOrder.lean` appends an occurrence
only when it is not already present and is a valid original vertex. This file
proves those conditions persist through an arbitrary discovery history.

The main theorem produces one list containing every original occurrence
*exactly once*, starting from the singleton root (in the sense of a
`Growth d [0] order` history).

The statement does not claim to have relabeled the stellar constellation or
built an actual `SpanningCertificate`; those remain separate obligations.
-/

namespace TranscendentalSyntax
namespace DiscoveryOrder

private theorem nodup_snoc :
    ∀ (xs : List Nat) (v : Nat),
      xs.Nodup → v ∉ xs → (xs ++ [v]).Nodup := by
  intro xs
  induction xs with
  | nil =>
      intro v _ _
      simp
  | cons a tail ih =>
      intro v hnod hfree
      have ha : a ∉ tail := (List.nodup_cons.mp hnod).1
      have htail : tail.Nodup := (List.nodup_cons.mp hnod).2
      have hvTail : v ∉ tail := by
        intro hv
        exact hfree (by simp [hv])
      have hneq : a ≠ v := by
        intro heq
        exact hfree (by simp [heq])
      have hnot : a ∉ tail ++ [v] := by
        intro hm
        rcases List.mem_append.mp hm with haTail | haLast
        · exact ha haTail
        · have heq : a = v := by simpa using haLast
          exact hneq heq
      simpa only [List.cons_append] using
        (List.nodup_cons.mpr ⟨hnot, ih v htail hvTail⟩)

/-- Each new vertex is distinct from every vertex previously discovered. -/
theorem nodup_growth (d : OccurrenceDiagram)
    {xs ys : List Nat}
    (h : Growth d xs ys) (hxs : xs.Nodup) : ys.Nodup := by
  induction h with
  | refl => exact hxs
  | append earlier parent child hp hf edge hb ih =>
      exact nodup_snoc _ _ ih hf

/-- All discovered labels remain bounded by the fixed original inventory. -/
theorem bounded_growth (d : OccurrenceDiagram)
    {xs ys : List Nat}
    (h : Growth d xs ys)
    (hxs : ∀ v ∈ xs, v < d.instances.length) :
    ∀ v ∈ ys, v < d.instances.length := by
  induction h with
  | refl => exact hxs
  | append earlier parent child hp hf edge hb ih =>
      intro v hv
      have hcase : v ∈ _ ∨ v ∈ [child] :=
        List.mem_append.mp hv
      rcases hcase with hold | hnew
      · exact ih v hold
      · have heq : v = child := by simpa using hnew
        subst v
        exact hb

private theorem connected_root_bounded (d : OccurrenceDiagram)
    (hc : OccurrenceGraph.Connected d) :
    0 < d.instances.length := by
  cases hinst : d.instances with
  | nil =>
      exact False.elim (hc.1 hinst)
  | cons a rest =>
      simp [hinst]

/-- A discovery history preserves its initial list as an exact prefix. -/
theorem growth_preserves_prefix (d : OccurrenceDiagram)
    {xs ys : List Nat} (h : Growth d xs ys) :
    ∃ suffix, ys = xs ++ suffix := by
  induction h with
  | refl =>
      exact ⟨[], by simp⟩
  | append earlier parent child hp hf edge hb ih =>
      obtain ⟨suffix, hprefix⟩ := ih
      refine ⟨suffix ++ [child], ?_⟩
      simp [hprefix, List.append_assoc]

/-- In particular, a complete discovery starting from [0]
    begins with the original root occurrence. -/
theorem growth_starts_at_root (d : OccurrenceDiagram)
    {order : List Nat} (h : Growth d [0] order) :
    ∃ suffix, order = 0 :: suffix := by
  obtain ⟨suffix, heq⟩ := growth_preserves_prefix d h
  exact ⟨suffix, by simpa using heq⟩

/-- Finite connected, well-indexed diagrams admit a root-first
    exploration that covers every original occurrence exactly once.
    Each later occurrence was appended by an edge from an earlier one,
    as recorded directly by the `Growth` certificate. -/
theorem exists_complete_nodup_order
    (d : OccurrenceDiagram)
    (hv : OccurrenceBounds.ValidIndices d)
    (hc : OccurrenceGraph.Connected d) :
    ∃ order : List Nat,
      Growth d [0] order ∧
      order.Nodup ∧
      (∀ v ∈ order, v < d.instances.length) ∧
      (∀ v, v < d.instances.length → v ∈ order) := by
  obtain ⟨order, history, coverage⟩ := exists_complete_order d hv hc
  have hroot : 0 < d.instances.length :=
    connected_root_bounded d hc
  have hseed : ∀ v ∈ ([0] : List Nat), v < d.instances.length := by
    intro v hv
    have heq : v = 0 := by simpa using hv
    subst v
    exact hroot
  exact ⟨order, history,
    nodup_growth d history (by decide),
    bounded_growth d history hseed, coverage⟩

end DiscoveryOrder
end TranscendentalSyntax
