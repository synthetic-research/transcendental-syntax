import TranscendentalSyntax.LocalYeoGraphs

/-!
# Locally coloured graphs up to the order of their edges

A `CGraph` lists its edges, and its traversals name edges by position. A permutation of the list
matches the positions (`exists_index_map_of_perm`), and moves traversals along the matching
(`CGraph.moveDart`), keeping their ends and colours and keeping distinct edges distinct. So
reachability in `G \ v` (`CGraph.reachAvoid_of_perm`) and splitting in the form `SplitsAt`
(`CGraph.splitsAt_of_perm`) depend only on which edges the graph has, not on their order.

**Sources and labels.** [derived] throughout. The graphs of Di Guardia, Laurent, Tortora de Falco
and Vaux Auclair (arXiv:2603.03262v1, §2.1) have finite sets of edges, so the invariance is
implicit there; these lemmas bridge `LocalYeoGraphs`' presentation of edges as a list.
-/

namespace TranscendentalSyntax.MLL.LocalYeo

/-- The matching of positions, on `Nat`. -/
private theorem exists_nat_index_map {α : Type} {l l' : List α} (h : l.Perm l') :
    ∃ φ : Nat → Nat, (∀ i, i < l.length → φ i < l'.length) ∧
      (∀ i j, i < l.length → j < l.length → φ i = φ j → i = j) ∧
      ∀ i, i < l.length → l'[φ i]? = l[i]? := by
  induction h with
  | nil => exact ⟨id, fun _ h => h, fun _ _ _ _ h => h, fun _ _ => rfl⟩
  | cons x _ ih =>
      obtain ⟨φ, hb, hinj, hval⟩ := ih
      refine ⟨fun i => if i = 0 then 0 else φ (i - 1) + 1, ?_, ?_, ?_⟩
      · intro i hi
        simp only [List.length_cons] at hi ⊢
        by_cases hi0 : i = 0
        · simp only [hi0, ite_true]
          omega
        · simp only [hi0, ite_false]
          have := hb (i - 1) (by omega)
          omega
      · intro i j hi hj hij
        simp only [List.length_cons] at hi hj
        by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;>
          simp only [hi0, hj0, ite_true, ite_false] at hij
        · omega
        · omega
        · omega
        · have := hinj (i - 1) (j - 1) (by omega) (by omega) (by omega)
          omega
      · intro i hi
        simp only [List.length_cons] at hi
        by_cases hi0 : i = 0
        · subst hi0
          rfl
        · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
          simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, List.getElem?_cons_succ]
          exact hval k (by omega)
  | swap x y l =>
      refine ⟨fun i => match i with | 0 => 1 | 1 => 0 | k + 2 => k + 2, ?_, ?_, ?_⟩
      · intro i hi
        simp only [List.length_cons] at hi ⊢
        rcases i with _ | _ | k <;> simp
        all_goals omega
      · intro i j _ _ hij
        rcases i with _ | _ | k <;> rcases j with _ | _ | m <;> simp at hij ⊢
        all_goals omega
      · intro i _
        rcases i with _ | _ | k <;> simp
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨φ₁, hb₁, hinj₁, hval₁⟩ := ih₁
      obtain ⟨φ₂, hb₂, hinj₂, hval₂⟩ := ih₂
      exact ⟨fun i => φ₂ (φ₁ i), fun i hi => hb₂ _ (hb₁ i hi),
        fun i j hi hj hij => hinj₁ i j hi hj (hinj₂ _ _ (hb₁ i hi) (hb₁ j hj) hij),
        fun i hi => (hval₂ _ (hb₁ i hi)).trans (hval₁ i hi)⟩

/-- **A permutation of a list matches its positions**: an injective map of positions that keeps the
entries. -/
theorem exists_index_map_of_perm {α : Type} {l l' : List α} (h : l.Perm l') :
    ∃ φ : Fin l.length → Fin l'.length, (∀ i j, φ i = φ j → i = j) ∧ ∀ i, l'[φ i] = l[i] := by
  obtain ⟨φ, hb, hinj, hval⟩ := exists_nat_index_map h
  refine ⟨fun i => ⟨φ i.1, hb i.1 i.2⟩,
    fun i j hij => Fin.ext (hinj i.1 j.1 i.2 j.2 (congrArg Fin.val hij)), fun i => ?_⟩
  have := hval i.1 i.2
  rw [List.getElem?_eq_getElem (hb i.1 i.2), List.getElem?_eq_getElem i.2] at this
  simpa using this

namespace CGraph

/-- **A traversal moved along a map of positions** `φ`, from the edges of `G` to those of `H`. -/
def moveDart {V : Type} {G H : CGraph V} (φ : Fin G.length → Fin H.length) (d : G.Dart) :
    H.Dart :=
  (φ d.1, d.2)

section Move

variable {V : Type} {G H : CGraph V} {φ : Fin G.length → Fin H.length}
  (hφ : ∀ i, H[φ i] = G[i])
include hφ

theorem tail_moveDart (d : G.Dart) : H.tail (moveDart φ d) = G.tail d := by
  simp only [moveDart, tail, hφ]

theorem head_moveDart (d : G.Dart) : H.head (moveDart φ d) = G.head d := by
  simp only [moveDart, head, hφ]

theorem tailColour_moveDart (d : G.Dart) : H.tailColour (moveDart φ d) = G.tailColour d := by
  simp only [moveDart, tailColour, hφ]

theorem headColour_moveDart (d : G.Dart) : H.headColour (moveDart φ d) = G.headColour d := by
  simp only [moveDart, headColour, hφ]

/-- A walk in `G \ v`, moved edge by edge, is one in `H \ v`. -/
theorem ReachAvoid.move {v a b : V} (h : G.ReachAvoid v a b) : H.ReachAvoid v a b := by
  induction h with
  | refl hu => exact .refl hu
  | step d htd hhd _ ih =>
      have := ReachAvoid.step (moveDart φ d) (by rw [tail_moveDart hφ]; exact htd)
        (by rw [head_moveDart hφ]; exact hhd) (by rw [head_moveDart hφ]; exact ih)
      rwa [tail_moveDart hφ] at this

end Move

/-- **Reachability in `G \ v` depends only on the edges, not on their order.** -/
theorem reachAvoid_of_perm {V : Type} {G H : CGraph V} (h : G.Perm H) {v x y : V} :
    G.ReachAvoid v x y → H.ReachAvoid v x y := by
  obtain ⟨φ, -, hφ⟩ := exists_index_map_of_perm h
  exact ReachAvoid.move hφ

/-- **`SplitsAt` depends only on the edges, not on their order**: two edges of `H` at `v` move
back to two distinct edges of `G` at `v`, with the same colours and ends. -/
theorem splitsAt_of_perm {V : Type} {G H : CGraph V} (h : G.Perm H) {v : V} :
    G.SplitsAt v → H.SplitsAt v := by
  intro hs d d' htd htd' hne hcol hr
  obtain ⟨ψ, hinj, hψ⟩ := exists_index_map_of_perm h.symm
  refine hs (moveDart ψ d) (moveDart ψ d') (by rw [tail_moveDart hψ]; exact htd)
    (by rw [tail_moveDart hψ]; exact htd') (fun he => hne (hinj _ _ he))
    (by rw [tailColour_moveDart hψ, tailColour_moveDart hψ]; exact hcol) ?_
  rw [head_moveDart hψ, head_moveDart hψ]
  exact reachAvoid_of_perm h.symm hr

end CGraph

end TranscendentalSyntax.MLL.LocalYeo
