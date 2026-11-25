import Probe.PolycategoryGenAxioms

/-!
# Probe (research only, #58 C3): the atomic closure lemma for generalised axioms (P0)

Package P0 of the static-composition design (`lit/static-composition-design.md` §2). Every result
is [Lean].

**The merge** (`cutMerge`). Cut the entry `p` of a generalised axiom `e₁` against the entry `q` of a
generalised axiom `e₂`. Their merge is both entry lists without the cut entries, in order, with
- the variables of `e₁` doubled (`mergeRenL`);
- the cut variable `z₂` of `e₂` sent to `2 * z₁`, where `z₁` is the cut variable of `e₁`, and the
  other variables of `e₂` sent to odd numbers (`mergeRenR`).

So the two cut variables are identified, and the other variables are kept apart.

**The atomic closure lemma** (`gAxiom_cutMerge`). When the two cut literals are dual, the merge is a
generalised axiom: it satisfies `GAxiom`'s three conditions `index`, `positive` and `polar`.
- `index`: a variable of the merge comes from one side, or it is the merged cut variable, whose
  entries on both sides have the cut atom.
- `positive`: on each side it is inherited. Across, two positive entries of the merged variable
  would put a second positive entry next to the positive cut entry, in `e₁` or in `e₂`
  (`GAxiom.not_two_positive`).
- `polar`: `e₁`'s polar pair survives unless its variable is `z₁`. Then the entry of `z₁` of the
  sign opposite to the cut entry survives, and it is completed either by an entry of `z₂` of the
  cut entry's sign or by `e₂`'s own polar pair, whose variable is then not `z₂`.

**The conclusion of the merge** (`sequent_cutMerge`) is the two conclusions without their cut
formulas, in order, as a literal equality: the reduct of an axiom–axiom cut needs a cast only, no
exchange.

**The cut condition** (`lit_dual_iff`, `entries_dual`). Two literals are dual exactly when their
signs are opposite and their atom indices are equal. So the duality hypothesis of a cut between the
conclusions of two axioms gives the two hypotheses of the lemma.

**Precedent.** Girard, *Transcendental syntax IV*, §3.3, p. 11: for multiplicative proof nets with
arbitrary links, "normalising a cut amounts at replacing `⟨p₁, …, p_k, p⟩` and `⟨∼p, q₁, …, q_ℓ⟩`
… with `⟨p₁, …, p_k, q₁, …, q_ℓ⟩`", for constants, without variables and without proof. New here:
the variable classes of G's axioms, their merging along the cut, and the proof that the merge stays
in G. Each hypothesis is necessary (the design's §2.4): without equal atoms `index` fails, and with
equal signs `positive` or `polar` fails.

Scope: generalised axioms as in `Probe/PolycategoryGenAxioms.lean`, unchanged. No execution, no
`hMGU`, no net.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

/-! ## The merge -/

section Merge

/-- **The left renaming of the merge**: variables doubled. -/
def mergeRenL (c : GEntry) : GEntry := (c.1, c.2.1, 2 * c.2.2)

/-- **The right renaming of the merge**: the cut variable `z₂` of the right axiom goes to `2 * z₁`,
the others to odd numbers. -/
def mergeRenR (z₁ z₂ : Nat) (c : GEntry) : GEntry :=
  (c.1, c.2.1, if c.2.2 = z₂ then 2 * z₁ else 2 * c.2.2 + 1)

/-- **The merge of `e₁` and `e₂` along the cut of `e₁[p]` with `e₂[q]`**: both lists without the
cut entries, the cut variable of `e₂` identified with that of `e₁`, the other variables kept
apart. -/
def cutMerge (e₁ : List GEntry) (p : Nat) (e₂ : List GEntry) (q : Nat) : List GEntry :=
  (e₁.eraseIdx p).map mergeRenL ++
    (e₂.eraseIdx q).map (mergeRenR (e₁.getD p (true, 0, 0)).2.2 (e₂.getD q (true, 0, 0)).2.2)

end Merge

/-! ## The atomic closure lemma -/

section Closure

private theorem mem_eraseIdx_of_ne {l : List GEntry} {k : Nat} {x : GEntry} (hx : x ∈ l)
    (hk : k < l.length) (hne : x ≠ l[k]) : x ∈ l.eraseIdx k := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact List.mem_eraseIdx_iff_getElem.mpr ⟨i, hi, fun h => hne (by subst h; rfl), rfl⟩

/-- **Two entries of a generalised axiom at different positions, with one variable, are not both
positive.** -/
theorem GAxiom.not_two_positive {e : List GEntry} (h : GAxiom e) {i j : Nat} (hi : i < e.length)
    (hj : j < e.length) (hij : i ≠ j) (hv : e[i].2.2 = e[j].2.2) (hb : e[i].1 = true)
    (hb' : e[j].1 = true) : False := by
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact List.pairwise_iff_getElem.mp h.positive i j hi hj hlt hv hb hb'
  · exact List.pairwise_iff_getElem.mp h.positive j i hj hi hlt hv.symm hb' hb

/-- **The atomic closure lemma**: the merge of two generalised axioms along a cut of dual literals
is a generalised axiom. -/
theorem gAxiom_cutMerge {e₁ e₂ : List GEntry} (h₁ : GAxiom e₁) (h₂ : GAxiom e₂) {p q : Nat}
    (hp : p < e₁.length) (hq : q < e₂.length)
    (hs : e₂[q].1 = !e₁[p].1) (hi : e₂[q].2.1 = e₁[p].2.1) :
    GAxiom (cutMerge e₁ p e₂ q) := by
  have g₁ : e₁.getD p (true, 0, 0) = e₁[p] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
  have g₂ : e₂.getD q (true, 0, 0) = e₂[q] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
  unfold cutMerge
  rw [g₁, g₂]
  have m₁ : ∀ {x}, x ∈ e₁.eraseIdx p → x ∈ e₁ := fun hx => List.mem_of_mem_eraseIdx hx
  have m₂ : ∀ {x}, x ∈ e₂.eraseIdx q → x ∈ e₂ := fun hx => List.mem_of_mem_eraseIdx hx
  refine ⟨?_, ?_, ?_⟩
  · -- one atom per variable
    intro c hc c' hc' hv
    simp only [List.mem_append, List.mem_map] at hc hc'
    rcases hc with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> rcases hc' with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · simp only [mergeRenL] at hv ⊢
      exact h₁.index x (m₁ hx) y (m₁ hy) (by omega)
    · simp only [mergeRenL, mergeRenR] at hv ⊢
      split at hv
      · rename_i hy2
        have e₁' := h₁.index x (m₁ hx) e₁[p] (List.getElem_mem hp) (by omega)
        have e₂' := h₂.index y (m₂ hy) e₂[q] (List.getElem_mem hq) hy2
        omega
      · omega
    · simp only [mergeRenL, mergeRenR] at hv ⊢
      split at hv
      · rename_i hx2
        have e₁' := h₁.index y (m₁ hy) e₁[p] (List.getElem_mem hp) (by omega)
        have e₂' := h₂.index x (m₂ hx) e₂[q] (List.getElem_mem hq) hx2
        omega
      · omega
    · simp only [mergeRenR] at hv ⊢
      split at hv <;> split at hv
      · rename_i hx2 hy2
        have e₁' := h₂.index x (m₂ hx) e₂[q] (List.getElem_mem hq) hx2
        have e₂' := h₂.index y (m₂ hy) e₂[q] (List.getElem_mem hq) hy2
        omega
      · omega
      · omega
      · exact h₂.index x (m₂ hx) y (m₂ hy) (by omega)
  · -- positive at most once
    refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · refine List.pairwise_map.2 ((h₁.positive.sublist (List.eraseIdx_sublist _ _)).imp ?_)
      intro c c' h hv hb hb'
      exact h (by simp only [mergeRenL] at hv; omega) hb hb'
    · refine List.pairwise_map.2 ((h₂.positive.sublist (List.eraseIdx_sublist _ _)).imp ?_)
      intro c c' h hv hb hb'
      refine h ?_ hb hb'
      simp only [mergeRenR] at hv
      split at hv <;> split at hv <;> omega
    · intro c hc c' hc' hv hb hb'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc'
      simp only [mergeRenL, mergeRenR] at hv hb hb'
      split at hv
      · rename_i hy2
        obtain ⟨i, hi', hip, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 hx
        obtain ⟨j, hj', hjq, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 hy
        cases hsg : e₁[p].1
        · rw [hsg] at hs
          exact GAxiom.not_two_positive h₂ hj' hq hjq hy2 hb' hs
        · exact GAxiom.not_two_positive h₁ hi' hp hip (by omega) hb hsg
      · omega
  · -- a polar pair
    obtain ⟨i₁, w₁, hT₁, hF₁⟩ := h₁.polar
    by_cases hw₁ : w₁ = e₁[p].2.2
    · -- the entry at `z₁` of the sign opposite to the cut entry's survives on the left
      have hx₀ : ((!e₁[p].1), i₁, w₁) ∈ e₁.eraseIdx p := by
        refine mem_eraseIdx_of_ne ?_ hp ?_
        · cases e₁[p].1
          · exact hT₁
          · exact hF₁
        · intro h
          have := congrArg Prod.fst h
          cases hc : e₁[p].1 <;> simp [hc] at this
      have hia : i₁ = e₁[p].2.1 :=
        h₁.index _ (m₁ hx₀) _ (List.getElem_mem hp) hw₁
      by_cases hy : ∃ y ∈ e₂, y.1 = e₁[p].1 ∧ y.2.2 = e₂[q].2.2
      · obtain ⟨y, hy₂, hys, hyv⟩ := hy
        have hyq : y ∈ e₂.eraseIdx q := by
          refine mem_eraseIdx_of_ne hy₂ hq fun h => ?_
          rw [h, hs] at hys
          cases hc : e₁[p].1 <;> simp [hc] at hys
        have hya : y.2.1 = e₁[p].2.1 := by
          rw [← hi]
          exact h₂.index _ hy₂ _ (List.getElem_mem hq) hyv
        have hL : ((!e₁[p].1), e₁[p].2.1, 2 * e₁[p].2.2) ∈
            (e₁.eraseIdx p).map mergeRenL ++
              (e₂.eraseIdx q).map (mergeRenR e₁[p].2.2 e₂[q].2.2) :=
          List.mem_append_left _ (List.mem_map.2 ⟨_, hx₀, by simp [mergeRenL, hia, hw₁]⟩)
        have hR : (e₁[p].1, e₁[p].2.1, 2 * e₁[p].2.2) ∈
            (e₁.eraseIdx p).map mergeRenL ++
              (e₂.eraseIdx q).map (mergeRenR e₁[p].2.2 e₂[q].2.2) :=
          List.mem_append_right _ (List.mem_map.2 ⟨_, hyq, by simp [mergeRenR, hya, hyv, hys]⟩)
        refine ⟨e₁[p].2.1, 2 * e₁[p].2.2, ?_, ?_⟩
        · cases hc : e₁[p].1
          · rw [hc] at hL; exact hL
          · rw [hc] at hR; exact hR
        · cases hc : e₁[p].1
          · rw [hc] at hR; exact hR
          · rw [hc] at hL; exact hL
      · -- the polar variable of `e₂` is not its cut variable, so its pair survives
        obtain ⟨i₂, w₂, hT₂, hF₂⟩ := h₂.polar
        have hw₂ : w₂ ≠ e₂[q].2.2 := by
          intro h
          apply hy
          cases hc : e₁[p].1
          · exact ⟨_, hF₂, rfl, h⟩
          · exact ⟨_, hT₂, rfl, h⟩
        refine ⟨i₂, 2 * w₂ + 1, List.mem_append_right _ (List.mem_map.2 ⟨(true, i₂, w₂),
            mem_eraseIdx_of_ne hT₂ hq fun h => hw₂ (congrArg (·.2.2) h), by simp [mergeRenR, hw₂]⟩),
          List.mem_append_right _ (List.mem_map.2 ⟨(false, i₂, w₂),
            mem_eraseIdx_of_ne hF₂ hq fun h => hw₂ (congrArg (·.2.2) h), by simp [mergeRenR, hw₂]⟩)⟩
    · refine ⟨i₁, 2 * w₁, List.mem_append_left _ (List.mem_map.2 ⟨(true, i₁, w₁),
          mem_eraseIdx_of_ne hT₁ hp fun h => hw₁ (congrArg (·.2.2) h), rfl⟩),
        List.mem_append_left _ (List.mem_map.2 ⟨(false, i₁, w₁),
          mem_eraseIdx_of_ne hF₁ hp fun h => hw₁ (congrArg (·.2.2) h), rfl⟩)⟩

end Closure

/-! ## The conclusion of the merge, and the cut condition -/

section Conclusion

/-- **The cut condition on literals is exactly duality**: opposite signs, equal atom indices. -/
theorem lit_dual_iff (s s' : Bool) (i i' : Nat) :
    lit s' i' = (lit s i).dual ↔ s' = !s ∧ i' = i := by
  cases s <;> cases s' <;> simp [lit, Formula.dual]

private theorem map_eraseIdx {α β : Type} (f : α → β) :
    ∀ (l : List α) (k : Nat), (l.eraseIdx k).map f = (l.map f).eraseIdx k
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, k + 1 => by simp [List.eraseIdx, map_eraseIdx f l k]

/-- **The conclusion of the merge**: the two conclusions without their cut formulas, in order. -/
theorem sequent_cutMerge (e₁ e₂ : List GEntry) (p q : Nat) :
    GAxiom.sequent (cutMerge e₁ p e₂ q) =
      (GAxiom.sequent e₁).eraseIdx p ++ (GAxiom.sequent e₂).eraseIdx q := by
  simp only [GAxiom.sequent, cutMerge, List.map_append, List.map_map, ← map_eraseIdx]
  rfl

/-- **The cut condition between the conclusions of two axioms gives it on the entries**: the cut
positions are positions of the entries, the signs are opposite and the atom indices equal. -/
theorem entries_dual {e₁ e₂ : List GEntry} {k l : Nat} (hk : k < (GAxiom.sequent e₁).length)
    (hl : l < (GAxiom.sequent e₂).length)
    (hd : (GAxiom.sequent e₂)[l] = ((GAxiom.sequent e₁)[k]).dual) :
    ∃ (hk' : k < e₁.length) (hl' : l < e₂.length),
      e₂[l].1 = !e₁[k].1 ∧ e₂[l].2.1 = e₁[k].2.1 := by
  have hk' : k < e₁.length := by rwa [gSequent_length] at hk
  have hl' : l < e₂.length := by rwa [gSequent_length] at hl
  refine ⟨hk', hl', ?_⟩
  simp only [GAxiom.sequent, List.getElem_map] at hd
  exact (lit_dual_iff _ _ _ _).1 hd

/-- **The merge of two axioms along a cut between their conclusions is an axiom**: the atomic
closure lemma, with the cut condition on the conclusions. -/
theorem gAxiom_cutMerge_of_dual {e₁ e₂ : List GEntry} (h₁ : GAxiom e₁) (h₂ : GAxiom e₂) {k l : Nat}
    (hk : k < (GAxiom.sequent e₁).length) (hl : l < (GAxiom.sequent e₂).length)
    (hd : (GAxiom.sequent e₂)[l] = ((GAxiom.sequent e₁)[k]).dual) :
    GAxiom (cutMerge e₁ k e₂ l) :=
  have h := entries_dual hk hl hd
  gAxiom_cutMerge h₁ h₂ h.1 h.2.1 h.2.2.1 h.2.2.2

end Conclusion

end TranscendentalSyntax.MLL.ProbeMultiplicative
