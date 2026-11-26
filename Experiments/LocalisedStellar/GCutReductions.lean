import Experiments.LocalisedStellar.GExchangeWords

/-!
# The localised stellar model: the atomic merge and the thirteen cut reductions of G

**The atomic merge** (`cutMerge`). Cut the entry `p` of a generalised axiom `e₁` against the entry
`q` of a generalised axiom `e₂`. Their merge is both entry lists without the cut entries, in order,
with the variables of `e₁` doubled (`mergeRenL`), the cut variable of `e₂` sent to twice that of
`e₁`, and the other variables of `e₂` sent to odd numbers (`mergeRenR`). So the two cut variables
are identified, and the other variables are kept apart.
- **The atomic closure lemma** (`gAxiom_cutMerge`). When the two cut literals are dual, the merge is
  a generalised axiom: `GAxiom`'s conditions `index`, `positive` and `polar` hold. Two positive
  entries of the merged variable would put a second positive entry beside a positive cut entry
  (`GAxiom.not_two_positive`).
- **Its conclusion** (`sequent_cutMerge`) is the two conclusions without their cut formulas, in
  order, literally: the reduct of an axiom–axiom cut needs a cast, and no exchange.
- **The cut condition** (`lit_dual_iff`, `entries_dual`, `gAxiom_cutMerge_of_dual`). Two literals
  are dual exactly when their signs are opposite and their atom indices equal, so the duality of
  a cut between two axioms' conclusions gives the lemma's two hypotheses.

**The positional cut** (`GDeriv.cutAt`). The cut of `d₁ : ⊢ L₁` at position `k` against
`d₂ : ⊢ L₂` at position `l`, with `L₂[l] = L₁[k]^⊥`, concluding `L₁ ∖ k, L₂ ∖ l`: the cut-form
`cutForm` read over the two lists. G's `cut`, `par` and `tensor` act at position `0`; positions
make every case of the strategy a rule.

**Rules at a position** (`GDeriv.parAt`, `GDeriv.tensorAtL`, `GDeriv.tensorAtR`): `⅋` or `⊗` at
position `|X|`, each a block move to the front (`Coxeter.blockWord`, `Coxeter.swapWord_blockWord`),
the rule, and a block move back.

**The thirteen rules** (`GDeriv.CutRed`), at the root of a redex `cutAt d₁ k d₂ l`:
- the left commutations: `exchL` and `exchLCut` (an exchange of `d₁`, away from the cut formula or
  moving it), `parL`, `tensorLL` and `tensorLR` (`⅋` or `⊗` of `d₁`, the cut formula in its
  context);
- the mirror right commutations: `exchR`, `exchRCut`, `parR`, `tensorRL`, `tensorRR`;
- the key cases: `tensorPar` and `parTensor`, cutting the components;
- the axiom case: `axAx`, the merge of the two axioms, cast along `sequent_cutMerge`.

Each rule takes the side facts of its reduct (bounds, the duality of the new cut formulas, and the
list equation of its cast) as arguments; any proof does, by proof irrelevance. Exchange rules act
in range, and exchange positions in reducts are fixed by the rule, never chosen. Cut/cut
commutation and η-expansion are not rules.

**Reduction in context** (`GDeriv.Step`): a rule at the root, under any rule of G (`par`, `tensor`
on either side, `exch`, `cut` on either side), and along a cast. `GDeriv.Steps` is its reflexive
transitive closure.

Everything here is syntax: rules on derivations. The only ingredient beyond the rules is the merge
of two generalised axioms; nothing uses fusion, a net, execution or a correctness result. The
module imports `LocalisedStellar.GExchangeWords` only. Weak normalisation is in
`LocalisedStellar.GCutElimination`.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library. The calculus G is not in the sources.

**Precedent.** Girard, *Transcendental syntax IV*, §3.3, p. 11: for multiplicative proof nets with
arbitrary links, "normalising a cut amounts at replacing `⟨p₁, …, p_k, p⟩` and `⟨∼p, q₁, …, q_ℓ⟩`
… with `⟨p₁, …, p_k, q₁, …, q_ℓ⟩`", for constants, without variables and without proof. New here:
the variable classes of G's axioms, their merging along the cut, and the proof that the merge stays
in G.

**The proof** (#58 issuecomment-7177034257, the thirteen reductions and weak normalisation).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.GExchangeWords` and `LocalisedStellar.GeneralisedAxiomSyntax`, and the main
library's `CoxeterPresentation`, through their theorems.

**Changes from the research proofs.** The statements and proofs of the probes
`Probe/PolycategoryAtomicMerge.lean` and `Probe/PolycategoryCutReductionDefs.lean`, of branch
`research/c3-v0-multiplicative` at a415129, unchanged but for these:
- `blockWord` and `swapWord_blockWord`, about words alone, are in the main library's
  `CoxeterPresentation`, in the namespace `Coxeter`, by the role rule;
- the private `map_eraseIdx` is not ported: the model's `ListIso.map_eraseIdx` has its statement;
- two docstrings no longer cite research labels or sections, and three lines are rewrapped.

**Scope.** G's derivations with cut, and its thirteen rules; syntax only, with no `hMGU`. MLL
without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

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

/-- **The conclusion of the merge**: the two conclusions without their cut formulas, in order. -/
theorem sequent_cutMerge (e₁ e₂ : List GEntry) (p q : Nat) :
    GAxiom.sequent (cutMerge e₁ p e₂ q) =
      (GAxiom.sequent e₁).eraseIdx p ++ (GAxiom.sequent e₂).eraseIdx q := by
  simp only [GAxiom.sequent, cutMerge, List.map_append, List.map_map, ← ListIso.map_eraseIdx]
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

/-! ## The positional cut -/

section CutAt

/-- **A list split at a position.** -/
theorem take_getElem_drop {α : Type} {L : List α} {k : Nat} (hk : k < L.length) :
    L = L.take k ++ L[k] :: L.drop (k + 1) := by
  rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]

/-- **The cut at positions `k` and `l`**: the cut-form `cutForm`, read over the two lists. -/
def GDeriv.cutAt {L₁ L₂ : List Formula} (d₁ : GDeriv L₁) (k : Nat) (hk : k < L₁.length)
    (d₂ : GDeriv L₂) (l : Nat) (hl : l < L₂.length) (hd : L₂[l] = L₁[k].dual) :
    GDeriv (L₁.eraseIdx k ++ L₂.eraseIdx l) :=
  (cutForm L₁[k] (Ψ₁ := L₂.take l) (Ψ₂ := L₂.drop (l + 1)) (Δ₁ := L₁.take k)
    (Δ₂ := L₁.drop (k + 1)) (d₂.cast (by rw [← hd]; exact take_getElem_drop hl))
    (d₁.cast (take_getElem_drop hk))).cast
    (by rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ]
        simp only [List.append_assoc])

end CutAt

/-! ## Moves of blocks of positions, and the rules at a position -/

section AtPosition

theorem parAt_front (X : List Formula) (A B : Formula) (Y : List Formula) :
    Coxeter.swapWord (Coxeter.blockWord 0 X.length 2) (X ++ A :: B :: Y) = A :: B :: (X ++ Y) := by
  have h := Coxeter.swapWord_blockWord X Y [A, B] []
  simp only [List.length_nil, List.length_cons, List.nil_append] at h
  simpa using h

theorem front_back (C : Formula) (X Y : List Formula) :
    Coxeter.swapWord (Coxeter.blockWord 0 1 X.length) (C :: (X ++ Y)) = X ++ C :: Y := by
  have h := Coxeter.swapWord_blockWord [C] Y X []
  simp only [List.length_nil, List.length_singleton, List.nil_append] at h
  simpa using h

theorem tensorAtL_front (X : List Formula) (A : Formula) (Y : List Formula) :
    Coxeter.swapWord (Coxeter.blockWord 0 X.length 1) (X ++ A :: Y) = A :: (X ++ Y) := by
  have h := Coxeter.swapWord_blockWord X Y [A] []
  simp only [List.length_nil, List.length_singleton, List.nil_append] at h
  simpa using h

theorem tensorAtL_back (C : Formula) (X Y Z : List Formula) :
    Coxeter.swapWord (Coxeter.blockWord 0 1 X.length) (C :: ((X ++ Y) ++ Z)) =
      X ++ C :: (Y ++ Z) := by
  rw [List.append_assoc]
  exact front_back C X (Y ++ Z)

theorem tensorAtR_back (C : Formula) (X Y Z : List Formula) :
    Coxeter.swapWord (Coxeter.blockWord 0 (Y.length + 1) X.length) (C :: (Y ++ (X ++ Z))) =
      X ++ C :: (Y ++ Z) := by
  have h := Coxeter.swapWord_blockWord (C :: Y) Z X []
  simp only [List.length_nil, List.length_cons, List.nil_append] at h
  simpa using h

/-- **`⅋` at position `|X|`**: `A` and `B` moved to the front, `⅋`, and `A ⅋ B` moved back. -/
def GDeriv.parAt (X : List Formula) {A B : Formula} {Y : List Formula}
    (d : GDeriv (X ++ A :: B :: Y)) : GDeriv (X ++ .par A B :: Y) :=
  ((GDeriv.par ((d.exchWord (Coxeter.blockWord 0 X.length 2)).cast (parAt_front X A B Y))).exchWord
    (Coxeter.blockWord 0 1 X.length)).cast (front_back (.par A B) X Y)

/-- **`⊗` at position `|X|`, the left premise in place**: `A` moved to the front, `⊗` with `e`,
and `A ⊗ B` moved back. -/
def GDeriv.tensorAtL (X : List Formula) {A B : Formula} {Y Z : List Formula}
    (d : GDeriv (X ++ A :: Y)) (e : GDeriv (B :: Z)) : GDeriv (X ++ .tensor A B :: (Y ++ Z)) :=
  ((GDeriv.tensor ((d.exchWord (Coxeter.blockWord 0 X.length 1)).cast (tensorAtL_front X A Y))
      e).exchWord (Coxeter.blockWord 0 1 X.length)).cast (tensorAtL_back (.tensor A B) X Y Z)

/-- **`⊗` at position `|X|`, the right premise in place**: `B` moved to the front, `⊗` after `e`,
and `X` moved back before `A ⊗ B`. -/
def GDeriv.tensorAtR (X : List Formula) {A B : Formula} {Y Z : List Formula}
    (e : GDeriv (A :: Y)) (d : GDeriv (X ++ B :: Z)) : GDeriv (X ++ .tensor A B :: (Y ++ Z)) :=
  ((GDeriv.tensor e
      ((d.exchWord (Coxeter.blockWord 0 X.length 1)).cast (tensorAtL_front X B Z))).exchWord
    (Coxeter.blockWord 0 (Y.length + 1) X.length)).cast (tensorAtR_back (.tensor A B) X Y Z)

end AtPosition

/-! ## The thirteen rules -/

section Rules

/-- **One cut reduction at the root of a redex `cutAt d₁ k d₂ l`**: the thirteen rules. Each takes
the side facts of its reduct as arguments. -/
inductive GDeriv.CutRed : {L : List Formula} → GDeriv L → GDeriv L → Prop
  /-- An exchange of the left premise, away from the cut formula, passes below the cut. -/
  | exchL {L L₂ : List Formula} (d₁ : GDeriv L) (i : Nat) (hi : i + 1 < L.length) (k : Nat)
      (hk : k < (Coxeter.swapAt i L).length) (hki : k ≠ i ∧ k ≠ i + 1) (d₂ : GDeriv L₂) (l : Nat)
      (hl : l < L₂.length) (hd : L₂[l] = (Coxeter.swapAt i L)[k].dual)
      (hk' : k < L.length) (hd' : L₂[l] = L[k].dual)
      (h : Coxeter.swapAt (if i < k then i else i - 1) (L.eraseIdx k ++ L₂.eraseIdx l) =
        (Coxeter.swapAt i L).eraseIdx k ++ L₂.eraseIdx l) :
      CutRed (GDeriv.cutAt (d₁.exchAt i) k hk d₂ l hl hd)
        (((GDeriv.cutAt d₁ k hk' d₂ l hl hd').exchAt (if i < k then i else i - 1)).cast h)
  /-- An exchange of the left premise moving the cut formula: the cut at its other position. -/
  | exchLCut {L L₂ : List Formula} (d₁ : GDeriv L) (i : Nat) (hi : i + 1 < L.length) (k : Nat)
      (hk : k < (Coxeter.swapAt i L).length) (hki : k = i ∨ k = i + 1) (d₂ : GDeriv L₂) (l : Nat)
      (hl : l < L₂.length) (hd : L₂[l] = (Coxeter.swapAt i L)[k].dual)
      (hk' : (if k = i then i + 1 else i) < L.length)
      (hd' : L₂[l] = L[if k = i then i + 1 else i].dual)
      (h : L.eraseIdx (if k = i then i + 1 else i) ++ L₂.eraseIdx l =
        (Coxeter.swapAt i L).eraseIdx k ++ L₂.eraseIdx l) :
      CutRed (GDeriv.cutAt (d₁.exchAt i) k hk d₂ l hl hd)
        ((GDeriv.cutAt d₁ (if k = i then i + 1 else i) hk' d₂ l hl hd').cast h)
  /-- A `⅋` of the left premise, away from the cut formula, passes below the cut. -/
  | parL {A B : Formula} {Γ L₂ : List Formula} (d₁ : GDeriv (A :: B :: Γ)) (k : Nat)
      (hk : k + 1 < (Formula.par A B :: Γ).length) (d₂ : GDeriv L₂) (l : Nat)
      (hl : l < L₂.length) (hd : L₂[l] = (Formula.par A B :: Γ)[k + 1].dual)
      (hk' : k + 2 < (A :: B :: Γ).length) (hd' : L₂[l] = (A :: B :: Γ)[k + 2].dual) :
      CutRed (GDeriv.cutAt (.par d₁) (k + 1) hk d₂ l hl hd)
        (GDeriv.par (GDeriv.cutAt d₁ (k + 2) hk' d₂ l hl hd'))
  /-- A `⊗` of the left premise, the cut formula in the context of its left premise, passes below
  the cut; the cut's other formulas are then moved past the right premise's context. -/
  | tensorLL {A B : Formula} {Γa Γb L₂ : List Formula} (d₁a : GDeriv (A :: Γa))
      (d₁b : GDeriv (B :: Γb)) (k : Nat) (hka : k < Γa.length)
      (hk : k + 1 < (Formula.tensor A B :: (Γa ++ Γb)).length) (d₂ : GDeriv L₂) (l : Nat)
      (hl : l < L₂.length) (hd : L₂[l] = (Formula.tensor A B :: (Γa ++ Γb))[k + 1].dual)
      (hk' : k + 1 < (A :: Γa).length) (hd' : L₂[l] = (A :: Γa)[k + 1].dual)
      (h : Coxeter.swapWord
          (Coxeter.blockWord ((Γa.eraseIdx k).length + 1) (L₂.eraseIdx l).length Γb.length)
          (Formula.tensor A B :: ((Γa.eraseIdx k ++ L₂.eraseIdx l) ++ Γb)) =
        (Formula.tensor A B :: (Γa ++ Γb)).eraseIdx (k + 1) ++ L₂.eraseIdx l) :
      CutRed (GDeriv.cutAt (.tensor d₁a d₁b) (k + 1) hk d₂ l hl hd)
        (((GDeriv.tensor (GDeriv.cutAt d₁a (k + 1) hk' d₂ l hl hd') d₁b).exchWord
          (Coxeter.blockWord ((Γa.eraseIdx k).length + 1) (L₂.eraseIdx l).length Γb.length)).cast h)
  /-- A `⊗` of the left premise, the cut formula in the context of its right premise, passes below
  the cut. -/
  | tensorLR {A B : Formula} {Γa Γb L₂ : List Formula} (d₁a : GDeriv (A :: Γa))
      (d₁b : GDeriv (B :: Γb)) (k : Nat) (hka : Γa.length ≤ k)
      (hk : k + 1 < (Formula.tensor A B :: (Γa ++ Γb)).length) (d₂ : GDeriv L₂) (l : Nat)
      (hl : l < L₂.length) (hd : L₂[l] = (Formula.tensor A B :: (Γa ++ Γb))[k + 1].dual)
      (hk' : k - Γa.length + 1 < (B :: Γb).length)
      (hd' : L₂[l] = (B :: Γb)[k - Γa.length + 1].dual)
      (h : Formula.tensor A B :: (Γa ++ (Γb.eraseIdx (k - Γa.length) ++ L₂.eraseIdx l)) =
        (Formula.tensor A B :: (Γa ++ Γb)).eraseIdx (k + 1) ++ L₂.eraseIdx l) :
      CutRed (GDeriv.cutAt (.tensor d₁a d₁b) (k + 1) hk d₂ l hl hd)
        ((GDeriv.tensor d₁a (GDeriv.cutAt d₁b (k - Γa.length + 1) hk' d₂ l hl hd')).cast h)
  /-- An exchange of the right premise, away from the cut formula, passes below the cut. -/
  | exchR {L₁ L : List Formula} (d₁ : GDeriv L₁) (k : Nat) (hk : k < L₁.length) (d₂ : GDeriv L)
      (i : Nat) (hi : i + 1 < L.length) (l : Nat) (hl : l < (Coxeter.swapAt i L).length)
      (hli : l ≠ i ∧ l ≠ i + 1) (hd : (Coxeter.swapAt i L)[l] = L₁[k].dual)
      (hl' : l < L.length) (hd' : L[l] = L₁[k].dual)
      (h : Coxeter.swapAt ((L₁.eraseIdx k).length + (if i < l then i else i - 1))
          (L₁.eraseIdx k ++ L.eraseIdx l) = L₁.eraseIdx k ++ (Coxeter.swapAt i L).eraseIdx l) :
      CutRed (GDeriv.cutAt d₁ k hk (d₂.exchAt i) l hl hd)
        (((GDeriv.cutAt d₁ k hk d₂ l hl' hd').exchAt
          ((L₁.eraseIdx k).length + (if i < l then i else i - 1))).cast h)
  /-- An exchange of the right premise moving the cut formula: the cut at its other position. -/
  | exchRCut {L₁ L : List Formula} (d₁ : GDeriv L₁) (k : Nat) (hk : k < L₁.length) (d₂ : GDeriv L)
      (i : Nat) (hi : i + 1 < L.length) (l : Nat) (hl : l < (Coxeter.swapAt i L).length)
      (hli : l = i ∨ l = i + 1) (hd : (Coxeter.swapAt i L)[l] = L₁[k].dual)
      (hl' : (if l = i then i + 1 else i) < L.length)
      (hd' : L[if l = i then i + 1 else i] = L₁[k].dual)
      (h : L₁.eraseIdx k ++ L.eraseIdx (if l = i then i + 1 else i) =
        L₁.eraseIdx k ++ (Coxeter.swapAt i L).eraseIdx l) :
      CutRed (GDeriv.cutAt d₁ k hk (d₂.exchAt i) l hl hd)
        ((GDeriv.cutAt d₁ k hk d₂ (if l = i then i + 1 else i) hl' hd').cast h)
  /-- A `⅋` of the right premise, away from the cut formula, passes below the cut, at position
  `|L₁ ∖ k|`. -/
  | parR {C D : Formula} {L₁ Θ : List Formula} (d₁ : GDeriv L₁) (k : Nat) (hk : k < L₁.length)
      (d₂ : GDeriv (C :: D :: Θ)) (l : Nat) (hl : l + 1 < (Formula.par C D :: Θ).length)
      (hd : (Formula.par C D :: Θ)[l + 1] = L₁[k].dual)
      (hl' : l + 2 < (C :: D :: Θ).length) (hd' : (C :: D :: Θ)[l + 2] = L₁[k].dual) :
      CutRed (GDeriv.cutAt d₁ k hk (.par d₂) (l + 1) hl hd)
        (GDeriv.parAt (L₁.eraseIdx k) (GDeriv.cutAt d₁ k hk d₂ (l + 2) hl' hd'))
  /-- A `⊗` of the right premise, the cut formula in the context of its left premise, passes below
  the cut, at position `|L₁ ∖ k|`. -/
  | tensorRL {C D : Formula} {L₁ Θa Θb : List Formula} (d₁ : GDeriv L₁) (k : Nat)
      (hk : k < L₁.length) (d₂a : GDeriv (C :: Θa)) (d₂b : GDeriv (D :: Θb)) (l : Nat)
      (hla : l < Θa.length) (hl : l + 1 < (Formula.tensor C D :: (Θa ++ Θb)).length)
      (hd : (Formula.tensor C D :: (Θa ++ Θb))[l + 1] = L₁[k].dual)
      (hl' : l + 1 < (C :: Θa).length) (hd' : (C :: Θa)[l + 1] = L₁[k].dual)
      (h : L₁.eraseIdx k ++ Formula.tensor C D :: (Θa.eraseIdx l ++ Θb) =
        L₁.eraseIdx k ++ (Formula.tensor C D :: (Θa ++ Θb)).eraseIdx (l + 1)) :
      CutRed (GDeriv.cutAt d₁ k hk (.tensor d₂a d₂b) (l + 1) hl hd)
        ((GDeriv.tensorAtL (L₁.eraseIdx k) (GDeriv.cutAt d₁ k hk d₂a (l + 1) hl' hd') d₂b).cast h)
  /-- A `⊗` of the right premise, the cut formula in the context of its right premise, passes
  below the cut, at position `|L₁ ∖ k|`. -/
  | tensorRR {C D : Formula} {L₁ Θa Θb : List Formula} (d₁ : GDeriv L₁) (k : Nat)
      (hk : k < L₁.length) (d₂a : GDeriv (C :: Θa)) (d₂b : GDeriv (D :: Θb)) (l : Nat)
      (hla : Θa.length ≤ l) (hl : l + 1 < (Formula.tensor C D :: (Θa ++ Θb)).length)
      (hd : (Formula.tensor C D :: (Θa ++ Θb))[l + 1] = L₁[k].dual)
      (hl' : l - Θa.length + 1 < (D :: Θb).length)
      (hd' : (D :: Θb)[l - Θa.length + 1] = L₁[k].dual)
      (h : L₁.eraseIdx k ++ Formula.tensor C D :: (Θa ++ Θb.eraseIdx (l - Θa.length)) =
        L₁.eraseIdx k ++ (Formula.tensor C D :: (Θa ++ Θb)).eraseIdx (l + 1)) :
      CutRed (GDeriv.cutAt d₁ k hk (.tensor d₂a d₂b) (l + 1) hl hd)
        ((GDeriv.tensorAtR (L₁.eraseIdx k) d₂a
          (GDeriv.cutAt d₁ k hk d₂b (l - Θa.length + 1) hl' hd')).cast h)
  /-- **The key case `⊗` against `⅋`**: cut `C` against `C^⊥`, then `B` against `B^⊥`. -/
  | tensorPar {B C : Formula} {Γ Δ Θ : List Formula} (d₁a : GDeriv (B :: Γ))
      (d₁b : GDeriv (C :: Δ)) (d₂ : GDeriv (B.dual :: C.dual :: Θ))
      (hk : 0 < (Formula.tensor B C :: (Γ ++ Δ)).length)
      (hl : 0 < (Formula.par B.dual C.dual :: Θ).length)
      (hd : (Formula.par B.dual C.dual :: Θ)[0] = (Formula.tensor B C :: (Γ ++ Δ))[0].dual)
      (hk₁ : 0 < (C :: Δ).length) (hl₁ : 1 < (B.dual :: C.dual :: Θ).length)
      (hd₁ : (B.dual :: C.dual :: Θ)[1] = (C :: Δ)[0].dual)
      (hk₂ : 0 < (B :: Γ).length) (hl₂ : Δ.length < (Δ ++ B.dual :: Θ).length)
      (hd₂ : (Δ ++ B.dual :: Θ)[Δ.length] = (B :: Γ)[0].dual)
      (h : Γ ++ (Δ ++ B.dual :: Θ).eraseIdx Δ.length = (Γ ++ Δ) ++ Θ) :
      CutRed (GDeriv.cutAt (.tensor d₁a d₁b) 0 hk (.par d₂) 0 hl hd)
        ((GDeriv.cutAt d₁a 0 hk₂ (GDeriv.cutAt d₁b 0 hk₁ d₂ 1 hl₁ hd₁) Δ.length hl₂ hd₂).cast h)
  /-- **The key case `⅋` against `⊗`**: cut `B` against `B^⊥`, then `C` against `C^⊥`. -/
  | parTensor {B C : Formula} {Γ Θ Θ' : List Formula} (d₁ : GDeriv (B :: C :: Γ))
      (d₂a : GDeriv (B.dual :: Θ)) (d₂b : GDeriv (C.dual :: Θ'))
      (hk : 0 < (Formula.par B C :: Γ).length)
      (hl : 0 < (Formula.tensor B.dual C.dual :: (Θ ++ Θ')).length)
      (hd : (Formula.tensor B.dual C.dual :: (Θ ++ Θ'))[0] = (Formula.par B C :: Γ)[0].dual)
      (hk₁ : 0 < (B :: C :: Γ).length) (hl₁ : 0 < (B.dual :: Θ).length)
      (hd₁ : (B.dual :: Θ)[0] = (B :: C :: Γ)[0].dual)
      (hk₂ : 0 < (C :: (Γ ++ Θ)).length) (hl₂ : 0 < (C.dual :: Θ').length)
      (hd₂ : (C.dual :: Θ')[0] = (C :: (Γ ++ Θ))[0].dual)
      (h : (Γ ++ Θ) ++ Θ' = Γ ++ (Θ ++ Θ')) :
      CutRed (GDeriv.cutAt (.par d₁) 0 hk (.tensor d₂a d₂b) 0 hl hd)
        ((GDeriv.cutAt (GDeriv.cutAt d₁ 0 hk₁ d₂a 0 hl₁ hd₁) 0 hk₂ d₂b 0 hl₂ hd₂).cast h)
  /-- **The axiom case**: the merge of the two generalised axioms (`cutMerge`), read over the
  conclusion of the cut. -/
  | axAx (e₁ e₂ : List GEntry) (h₁ : GAxiom e₁) (h₂ : GAxiom e₂) (k l : Nat)
      (hk : k < (GAxiom.sequent e₁).length) (hl : l < (GAxiom.sequent e₂).length)
      (hd : (GAxiom.sequent e₂)[l] = ((GAxiom.sequent e₁)[k]).dual) :
      CutRed (GDeriv.cutAt (.ax e₁ h₁) k hk (.ax e₂ h₂) l hl hd)
        ((GDeriv.ax (cutMerge e₁ k e₂ l) (gAxiom_cutMerge_of_dual h₁ h₂ hk hl hd)).cast
          (sequent_cutMerge e₁ e₂ k l))

end Rules

/-! ## Reduction in context -/

section Context

/-- **One reduction step**: a rule at the root of a subderivation, in any context, and along a
cast. -/
inductive GDeriv.Step : {L : List Formula} → GDeriv L → GDeriv L → Prop
  | root {L : List Formula} {D D' : GDeriv L} : CutRed D D' → Step D D'
  | par {A B : Formula} {Γ : List Formula} {D D' : GDeriv (A :: B :: Γ)} :
      Step D D' → Step (.par D) (.par D')
  | tensorL {A B : Formula} {Γ Δ : List Formula} {D D' : GDeriv (A :: Γ)} (E : GDeriv (B :: Δ)) :
      Step D D' → Step (.tensor D E) (.tensor D' E)
  | tensorR {A B : Formula} {Γ Δ : List Formula} (D : GDeriv (A :: Γ)) {E E' : GDeriv (B :: Δ)} :
      Step E E' → Step (.tensor D E) (.tensor D E')
  | exch (Γ : List Formula) {A B : Formula} {Δ : List Formula} {D D' : GDeriv (Γ ++ A :: B :: Δ)} :
      Step D D' → Step (.exch Γ D) (.exch Γ D')
  | cutL {A : Formula} {Γ Δ : List Formula} {D D' : GDeriv (A :: Γ)} (E : GDeriv (A.dual :: Δ)) :
      Step D D' → Step (.cut D E) (.cut D' E)
  | cutR {A : Formula} {Γ Δ : List Formula} (D : GDeriv (A :: Γ)) {E E' : GDeriv (A.dual :: Δ)} :
      Step E E' → Step (.cut D E) (.cut D E')
  | cast {L L' : List Formula} (h : L = L') {D D' : GDeriv L} :
      Step D D' → Step (D.cast h) (D'.cast h)

/-- **Reduction sequences**: the reflexive-transitive closure of `GDeriv.Step` (core Lean has no
`ReflTransGen`). -/
inductive GDeriv.Steps {L : List Formula} : GDeriv L → GDeriv L → Prop
  | refl (D : GDeriv L) : Steps D D
  | tail {D D' D'' : GDeriv L} : Steps D D' → Step D' D'' → Steps D D''

end Context

end TranscendentalSyntax.MLL.LocalisedStellar
