import TranscendentalSyntax.CellDerivationMoves
import TranscendentalSyntax.CellDerivationCommutation
import TranscendentalSyntax.CoxeterPresentation

/-!
# Cell derivations: the exchange layer (Theorem X)

Two derivations of one conclusion, placed at an apart placement, have the same erasure exactly
when the exchange moves relate them (`exchangeLayer`, and `CDeriv.erase_eq_iff_xequiv` with Fact
C). This is Theorem X of the proof identity for cell derivations (#58, C3), for any cell
signature. The moves are the Coxeter moves (M3a) and an exchange of two context positions moving
past ⅋ or ⊗ (M3b). A placed cell keeps its cell's own conclusion order, so no exchange into an
axiom (M3c) is needed.

- **Exchanges under erasure** (`CDeriv.erase_exchAt`, `CDeriv.cellsAt_exchAt`,
  `CDeriv.erase_exchWord`). Erasing an exchange exchanges the naming, as `cellsAt` does.
- **Erasures** (`CDeriv.cells_erase`, `CDeriv.erase_of`). An erasure has the derivation's cells,
  and derives its placement (Lemma E).
- **Soundness** (`CDeriv.XEquiv.erase_eq`). Each exchange move keeps the erasure at every naming.
- **Fact C in context** (`CDeriv.exchWord_congr`, and Lemma W, `CDeriv.exchWord_congr_of_action`).
  Coxeter-equivalent words of exchanges are exchange-equivalent.
- **Words through the rules** (`CDeriv.par_exchWord`, `CDeriv.tensor_exchWord_left`,
  `CDeriv.tensor_exchWord_right`), by (M3b), letter by letter.
- **Theorem X\*** (`CDeriv.xequiv_of_erase`): the design's Appendix A, with its corrections. The
  induction is on the first derivation and, when that is not an exchange, on the second.
  - Namings are apart. Apartness passes to the premises, and makes the naming of an axiom Nodup.
  - An exchange at the first root joins the word; one at the second root is cancelled by the
    involution move.
  - Two axioms with one erasure are equal, and the word fixes their naming, so it acts trivially.
  - At two ⅋ or two ⊗ at one root, each premise has a word to the other premise's naming
    (`Coxeter.exists_word`). At ⊗, the premises' namings are permutations of each other because
    equal o-derivations determine their apart placements (`ODeriv.Of.perm_of_apart`). The words
    pass the rule by (M3b) and give a word with the action of the given one, and Fact C
    concludes.

Casts go through `XEquivH`, the exchange equivalence across a list equality.

**Sources and labels.** The route is Appendix A of the design (`lit/proof-identity-design.md`)
[derived there], used instead of the canonical forms of `lit/a2-exchange-v2.md` §§3–5. Fact C is
`Coxeter.presentation` [Lean].
-/

namespace TranscendentalSyntax.MLL.CellNets

variable {S : CellSig}

/-! ## Words acting on lists -/

section Words

variable {α : Type}

/-- An exchange inside the first `g` entries, read on the split at `g`. -/
private theorem cswapAt_take_drop {j g : Nat} {l : List α} (hj : j + 1 < g) (hg : g ≤ l.length) :
    (Coxeter.swapAt j l).take g = Coxeter.swapAt j (l.take g) ∧
      (Coxeter.swapAt j l).drop g = l.drop g := by
  have e : Coxeter.swapAt j l = Coxeter.swapAt j (l.take g) ++ l.drop g := by
    conv => lhs; rw [← List.take_append_drop g l]
    exact Coxeter.swapAt_append_of_lt _ (by simp; omega)
  have hl : (Coxeter.swapAt j (l.take g)).length = g := by
    rw [Coxeter.length_swapAt, List.length_take]
    omega
  rw [e]
  exact ⟨List.take_left' hl, List.drop_left' hl⟩

/-- An exchange after the first `g` entries, read on the split at `g`. -/
private theorem cswapAt_take_drop_add {j g : Nat} {l : List α} (hg : g ≤ l.length) :
    (Coxeter.swapAt (g + j) l).take g = l.take g ∧
      (Coxeter.swapAt (g + j) l).drop g = Coxeter.swapAt j (l.drop g) := by
  have hl : (l.take g).length = g := by
    rw [List.length_take]
    omega
  have e : Coxeter.swapAt (g + j) l = l.take g ++ Coxeter.swapAt j (l.drop g) := by
    have := Coxeter.swapAt_append_shift (l.take g) j (l.drop g)
    rw [hl, List.take_append_drop, Nat.add_comm] at this
    exact this
  rw [e]
  exact ⟨List.take_left' hl, List.drop_left' hl⟩

end Words

/-! ## Casts and exchanges -/

private theorem CDeriv.heq_cast {L L' : List Formula} (h : L = L') (d : CDeriv S L) :
    HEq (d.cast h) d := by
  subst h
  rfl

private theorem CDeriv.exchAt_of_lt {L : List Formula} {i : Nat} (h : i + 1 < L.length)
    (d : CDeriv S L) :
    d.exchAt i = (CDeriv.exch (L.take i) (d.cast (Coxeter.take_append_getElem h).symm)).cast
      (Coxeter.swapAt_eq_take_append h).symm := by
  unfold CDeriv.exchAt
  rw [dite_eq_left h]

private theorem CDeriv.exchAt_of_le {L : List Formula} {i : Nat} (h : L.length ≤ i + 1)
    (d : CDeriv S L) : d.exchAt i = d.cast (Coxeter.swapAt_of_length_le h).symm := by
  unfold CDeriv.exchAt
  rw [dite_eq_right (by omega)]

private theorem CDeriv.exch_heq {Γ₁ Γ₂ : List Formula} {A₁ A₂ B₁ B₂ : Formula}
    {Δ₁ Δ₂ : List Formula} {d₁ : CDeriv S (Γ₁ ++ A₁ :: B₁ :: Δ₁)}
    {d₂ : CDeriv S (Γ₂ ++ A₂ :: B₂ :: Δ₂)} (hΓ : Γ₁ = Γ₂) (hA : A₁ = A₂) (hB : B₁ = B₂)
    (hΔ : Δ₁ = Δ₂) (h : HEq d₁ d₂) : HEq (CDeriv.exch Γ₁ d₁) (CDeriv.exch Γ₂ d₂) := by
  subst hΓ hA hB hΔ
  cases h
  rfl

/-- **The exchange rule is `exchAt` at the length of its prefix.** -/
private theorem CDeriv.exchAt_heq_exch {Γ : List Formula} {A B : Formula} {Δ : List Formula}
    (d : CDeriv S (Γ ++ A :: B :: Δ)) : HEq (d.exchAt Γ.length) (CDeriv.exch Γ d) := by
  have hlt : Γ.length + 1 < (Γ ++ A :: B :: Δ).length := by simp
  rw [CDeriv.exchAt_of_lt hlt]
  refine (CDeriv.heq_cast _ _).trans (CDeriv.exch_heq ?_ ?_ ?_ ?_ (CDeriv.heq_cast _ _))
  · exact List.take_left
  · simp
  · simp
  · simp

private theorem CDeriv.exchAt_congr {L L' : List Formula} {d : CDeriv S L} {d' : CDeriv S L'}
    (i : Nat) (hL : L = L') (h : HEq d d') : HEq (d.exchAt i) (d'.exchAt i) := by
  subst hL
  cases h
  rfl

private theorem CDeriv.exchWord_congr_heq {L L' : List Formula} {d : CDeriv S L}
    {d' : CDeriv S L'} (V : Coxeter.Word) (hL : L = L') (h : HEq d d') :
    HEq (d.exchWord V) (d'.exchWord V) := by
  subst hL
  cases h
  rfl

private theorem CDeriv.exchWord_append (U V : Coxeter.Word) {L : List Formula} (d : CDeriv S L) :
    HEq (d.exchWord (U ++ V)) ((d.exchWord V).exchWord U) := by
  induction U with
  | nil => rfl
  | cons i U ih => exact CDeriv.exchAt_congr i (Coxeter.swapWord_append U V L) ih

/-! ## Erasure, and the cells of an exchange -/

private theorem CDeriv.erase_cast {L L' : List Formula} (h : L = L') (d : CDeriv S L)
    (ws : List Addr) : (d.cast h).erase ws = d.erase ws := by
  subst h
  rfl

/-- **Erasing an exchange** exchanges the naming. -/
theorem CDeriv.erase_exchAt {L : List Formula} (d : CDeriv S L) (i : Nat) (ws : List Addr)
    (h : ws.length = L.length) : (d.exchAt i).erase ws = d.erase (Coxeter.swapAt i ws) := by
  by_cases hi : i + 1 < L.length
  · rw [CDeriv.exchAt_of_lt hi, CDeriv.erase_cast]
    show (d.cast _).erase (swapAt (L.take i).length ws) = _
    rw [CDeriv.erase_cast, List.length_take, Nat.min_eq_left (by omega), swapAt_eq_coxeter]
  · rw [CDeriv.exchAt_of_le (by omega), CDeriv.erase_cast, Coxeter.swapAt_of_length_le (by omega)]

/-- **The cells of an exchange** are those of its premise, at the exchanged addresses. -/
theorem CDeriv.cellsAt_exchAt {L : List Formula} (d : CDeriv S L) (i : Nat) (ws : List Addr)
    (h : ws.length = L.length) : (d.exchAt i).cellsAt ws = d.cellsAt (Coxeter.swapAt i ws) := by
  by_cases hi : i + 1 < L.length
  · rw [CDeriv.exchAt_of_lt hi, CDeriv.cellsAt_cast, CDeriv.cellsAt_exch, CDeriv.cellsAt_cast,
      List.length_take, Nat.min_eq_left (by omega), swapAt_eq_coxeter]
  · rw [CDeriv.exchAt_of_le (by omega), CDeriv.cellsAt_cast,
      Coxeter.swapAt_of_length_le (by omega)]

/-- Erasing a word of exchanges, named by the word's image of a naming. -/
theorem CDeriv.erase_exchWord {L : List Formula} (d : CDeriv S L) (V : Coxeter.Word)
    (ws : List Addr) (h : ws.length = L.length) :
    (d.exchWord V).erase (Coxeter.swapWord V ws) = d.erase ws := by
  induction V with
  | nil => rfl
  | cons i V ih =>
      show ((d.exchWord V).exchAt i).erase (Coxeter.swapAt i (Coxeter.swapWord V ws)) = _
      rw [CDeriv.erase_exchAt (d.exchWord V) i _ (by simp [h]), Coxeter.swapAt_swapAt, ih]

/-- **An erasure has the derivation's cells**, when the placement has the conclusion's length. -/
theorem CDeriv.cells_erase : ∀ {Γ : List Formula} (d : CDeriv S Γ) (ws : List Addr),
    ws.length = Γ.length → (d.erase ws).cells = d.cellsAt ws
  | _, .ax _, _, _ => rfl
  | _, .par _, [], h => by simp at h
  | _, .par d, w :: ws, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      exact CDeriv.cells_erase d _ (by simp [h])
  | _, .tensor _ _, [], h => by simp at h
  | _, .tensor (Γ := Γ₁) (Δ := Γ₂) d₁ d₂, w :: ws, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.length_append] at h
      show (d₁.erase _).cells ++ (d₂.erase _).cells = _
      rw [CDeriv.cells_erase d₁ _ (by simp; omega), CDeriv.cells_erase d₂ _ (by simp; omega)]
      rfl
  | _, .exch Γ₀ (A := A) (B := B) (Δ := Δ) d, ws, h =>
      CDeriv.cells_erase d _ (by rw [length_swapAt, h]; simp)

/-- **An erasure derives its placement** (Lemma E). -/
theorem CDeriv.erase_of : ∀ {Γ : List Formula} (d : CDeriv S Γ) (ws : List Addr),
    ws.length = Γ.length → (d.erase ws).Of (Γ.zip ws)
  | _, .ax c, ws, h => ODeriv.Of.ax c ws h
  | _, .par _, [], h => by simp at h
  | _, .par (A := A) (B := B) (Γ := Γ) d, w :: ws, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      exact ODeriv.Of.par (CDeriv.erase_of d (w.child .l :: w.child .r :: ws) (by simp [h]))
  | _, .tensor _ _, [], h => by simp at h
  | _, .tensor (A := A) (B := B) (Γ := Γ₁) (Δ := Γ₂) d₁ d₂, w :: ws, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.length_append] at h
      have h₁ := CDeriv.erase_of d₁ (w.child .l :: ws.take Γ₁.length) (by simp; omega)
      have h₂ := CDeriv.erase_of d₂ (w.child .r :: ws.drop Γ₁.length) (by simp; omega)
      rw [List.zip_cons_cons, zip_append_take_drop Γ₁ Γ₂ ws (by omega)]
      exact ODeriv.Of.tensor h₁ h₂
  | _, .exch Γ₀ (A := A) (B := B) (Δ := Δ) d, ws, h => by
      have hl' : (swapAt Γ₀.length ws).length = (Γ₀ ++ A :: B :: Δ).length := by
        rw [length_swapAt, h]
        simp
      have hz : (Γ₀ ++ A :: B :: Δ).zip (swapAt Γ₀.length ws) =
          swapAt Γ₀.length ((Γ₀ ++ B :: A :: Δ).zip ws) := by
        rw [← swapAt_append Γ₀ B A Δ, zip_swapAt _ _ _ h.symm]
      have hp : ((Γ₀ ++ A :: B :: Δ).zip (swapAt Γ₀.length ws)).Perm
          ((Γ₀ ++ B :: A :: Δ).zip ws) :=
        hz ▸ swapAt_perm _ _
      exact ODeriv.Of.perm (CDeriv.erase_of d _ hl') hp

/-! ## Soundness: the exchange moves keep the erasure -/

/-- **Each exchange move keeps the erasure**, at every naming of the right length (v2's
Proposition S, without (M3c)). -/
theorem CDeriv.XEquiv.erase_eq {L : List Formula} {d d' : CDeriv S L} (h : CDeriv.XEquiv d d') :
    ∀ ws : List Addr, ws.length = L.length → d.erase ws = d'.erase ws := by
  induction h with
  | refl => intro _ _; rfl
  | symm _ ih => intro ws hl; exact (ih ws hl).symm
  | trans _ _ ih₁ ih₂ => intro ws hl; exact (ih₁ ws hl).trans (ih₂ ws hl)
  | invol i d =>
      intro ws hl
      rw [CDeriv.erase_cast, CDeriv.erase_exchAt (d.exchAt i) i ws (by simp [hl]),
        CDeriv.erase_exchAt d i _ (by simp [hl]), Coxeter.swapAt_swapAt]
  | braid i hi d =>
      intro ws hl
      simp only [Coxeter.length_swapAt] at hl
      rw [CDeriv.erase_cast, CDeriv.erase_exchAt ((d.exchAt i).exchAt (i + 1)) i ws (by simp [hl]),
        CDeriv.erase_exchAt (d.exchAt i) (i + 1) _ (by simp [hl]),
        CDeriv.erase_exchAt d i _ (by simp [hl]),
        CDeriv.erase_exchAt ((d.exchAt (i + 1)).exchAt i) (i + 1) ws (by simp [hl]),
        CDeriv.erase_exchAt (d.exchAt (i + 1)) i _ (by simp [hl]),
        CDeriv.erase_exchAt d (i + 1) _ (by simp [hl]),
        Coxeter.swapAt_braid i ws (by omega)]
  | far i j hij d =>
      intro ws hl
      simp only [Coxeter.length_swapAt] at hl
      rw [CDeriv.erase_cast, CDeriv.erase_exchAt (d.exchAt j) i ws (by simp [hl]),
        CDeriv.erase_exchAt d j _ (by simp [hl]),
        CDeriv.erase_exchAt (d.exchAt i) j ws (by simp [hl]),
        CDeriv.erase_exchAt d i _ (by simp [hl]),
        Coxeter.swapAt_far hij]
  | par j d =>
      intro ws hl
      match ws, hl with
      | w :: ws, hl =>
          simp only [List.length_cons, Coxeter.length_swapAt, Nat.add_right_cancel_iff] at hl
          rw [CDeriv.erase_cast, CDeriv.erase_exchAt (CDeriv.par d) (j + 1) _ (by simp [hl])]
          show ODeriv.par w (((d.exchAt (j + 2)).cast _).erase _) = _
          rw [CDeriv.erase_cast, CDeriv.erase_exchAt d (j + 2) _ (by simp [hl])]
          rfl
  | @tensorL A B Γ Δ j hj d₁ d₂ =>
      intro ws hl
      match ws, hl with
      | w :: ws, hl =>
          simp only [List.length_cons, Coxeter.length_swapAt, List.length_append,
            Nat.add_right_cancel_iff] at hl
          rw [CDeriv.erase_cast, CDeriv.erase_exchAt (CDeriv.tensor d₁ d₂) (j + 1) _
            (by simp [hl])]
          show ODeriv.tensor w (((d₁.exchAt (j + 1)).cast _).erase
              (w.child .l :: ws.take (Coxeter.swapAt j Γ).length))
              (d₂.erase (w.child .r :: ws.drop (Coxeter.swapAt j Γ).length)) =
            ODeriv.tensor w (d₁.erase (w.child .l :: (Coxeter.swapAt j ws).take Γ.length))
              (d₂.erase (w.child .r :: (Coxeter.swapAt j ws).drop Γ.length))
          obtain ⟨e₁, e₂⟩ := cswapAt_take_drop (l := ws) hj (by omega)
          rw [Coxeter.length_swapAt, CDeriv.erase_cast,
            CDeriv.erase_exchAt d₁ (j + 1) _ (by simp; omega), e₁, e₂]
          rfl
  | @tensorR A B Γ Δ j d₁ d₂ =>
      intro ws hl
      match ws, hl with
      | w :: ws, hl =>
          simp only [List.length_cons, List.length_append, Coxeter.length_swapAt,
            Nat.add_right_cancel_iff] at hl
          rw [CDeriv.erase_cast, CDeriv.erase_exchAt (CDeriv.tensor d₁ d₂) (Γ.length + 1 + j) _
            (by simp [hl])]
          have e : Coxeter.swapAt (Γ.length + 1 + j) (w :: ws) =
              w :: Coxeter.swapAt (Γ.length + j) ws := by
            rw [Nat.add_right_comm]
            rfl
          rw [e]
          show ODeriv.tensor w (d₁.erase (w.child .l :: ws.take Γ.length))
              (((d₂.exchAt (j + 1)).cast _).erase (w.child .r :: ws.drop Γ.length)) =
            ODeriv.tensor w (d₁.erase (w.child .l :: (Coxeter.swapAt (Γ.length + j) ws).take
                Γ.length))
              (d₂.erase (w.child .r :: (Coxeter.swapAt (Γ.length + j) ws).drop Γ.length))
          obtain ⟨e₁, e₂⟩ := cswapAt_take_drop_add (j := j) (l := ws) (g := Γ.length) (by omega)
          rw [CDeriv.erase_cast, CDeriv.erase_exchAt d₂ (j + 1) _ (by simp; omega), e₁, e₂]
          rfl
  | congrPar _ ih =>
      intro ws hl
      match ws, hl with
      | w :: ws, hl =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
          show ODeriv.par w _ = ODeriv.par w _
          rw [ih _ (by simp [hl])]
  | @congrTensor A B Γ Δ d₁ d₁' d₂ d₂' _ _ ih₁ ih₂ =>
      intro ws hl
      match ws, hl with
      | w :: ws, hl =>
          simp only [List.length_cons, Nat.add_right_cancel_iff, List.length_append] at hl
          show ODeriv.tensor w _ _ = ODeriv.tensor w _ _
          rw [ih₁ _ (by simp; omega), ih₂ _ (by simp; omega)]
  | @congrExch L i d d' _ ih =>
      intro ws hl
      simp only [Coxeter.length_swapAt] at hl
      rw [CDeriv.erase_exchAt d i ws hl, CDeriv.erase_exchAt d' i ws hl,
        ih _ (by simp [hl])]

/-! ## Exchange equivalence across a list equality -/

/-- `XEquiv` between derivations of equal lists: the first one cast to the second one's list. -/
private def CDeriv.XEquivH {L L' : List Formula} (d : CDeriv S L) (d' : CDeriv S L') : Prop :=
  ∃ h : L = L', CDeriv.XEquiv (d.cast h) d'

private theorem CDeriv.XEquivH.refl {L : List Formula} (d : CDeriv S L) : CDeriv.XEquivH d d :=
  ⟨rfl, .refl d⟩

private theorem CDeriv.XEquivH.symm {L L' : List Formula} {d : CDeriv S L} {d' : CDeriv S L'}
    (h : CDeriv.XEquivH d d') : CDeriv.XEquivH d' d := by
  obtain ⟨e, h⟩ := h
  subst e
  exact ⟨rfl, h.symm⟩

private theorem CDeriv.XEquivH.trans {L L' L'' : List Formula} {d : CDeriv S L}
    {d' : CDeriv S L'} {d'' : CDeriv S L''} (h₁ : CDeriv.XEquivH d d')
    (h₂ : CDeriv.XEquivH d' d'') : CDeriv.XEquivH d d'' := by
  obtain ⟨e₁, h₁⟩ := h₁
  obtain ⟨e₂, h₂⟩ := h₂
  subst e₁ e₂
  exact ⟨rfl, h₁.trans h₂⟩

private theorem CDeriv.XEquivH.of_heq {L L' : List Formula} {d : CDeriv S L} {d' : CDeriv S L'}
    (hL : L = L') (h : HEq d d') : CDeriv.XEquivH d d' := by
  subst hL
  cases h
  exact .refl d

/-- A move whose right side is cast. -/
private theorem CDeriv.XEquivH.of_cast {L L' : List Formula} {d : CDeriv S L} {d' : CDeriv S L'}
    {e : L' = L} (h : CDeriv.XEquiv d (d'.cast e)) : CDeriv.XEquivH d d' := by
  subst e
  exact ⟨rfl, h⟩

private theorem CDeriv.XEquivH.par {A B A' B' : Formula} {Γ Γ' : List Formula}
    {d : CDeriv S (A :: B :: Γ)} {d' : CDeriv S (A' :: B' :: Γ')} (h : CDeriv.XEquivH d d') :
    CDeriv.XEquivH (CDeriv.par d) (CDeriv.par d') := by
  obtain ⟨e, h⟩ := h
  cases e
  exact ⟨rfl, .congrPar h⟩

private theorem CDeriv.XEquivH.tensor {A B A' B' : Formula} {Γ Δ Γ' Δ' : List Formula}
    {d₁ : CDeriv S (A :: Γ)} {d₁' : CDeriv S (A' :: Γ')} {d₂ : CDeriv S (B :: Δ)}
    {d₂' : CDeriv S (B' :: Δ')} (h₁ : CDeriv.XEquivH d₁ d₁') (h₂ : CDeriv.XEquivH d₂ d₂') :
    CDeriv.XEquivH (CDeriv.tensor d₁ d₂) (CDeriv.tensor d₁' d₂') := by
  obtain ⟨e₁, h₁⟩ := h₁
  obtain ⟨e₂, h₂⟩ := h₂
  cases e₁
  cases e₂
  exact ⟨rfl, .congrTensor h₁ h₂⟩

private theorem CDeriv.XEquivH.exchAt {L L' : List Formula} {d : CDeriv S L} {d' : CDeriv S L'}
    (i : Nat) (h : CDeriv.XEquivH d d') : CDeriv.XEquivH (d.exchAt i) (d'.exchAt i) := by
  obtain ⟨e, h⟩ := h
  subst e
  exact ⟨rfl, .congrExch i h⟩

private theorem CDeriv.XEquivH.exchWord {L L' : List Formula} {d : CDeriv S L}
    {d' : CDeriv S L'} (V : Coxeter.Word) (h : CDeriv.XEquivH d d') :
    CDeriv.XEquivH (d.exchWord V) (d'.exchWord V) := by
  induction V with
  | nil => exact h
  | cons i V ih => exact ih.exchAt i

/-! ## Fact C in context (Lemma W) -/

private theorem CDeriv.xequivH_exchWord_of_move {L : List Formula} (d : CDeriv S L)
    {V V' : Coxeter.Word} (h : Coxeter.Move L.length V V') :
    CDeriv.XEquivH (d.exchWord V) (d.exchWord V') := by
  cases h with
  | invol u v i _ =>
      have core : CDeriv.XEquivH (((d.exchWord v).exchAt i).exchAt i) (d.exchWord v) :=
        ⟨_, .invol i (d.exchWord v)⟩
      exact ((CDeriv.XEquivH.of_heq (Coxeter.swapWord_append _ _ _)
        (CDeriv.exchWord_append u (i :: i :: v) d)).trans (core.exchWord u)).trans
        (CDeriv.XEquivH.of_heq (Coxeter.swapWord_append _ _ _)
          (CDeriv.exchWord_append u v d)).symm
  | braid u v i hi =>
      have core : CDeriv.XEquivH ((((d.exchWord v).exchAt i).exchAt (i + 1)).exchAt i)
          ((((d.exchWord v).exchAt (i + 1)).exchAt i).exchAt (i + 1)) :=
        ⟨_, .braid i (by rw [Coxeter.length_swapWord]; exact hi) (d.exchWord v)⟩
      exact ((CDeriv.XEquivH.of_heq (Coxeter.swapWord_append _ _ _)
        (CDeriv.exchWord_append u (i :: (i + 1) :: i :: v) d)).trans (core.exchWord u)).trans
        (CDeriv.XEquivH.of_heq (Coxeter.swapWord_append _ _ _)
          (CDeriv.exchWord_append u ((i + 1) :: i :: (i + 1) :: v) d)).symm
  | far u v i j hij =>
      have core : CDeriv.XEquivH (((d.exchWord v).exchAt j).exchAt i)
          (((d.exchWord v).exchAt i).exchAt j) :=
        ⟨_, .far i j hij (d.exchWord v)⟩
      exact ((CDeriv.XEquivH.of_heq (Coxeter.swapWord_append _ _ _)
        (CDeriv.exchWord_append u (i :: j :: v) d)).trans (core.exchWord u)).trans
        (CDeriv.XEquivH.of_heq (Coxeter.swapWord_append _ _ _)
          (CDeriv.exchWord_append u (j :: i :: v) d)).symm

private theorem CDeriv.xequivH_exchWord_of_equiv {L : List Formula} (d : CDeriv S L)
    {V V' : Coxeter.Word} (h : Coxeter.Equiv L.length V V') :
    CDeriv.XEquivH (d.exchWord V) (d.exchWord V') := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | move hm => exact CDeriv.xequivH_exchWord_of_move d hm

/-- **Coxeter-equivalent words of exchanges are exchange-equivalent**, by (M3a) in context. -/
theorem CDeriv.exchWord_congr {L : List Formula} (d : CDeriv S L) {V V' : Coxeter.Word}
    (h : Coxeter.Equiv L.length V V') :
    CDeriv.XEquiv ((d.exchWord V).cast (Coxeter.Equiv.swapWord_eq h (Nat.le_refl _)))
      (d.exchWord V') := by
  obtain ⟨_, h'⟩ := CDeriv.xequivH_exchWord_of_equiv d h
  exact h'

/-- **Lemma W** (Fact C in context): words acting inside the conclusion with the same action are
exchange-equivalent. -/
theorem CDeriv.exchWord_congr_of_action (hC : Coxeter.Presentation) {L : List Formula}
    (d : CDeriv S L) {V V' : Coxeter.Word} (hV : Coxeter.Letters L.length V)
    (hV' : Coxeter.Letters L.length V')
    (h : Coxeter.swapWord V (List.range L.length) = Coxeter.swapWord V' (List.range L.length)) :
    CDeriv.XEquiv ((d.exchWord V).cast (Coxeter.swapWord_eq_of_action h)) (d.exchWord V') :=
  CDeriv.exchWord_congr d (hC L.length V V' hV hV' h)

/-! ## Words through ⅋ and ⊗, by (M3b) -/

private theorem CDeriv.par_exchWordH {A B : Formula} {Γ : List Formula}
    (d : CDeriv S (A :: B :: Γ)) : ∀ (W : Coxeter.Word)
      (h : Coxeter.swapWord (W.map (· + 2)) (A :: B :: Γ) = A :: B :: Coxeter.swapWord W Γ),
      CDeriv.XEquivH (CDeriv.par ((d.exchWord (W.map (· + 2))).cast h))
        ((CDeriv.par d).exchWord (W.map (· + 1)))
  | [], _ => CDeriv.XEquivH.refl _
  | j :: W, h => by
      have h' : Coxeter.swapWord (W.map (· + 2)) (A :: B :: Γ) = A :: B :: Coxeter.swapWord W Γ :=
        Coxeter.swapWord_append_shift [A, B] W Γ
      have ih := CDeriv.par_exchWordH d W h'
      have e : (d.exchWord ((j :: W).map (· + 2))).cast h =
          (((d.exchWord (W.map (· + 2))).cast h').exchAt (j + 2)).cast
            (Coxeter.swapAt_cons₂ j A B (Coxeter.swapWord W Γ)) :=
        eq_of_heq ((CDeriv.heq_cast _ _).trans ((CDeriv.exchAt_congr (j + 2) h'
          (CDeriv.heq_cast _ _).symm).trans (CDeriv.heq_cast _ _).symm))
      rw [e]
      exact (CDeriv.XEquivH.of_cast (CDeriv.XEquiv.par j _)).trans (ih.exchAt (j + 1))

private theorem CDeriv.tensor_exchWord_leftH {A B : Formula} {Γ Δ : List Formula}
    (d₁ : CDeriv S (A :: Γ)) (d₂ : CDeriv S (B :: Δ)) : ∀ (W : Coxeter.Word),
      Coxeter.Letters Γ.length W →
      ∀ (h : Coxeter.swapWord (W.map (· + 1)) (A :: Γ) = A :: Coxeter.swapWord W Γ),
      CDeriv.XEquivH (CDeriv.tensor ((d₁.exchWord (W.map (· + 1))).cast h) d₂)
        ((CDeriv.tensor d₁ d₂).exchWord (W.map (· + 1)))
  | [], _, _ => CDeriv.XEquivH.refl _
  | j :: W, hW, h => by
      have hW' : Coxeter.Letters Γ.length W := fun a ha => hW a (List.mem_cons_of_mem _ ha)
      have h' : Coxeter.swapWord (W.map (· + 1)) (A :: Γ) = A :: Coxeter.swapWord W Γ :=
        Coxeter.swapWord_cons_shift A W Γ
      have ih := CDeriv.tensor_exchWord_leftH d₁ d₂ W hW' h'
      have e : (d₁.exchWord ((j :: W).map (· + 1))).cast h =
          (((d₁.exchWord (W.map (· + 1))).cast h').exchAt (j + 1)).cast
            (Coxeter.swapAt_cons j A (Coxeter.swapWord W Γ)) :=
        eq_of_heq ((CDeriv.heq_cast _ _).trans ((CDeriv.exchAt_congr (j + 1) h'
          (CDeriv.heq_cast _ _).symm).trans (CDeriv.heq_cast _ _).symm))
      rw [e]
      have hj : j + 1 < (Coxeter.swapWord W Γ).length := by
        rw [Coxeter.length_swapWord]
        exact hW j (List.mem_cons_self ..)
      exact (CDeriv.XEquivH.of_cast (CDeriv.XEquiv.tensorL j hj _ d₂)).trans (ih.exchAt (j + 1))

private theorem CDeriv.tensor_exchWord_rightH {A B : Formula} {Γ Δ : List Formula}
    (d₁ : CDeriv S (A :: Γ)) (d₂ : CDeriv S (B :: Δ)) : ∀ (W : Coxeter.Word)
      (h : Coxeter.swapWord (W.map (· + 1)) (B :: Δ) = B :: Coxeter.swapWord W Δ),
      CDeriv.XEquivH (CDeriv.tensor d₁ ((d₂.exchWord (W.map (· + 1))).cast h))
        ((CDeriv.tensor d₁ d₂).exchWord (W.map (Γ.length + 1 + ·)))
  | [], _ => CDeriv.XEquivH.refl _
  | j :: W, h => by
      have h' : Coxeter.swapWord (W.map (· + 1)) (B :: Δ) = B :: Coxeter.swapWord W Δ :=
        Coxeter.swapWord_cons_shift B W Δ
      have ih := CDeriv.tensor_exchWord_rightH d₁ d₂ W h'
      have e : (d₂.exchWord ((j :: W).map (· + 1))).cast h =
          (((d₂.exchWord (W.map (· + 1))).cast h').exchAt (j + 1)).cast
            (Coxeter.swapAt_cons j B (Coxeter.swapWord W Δ)) :=
        eq_of_heq ((CDeriv.heq_cast _ _).trans ((CDeriv.exchAt_congr (j + 1) h'
          (CDeriv.heq_cast _ _).symm).trans (CDeriv.heq_cast _ _).symm))
      rw [e]
      exact (CDeriv.XEquivH.of_cast (CDeriv.XEquiv.tensorR j d₁ _)).trans
        (ih.exchAt (Γ.length + 1 + j))

/-- **A word through ⅋**, by (M3b): letters at least `2` above the rule are letters shifted down
by one below it. -/
theorem CDeriv.par_exchWord {A B : Formula} {Γ : List Formula} (d : CDeriv S (A :: B :: Γ))
    (W : Coxeter.Word)
    (h₁ : Coxeter.swapWord (W.map (· + 2)) (A :: B :: Γ) = A :: B :: Coxeter.swapWord W Γ)
    (h₂ : Formula.par A B :: Coxeter.swapWord W Γ =
      Coxeter.swapWord (W.map (· + 1)) (Formula.par A B :: Γ)) :
    CDeriv.XEquiv ((CDeriv.par ((d.exchWord (W.map (· + 2))).cast h₁)).cast h₂)
      ((CDeriv.par d).exchWord (W.map (· + 1))) := by
  obtain ⟨_, h⟩ := CDeriv.par_exchWordH d W h₁
  exact h

/-- **A word through the left premise of ⊗**, by (M3b): letters inside the left context keep
their place. -/
theorem CDeriv.tensor_exchWord_left {A B : Formula} {Γ Δ : List Formula} (d₁ : CDeriv S (A :: Γ))
    (d₂ : CDeriv S (B :: Δ)) (W : Coxeter.Word) (hW : Coxeter.Letters Γ.length W)
    (h₁ : Coxeter.swapWord (W.map (· + 1)) (A :: Γ) = A :: Coxeter.swapWord W Γ)
    (h₂ : Formula.tensor A B :: (Coxeter.swapWord W Γ ++ Δ) =
      Coxeter.swapWord (W.map (· + 1)) (Formula.tensor A B :: (Γ ++ Δ))) :
    CDeriv.XEquiv ((CDeriv.tensor ((d₁.exchWord (W.map (· + 1))).cast h₁) d₂).cast h₂)
      ((CDeriv.tensor d₁ d₂).exchWord (W.map (· + 1))) := by
  obtain ⟨_, h⟩ := CDeriv.tensor_exchWord_leftH d₁ d₂ W hW h₁
  exact h

/-- **A word through the right premise of ⊗**, by (M3b): letters are shifted by the left context's
length. -/
theorem CDeriv.tensor_exchWord_right {A B : Formula} {Γ Δ : List Formula} (d₁ : CDeriv S (A :: Γ))
    (d₂ : CDeriv S (B :: Δ)) (W : Coxeter.Word)
    (h₁ : Coxeter.swapWord (W.map (· + 1)) (B :: Δ) = B :: Coxeter.swapWord W Δ)
    (h₂ : Formula.tensor A B :: (Γ ++ Coxeter.swapWord W Δ) =
      Coxeter.swapWord (W.map (Γ.length + 1 + ·)) (Formula.tensor A B :: (Γ ++ Δ))) :
    CDeriv.XEquiv ((CDeriv.tensor d₁ ((d₂.exchWord (W.map (· + 1))).cast h₁)).cast h₂)
      ((CDeriv.tensor d₁ d₂).exchWord (W.map (Γ.length + 1 + ·))) := by
  obtain ⟨_, h⟩ := CDeriv.tensor_exchWord_rightH d₁ d₂ W h₁
  exact h

private theorem CDeriv.tensor_exchWord_rightH' {A B : Formula} {Γ Δ : List Formula}
    (d₁ : CDeriv S (A :: Γ)) (d₂ : CDeriv S (B :: Δ)) (W : Coxeter.Word)
    (h : Coxeter.swapWord (W.map (· + 1)) (B :: Δ) = B :: Coxeter.swapWord W Δ) (k : Nat)
    (hk : Γ.length = k) :
    CDeriv.XEquivH (CDeriv.tensor d₁ ((d₂.exchWord (W.map (· + 1))).cast h))
      ((CDeriv.tensor d₁ d₂).exchWord (W.map (k + 1 + ·))) := by
  subst hk
  exact CDeriv.tensor_exchWord_rightH d₁ d₂ W h

/-! ## Namings -/

/-- An apart naming has no repeated address. -/
private theorem nodup_of_apart {L : List Formula} {ρ : List Addr} (hA : Plc.Apart (L.zip ρ))
    (hl : ρ.length = L.length) : ρ.Nodup := by
  have h : ((L.zip ρ).map Prod.snd).Nodup :=
    List.pairwise_map.2 (hA.imp fun {c d} hcd e => hcd.1 (by rw [e]; exact Addr.below_refl _))
  rwa [List.map_snd_zip (by omega)] at h

private theorem exists_cons_of_length {ρ : List Addr} {C : Formula} {Γ : List Formula}
    (h : ρ.length = (C :: Γ).length) : ∃ w ρt, ρ = w :: ρt := by
  cases ρ with
  | nil => simp at h
  | cons w ρt => exact ⟨w, ρt, rfl⟩

/-- An o-derivation's last rule. -/
private def ODeriv.kind : ODeriv S → Nat
  | .ax _ _ => 0
  | .par _ _ => 1
  | .tensor _ _ _ => 2

private theorem kind_erase_ax (c : S.Cell) (ρ : List Addr) : ((CDeriv.ax c).erase ρ).kind = 0 :=
  rfl

private theorem kind_erase_par {A B : Formula} {Γ : List Formula} (d : CDeriv S (A :: B :: Γ))
    (ρ : List Addr) : ((CDeriv.par d).erase ρ).kind = 1 := by
  cases ρ <;> rfl

private theorem kind_erase_tensor {A B : Formula} {Γ Δ : List Formula} (d₁ : CDeriv S (A :: Γ))
    (d₂ : CDeriv S (B :: Δ)) (ρ : List Addr) : ((CDeriv.tensor d₁ d₂).erase ρ).kind = 2 := by
  cases ρ <;> rfl

/-! ## Theorem X\*, by double induction (Appendix A) -/

/-- The statement of Theorem X\*, for a pair of derivations. -/
private def XStmt {L L' : List Formula} (d : CDeriv S L) (d' : CDeriv S L') : Prop :=
  ∀ ρ ρ' : List Addr, Plc.Apart (L.zip ρ) → ρ.length = L.length → ρ'.length = L'.length →
    d.erase ρ = d'.erase ρ' → ∀ V : Coxeter.Word, Coxeter.Letters L.length V →
    Coxeter.swapWord V ρ = ρ' → CDeriv.XEquivH (d.exchWord V) d'

/-- Case 6: different last rules have different erasures. -/
private theorem XStmt.of_kind {L L' : List Formula} {d : CDeriv S L} {d' : CDeriv S L'}
    (h : ∀ ρ ρ' : List Addr, (d.erase ρ).kind ≠ (d'.erase ρ').kind) : XStmt d d' :=
  fun ρ ρ' _ _ _ he => absurd (congrArg ODeriv.kind he) (h ρ ρ')

/-- Case 2: an exchange at the root of the second derivation, by the involution move. -/
private theorem XStmt.exch_right {L : List Formula} {d : CDeriv S L} {Γ₀ : List Formula}
    {A B : Formula} {Δ : List Formula} {d₀ : CDeriv S (Γ₀ ++ A :: B :: Δ)} (ih : XStmt d d₀) :
    XStmt d (CDeriv.exch Γ₀ d₀) := by
  intro ρ ρ' hA hl hl' h V hV hVρ
  have hlen : L.length = (Γ₀ ++ B :: A :: Δ).length := by
    rw [← hl, ← hl', ← hVρ, Coxeter.length_swapWord]
  have ih' := ih ρ (Coxeter.swapAt Γ₀.length ρ') hA hl (by simp [hl'])
    (by rw [← swapAt_eq_coxeter]; exact h) (Γ₀.length :: V)
    (fun a ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · rw [hlen]
        simp only [List.length_append, List.length_cons]
        omega
      · exact hV a ha)
    (by rw [Coxeter.swapWord_cons, hVρ])
  have hinv : CDeriv.XEquivH (((d.exchWord V).exchAt Γ₀.length).exchAt Γ₀.length)
      (d.exchWord V) :=
    ⟨_, .invol Γ₀.length (d.exchWord V)⟩
  exact hinv.symm.trans ((ih'.exchAt Γ₀.length).trans (CDeriv.XEquivH.of_heq
    (by rw [← swapAt_eq_coxeter]; exact swapAt_append Γ₀ A B Δ) (CDeriv.exchAt_heq_exch d₀)))

private theorem xstmt (hC : Coxeter.Presentation) : ∀ {L : List Formula} (d : CDeriv S L)
    {L' : List Formula} (d' : CDeriv S L'), XStmt d d' := by
  intro L d
  induction d with
  | ax c =>
      intro L' d'
      induction d' with
      | ax c' =>
          -- Case 3: two axioms; the word fixes an apart naming, so it acts trivially.
          intro ρ ρ' hA hl _ h V hV hVρ
          obtain ⟨rfl, rfl⟩ := ODeriv.ax.inj h
          have hr := Coxeter.swapWord_range_of_nodup (nodup_of_apart hA hl) hVρ
          rw [hl] at hr
          exact CDeriv.xequivH_exchWord_of_equiv (CDeriv.ax c)
            (hC _ V [] hV (Coxeter.letters_nil _) hr)
      | par d₁' _ =>
          exact XStmt.of_kind fun ρ ρ' => by rw [kind_erase_ax, kind_erase_par]; decide
      | tensor d₁' d₂' _ _ =>
          exact XStmt.of_kind fun ρ ρ' => by rw [kind_erase_ax, kind_erase_tensor]; decide
      | exch Γ₀' d₀' ihd => exact XStmt.exch_right ihd
  | @par A B Γ d₁ ih =>
      intro L' d'
      induction d' with
      | ax c' =>
          exact XStmt.of_kind fun ρ ρ' => by rw [kind_erase_par, kind_erase_ax]; decide
      | @par A' B' Γ' d₁' _ =>
          -- Case 4: two pars at one root.
          intro ρ ρ' hA hl hl' h V hV hVρ
          obtain ⟨w, ρt, rfl⟩ := exists_cons_of_length hl
          obtain ⟨w', ρt', rfl⟩ := exists_cons_of_length hl'
          obtain ⟨rfl, h₁⟩ := ODeriv.par.inj h
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hl'
          have hp : ρt.Perm ρt' := by
            have e := Coxeter.perm_swapWord V (w :: ρt)
            rw [hVρ] at e
            exact e.cons_inv.symm
          obtain ⟨W, hW, hWρ⟩ := Coxeter.exists_word hp
          have hA₁ : Plc.Apart ((A :: B :: Γ).zip (w.child .l :: w.child .r :: ρt)) :=
            (show Plc.Apart ((Formula.par A B, w) :: Γ.zip ρt) from hA).children
          have e₁ : Coxeter.swapWord (W.map (· + 2)) (w.child .l :: w.child .r :: ρt) =
              w.child .l :: w.child .r :: ρt' := by
            have := Coxeter.swapWord_append_shift [w.child .l, w.child .r] W ρt
            rw [hWρ] at this
            exact this
          have ih₁ := ih d₁' _ _ hA₁ (by simp [hl]) (by simp [hl']) h₁ (W.map (· + 2))
            ((hW.shift 2).mono (by simp [hl])) e₁
          have hsh : Coxeter.swapWord (W.map (· + 2)) (A :: B :: Γ) =
              A :: B :: Coxeter.swapWord W Γ :=
            Coxeter.swapWord_append_shift [A, B] W Γ
          have hsame := (Coxeter.swapWord_eq_iff_of_nodup (nodup_of_apart hA (by simp [hl]))).1
            (show Coxeter.swapWord V (w :: ρt) = Coxeter.swapWord (W.map (· + 1)) (w :: ρt) by
              rw [hVρ, Coxeter.swapWord_cons_shift, hWρ])
          have hlen : (w :: ρt).length = (Formula.par A B :: Γ).length := by simp [hl]
          rw [hlen] at hsame
          have hE : Coxeter.Equiv (Formula.par A B :: Γ).length V (W.map (· + 1)) :=
            hC _ V _ hV ((hW.shift 1).mono (by simp [hl])) hsame
          exact (CDeriv.xequivH_exchWord_of_equiv (CDeriv.par d₁) hE).trans
            ((CDeriv.par_exchWordH d₁ W hsh).symm.trans (CDeriv.XEquivH.par
              ((CDeriv.XEquivH.of_heq hsh.symm (CDeriv.heq_cast _ _)).trans ih₁)))
      | tensor d₁' d₂' _ _ =>
          exact XStmt.of_kind fun ρ ρ' => by rw [kind_erase_par, kind_erase_tensor]; decide
      | exch Γ₀' d₀' ihd => exact XStmt.exch_right ihd
  | @tensor A B Γ₁ Δ₁ d₁ d₂ ih₁ ih₂ =>
      intro L' d'
      induction d' with
      | ax c' =>
          exact XStmt.of_kind fun ρ ρ' => by rw [kind_erase_tensor, kind_erase_ax]; decide
      | par d₁' _ =>
          exact XStmt.of_kind fun ρ ρ' => by rw [kind_erase_tensor, kind_erase_par]; decide
      | @tensor A' B' Γ₁' Δ₁' d₁' d₂' _ _ =>
          -- Case 5: two tensors at one root.
          intro ρ ρ' hA hl hl' h V hV hVρ
          obtain ⟨w, ρt, rfl⟩ := exists_cons_of_length hl
          obtain ⟨w', ρt', rfl⟩ := exists_cons_of_length hl'
          obtain ⟨rfl, h₁, h₂⟩ := ODeriv.tensor.inj h
          simp only [List.length_cons, List.length_append, Nat.add_right_cancel_iff] at hl hl'
          have hz := zip_append_take_drop Γ₁ Δ₁ ρt (by omega)
          have hA₀ : Plc.Apart ((Formula.tensor A B, w) ::
              (Γ₁.zip (ρt.take Γ₁.length) ++ Δ₁.zip (ρt.drop Γ₁.length))) := by
            rw [← hz]
            exact hA
          have hA₁ : Plc.Apart ((A :: Γ₁).zip (w.child .l :: ρt.take Γ₁.length)) :=
            hA₀.child (List.sublist_append_left _ _) .l
          have hA₂ : Plc.Apart ((B :: Δ₁).zip (w.child .r :: ρt.drop Γ₁.length)) :=
            hA₀.child (List.sublist_append_right _ _) .r
          -- Equal erasures derive one apart placement, so the premises' namings are
          -- permutations of each other and the contexts split at one length.
          have hl₁ : (w.child .l :: ρt.take Γ₁.length).length = (A :: Γ₁).length := by simp; omega
          have hl₁' : (w.child .l :: ρt'.take Γ₁'.length).length = (A' :: Γ₁').length := by
            simp
            omega
          have hl₂ : (w.child .r :: ρt.drop Γ₁.length).length = (B :: Δ₁).length := by simp; omega
          have hl₂' : (w.child .r :: ρt'.drop Γ₁'.length).length = (B' :: Δ₁').length := by
            simp
            omega
          have o₁ : (d₁.erase (w.child .l :: ρt.take Γ₁.length)).Of
              ((A' :: Γ₁').zip (w.child .l :: ρt'.take Γ₁'.length)) := by
            rw [h₁]
            exact CDeriv.erase_of d₁' _ hl₁'
          have o₂ : (d₂.erase (w.child .r :: ρt.drop Γ₁.length)).Of
              ((B' :: Δ₁').zip (w.child .r :: ρt'.drop Γ₁'.length)) := by
            rw [h₂]
            exact CDeriv.erase_of d₂' _ hl₂'
          have q₁ := (ODeriv.Of.perm_of_apart (CDeriv.erase_of d₁ _ hl₁) o₁ hA₁).map Prod.snd
          have q₂ := (ODeriv.Of.perm_of_apart (CDeriv.erase_of d₂ _ hl₂) o₂ hA₂).map Prod.snd
          rw [List.map_snd_zip (Nat.le_of_eq hl₁), List.map_snd_zip (Nat.le_of_eq hl₁')] at q₁
          rw [List.map_snd_zip (Nat.le_of_eq hl₂), List.map_snd_zip (Nat.le_of_eq hl₂')] at q₂
          have p₁ : (ρt.take Γ₁.length).Perm (ρt'.take Γ₁'.length) := q₁.cons_inv
          have p₂ : (ρt.drop Γ₁.length).Perm (ρt'.drop Γ₁'.length) := q₂.cons_inv
          have ht₁ : (ρt.take Γ₁.length).length = Γ₁.length := by simp; omega
          have ht₂ : (ρt.drop Γ₁.length).length = Δ₁.length := by simp; omega
          have hg : Γ₁'.length = Γ₁.length := by
            have := p₁.length_eq
            simp only [List.length_take] at this
            omega
          obtain ⟨W₁, hW₁₀, hW₁ρ⟩ := Coxeter.exists_word p₁
          obtain ⟨W₂, hW₂₀, hW₂ρ⟩ := Coxeter.exists_word p₂
          have hW₁ : Coxeter.Letters Γ₁.length W₁ := ht₁ ▸ hW₁₀
          have hW₂ : Coxeter.Letters Δ₁.length W₂ := ht₂ ▸ hW₂₀
          have ih₁' := ih₁ d₁' _ _ hA₁ (by simp; omega) (by simp; omega) h₁ (W₁.map (· + 1))
            ((hW₁.shift 1).mono (by simp)) (by rw [Coxeter.swapWord_cons_shift, hW₁ρ])
          have ih₂' := ih₂ d₂' _ _ hA₂ (by simp; omega) (by simp; omega) h₂ (W₂.map (· + 1))
            ((hW₂.shift 1).mono (by simp)) (by rw [Coxeter.swapWord_cons_shift, hW₂ρ])
          have c₁ : Coxeter.swapWord (W₁.map (· + 1)) (A :: Γ₁) = A :: Coxeter.swapWord W₁ Γ₁ :=
            Coxeter.swapWord_cons_shift A W₁ Γ₁
          have c₂ : Coxeter.swapWord (W₂.map (· + 1)) (B :: Δ₁) = B :: Coxeter.swapWord W₂ Δ₁ :=
            Coxeter.swapWord_cons_shift B W₂ Δ₁
          have k₁ : CDeriv.XEquivH (CDeriv.tensor ((d₁.exchWord (W₁.map (· + 1))).cast c₁)
              ((d₂.exchWord (W₂.map (· + 1))).cast c₂)) (CDeriv.tensor d₁' d₂') :=
            CDeriv.XEquivH.tensor
              ((CDeriv.XEquivH.of_heq c₁.symm (CDeriv.heq_cast _ _)).trans ih₁')
              ((CDeriv.XEquivH.of_heq c₂.symm (CDeriv.heq_cast _ _)).trans ih₂')
          have k₂ := CDeriv.tensor_exchWord_rightH' ((d₁.exchWord (W₁.map (· + 1))).cast c₁) d₂
            W₂ c₂ Γ₁.length (Coxeter.length_swapWord W₁ Γ₁)
          have k₃ := (CDeriv.tensor_exchWord_leftH d₁ d₂ W₁ hW₁ c₁).exchWord
            (W₂.map (Γ₁.length + 1 + ·))
          have k₄ := CDeriv.XEquivH.of_heq (Coxeter.swapWord_append _ _ _)
            (CDeriv.exchWord_append (W₂.map (Γ₁.length + 1 + ·)) (W₁.map (· + 1))
              (CDeriv.tensor d₁ d₂))
          -- The word of the two premises takes the naming to the second one, as `V` does.
          have hact : Coxeter.swapWord (W₂.map (Γ₁.length + 1 + ·) ++ W₁.map (· + 1)) (w :: ρt) =
              w :: ρt' := by
            rw [Coxeter.swapWord_append, Coxeter.swapWord_cons_shift,
              ← List.take_append_drop Γ₁.length ρt, Coxeter.swapWord_append_of_letters _ hW₁₀,
              hW₁ρ]
            have hmap : W₂.map (Γ₁.length + 1 + ·) =
                W₂.map (· + (w :: ρt'.take Γ₁'.length).length) := by
              apply List.map_congr_left
              intro a _
              simp only [List.length_cons, List.length_take]
              omega
            rw [hmap, show w :: (ρt'.take Γ₁'.length ++ ρt.drop Γ₁.length) =
                (w :: ρt'.take Γ₁'.length) ++ ρt.drop Γ₁.length from rfl,
              Coxeter.swapWord_append_shift, hW₂ρ, List.cons_append, List.take_append_drop]
          have hsame := (Coxeter.swapWord_eq_iff_of_nodup
            (nodup_of_apart hA (by simp; omega))).1 (hVρ.trans hact.symm)
          have hlen : (w :: ρt).length = (Formula.tensor A B :: (Γ₁ ++ Δ₁)).length := by
            simp
            omega
          rw [hlen] at hsame
          have hlet : Coxeter.Letters (Formula.tensor A B :: (Γ₁ ++ Δ₁)).length
              (W₂.map (Γ₁.length + 1 + ·) ++ W₁.map (· + 1)) := by
            refine Coxeter.Letters.append ?_ ?_
            · intro a ha
              obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
              have := hW₂ b hb
              simp only [List.length_cons, List.length_append]
              omega
            · intro a ha
              obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
              have := hW₁ b hb
              simp only [List.length_cons, List.length_append]
              omega
          exact (CDeriv.xequivH_exchWord_of_equiv (CDeriv.tensor d₁ d₂)
            (hC _ V _ hV hlet hsame)).trans (k₄.trans (k₃.symm.trans (k₂.symm.trans k₁)))
      | exch Γ₀' d₀' ihd => exact XStmt.exch_right ihd
  | @exch Γ₀ A B Δ d₀ ih =>
      -- Case 1: an exchange at the root of the first derivation joins the word.
      intro L' d' ρ ρ' hA hl hl' h V hV hVρ
      have hA₀ : Plc.Apart ((Γ₀ ++ A :: B :: Δ).zip (Coxeter.swapAt Γ₀.length ρ)) := by
        rw [← swapAt_eq_coxeter]
        have hz : (Γ₀ ++ A :: B :: Δ).zip (swapAt Γ₀.length ρ) =
            swapAt Γ₀.length ((Γ₀ ++ B :: A :: Δ).zip ρ) := by
          rw [← swapAt_append Γ₀ B A Δ, zip_swapAt _ _ _ hl.symm]
        rw [hz]
        exact hA.perm (swapAt_perm _ _).symm
      have ih' := ih d' (Coxeter.swapAt Γ₀.length ρ) ρ' hA₀ (by simp [hl]) hl'
        (by rw [← swapAt_eq_coxeter]; exact h) (V ++ [Γ₀.length])
        (Coxeter.Letters.append (hV.mono (by simp)) (fun a ha => by
          rw [List.mem_singleton] at ha
          subst ha
          simp only [List.length_append, List.length_cons]
          omega))
        (by
          rw [Coxeter.swapWord_append]
          show Coxeter.swapWord V (Coxeter.swapAt Γ₀.length (Coxeter.swapAt Γ₀.length ρ)) = ρ'
          rw [Coxeter.swapAt_swapAt, hVρ])
      have hL : Coxeter.swapAt Γ₀.length (Γ₀ ++ A :: B :: Δ) = Γ₀ ++ B :: A :: Δ := by
        rw [← swapAt_eq_coxeter]
        exact swapAt_append Γ₀ A B Δ
      refine CDeriv.XEquivH.trans (CDeriv.XEquivH.of_heq ?_
        ((CDeriv.exchWord_congr_heq V hL (CDeriv.exchAt_heq_exch d₀)).symm.trans
          (CDeriv.exchWord_append V [Γ₀.length] d₀).symm)) ih'
      rw [Coxeter.swapWord_append]
      show _ = Coxeter.swapWord V (Coxeter.swapAt Γ₀.length (Γ₀ ++ A :: B :: Δ))
      rw [hL]

/-- **Theorem X\***, generalised (Appendix A, as corrected): from equal erasures at apart
namings, the first derivation under any word taking its naming to the second one's is
exchange-equivalent to the second derivation. -/
theorem CDeriv.xequiv_of_erase (hC : Coxeter.Presentation) {L L' : List Formula}
    (d : CDeriv S L) (d' : CDeriv S L') (ρ ρ' : List Addr) (hρ : Plc.Apart (L.zip ρ))
    (hl : ρ.length = L.length) (hl' : ρ'.length = L'.length) (h : d.erase ρ = d'.erase ρ')
    (V : Coxeter.Word) (hV : Coxeter.Letters L.length V) (hVρ : Coxeter.swapWord V ρ = ρ')
    (hVL : Coxeter.swapWord V L = L') :
    CDeriv.XEquiv ((d.exchWord V).cast hVL) d' := by
  obtain ⟨_, h'⟩ := xstmt hC d d' ρ ρ' hρ hl hl' h V hV hVρ
  exact h'

/-- **Theorem X**, the exchange layer: at an apart placement, two derivations have the same
erasure exactly when they are exchange-equivalent. -/
theorem exchangeLayer (hC : Coxeter.Presentation) : ExchangeLayer := by
  intro S Γ ws hl hA d d'
  exact ⟨fun h =>
    CDeriv.xequiv_of_erase hC d d' ws ws hA hl hl h [] (Coxeter.letters_nil _) rfl rfl,
    fun h => h.erase_eq ws hl⟩

/-- **Theorem X**, with Fact C (`Coxeter.presentation`): at an apart placement, two derivations
have the same erasure exactly when they are exchange-equivalent. -/
theorem CDeriv.erase_eq_iff_xequiv {Γ : List Formula} {ws : List Addr} (hl : ws.length = Γ.length)
    (hA : Plc.Apart (Γ.zip ws)) (d d' : CDeriv S Γ) :
    d.erase ws = d'.erase ws ↔ CDeriv.XEquiv d d' :=
  exchangeLayer Coxeter.presentation S Γ ws hl hA d d'

end TranscendentalSyntax.MLL.CellNets
