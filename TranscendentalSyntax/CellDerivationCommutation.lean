import TranscendentalSyntax.CellDerivationMoves
import TranscendentalSyntax.CellSequentialisation
import TranscendentalSyntax.CellNetSides

/-!
# Cell derivations: the commutation layer (Theorem K)

Theorem K of the proof identity of cell derivations (#58, C3), on o-derivations
(`commutationLayer`): two o-derivations of one apart placement have the same placed cells, up to
order, exactly when they are related by the MLL commutations. The module also holds the facts
about o-derivations that the exchange layer (`CellDerivationExchange`) and the assembly use.

- **Inversions** (`ODeriv.Of.ax_inv`, `ODeriv.Of.par_inv`, `ODeriv.Of.tensor_inv`). `ODeriv.Of`
  is closed under permutation, so an o-derivation of a placement ends with its root rule, up to
  the order of the placement.
- **Every valid o-derivation is an erasure** (`ODeriv.exists_cderiv`), by induction on `Of`: each
  rule is the derivation's rule, and a permutation is realised by exchanges, which do not change
  the erasure. This is the existence half of the canonical form.
- **Nets** (`ODeriv.Of.net`). The cells of a valid o-derivation of an apart placement cover it and
  form a correct, connected net: it is an erasure, and derivations desequentialise.
- **An o-derivation determines its apart placement**, up to order (`ODeriv.Of.perm_of_apart`): an
  apart placement holds one entry at each address. Without apartness this fails: with a cell `c`
  concluding `X, Y, Z`, `par x (ax c [x·l, x·r, x·l])` derives both `X ⅋ Y` and `Z ⅋ Y` at `x`.
- **Commutations** (`ODeriv.StepIn.of_iff`, `ODeriv.StepIn.cells_perm`, and the same for
  `ODeriv.Equiv`). A commutation keeps the cells up to order, and keeps the apart placements an
  o-derivation derives; at a placement that is not apart, a commutation can lose one. The
  congruences (`ODeriv.Equiv.congrPar`, `ODeriv.Equiv.congrTensor`) lift the equivalence through
  the rules.
- **L4⅋** (`ODeriv.exists_par_last`). A root ⅋ of an apart placement can be made the last rule, by
  induction on the o-derivation: C⅋⅋ and C⊗⅋ move it down.
- **L4⊗** (`ODeriv.exists_tensor_last`). So can a root ⊗ that splits the coloured graph. Below a
  ⊗, splitting passes to the premise that holds the root ⊗ (`splitsAt_untensor`), and a C⊗⊗
  variant always applies. Below a ⅋, splitting passes to its premise (`splitsAt_unpar`), and the
  ⅋'s two premises lie in one premise of the ⊗: otherwise the walks from the ⊗'s premises to them,
  lifted to the conclusion (`reachAvoid_unpar`), would join the ⊗'s two sides through the ⅋'s node
  (`par_joins`), against splitting. So C⅋⊗ moves the ⅋ into that premise.
- **L2** (`ODeriv.tensor_premises_eq`). Two o-derivations of one apart placement with a root ⊗ at
  `x` and the same cells have premises with the same placements and the same cells: each premise's
  cells and formulas are one side of `x` (`tensor_sides_iff`), and the sides depend only on the
  placement and the cells.
- **Theorem K** (`ODeriv.equiv_of_cells_perm`, `commutationLayer`), by induction on the second
  o-derivation. An axiom's placement has no connective, so the first is the same axiom. A last ⅋
  becomes the first's last rule by L4⅋. A last ⊗ splits the coloured graph (`tensor_sides`), which
  does not see the order of the cells (`cgraph_perm_cells`), so it becomes the first's last rule by
  L4⊗, and L2 matches the premises. Commutations keep the cells, which gives the converse.

**Sources and labels.** [derived] throughout: the route of Appendix B of the design
`lit/proof-identity-design.md`, with its §4.4 statements, after van Glabbeek and Hughes, *MALL
proof nets identify proofs modulo rule commutation*, arXiv:1609.04693, §4 and Tables 2–3, restricted
to the multiplicatives without MIX [reading]. The route uses neither their Lemma 3 nor Local Yeo.
-/

namespace TranscendentalSyntax.MLL.CellNets

open LocalYeo

variable {S : CellSig}

/-- Lists equal up to order, by counting, from the permutations `hs`. -/
local macro "perm_count" " [" hs:term,* "]" : tactic => do
  let haves ← hs.getElems.mapM fun h => `(tactic| have := List.Perm.count_eq $h a)
  let tacs := #[← `(tactic| refine List.perm_iff_count.mpr fun a => ?_)] ++ haves ++
    #[← `(tactic| simp only [List.count_append, List.count_cons, List.count_nil] at *),
      ← `(tactic| omega)]
  `(tactic| ($[$tacs];*))

/-! ## Inversions of `ODeriv.Of` through `perm` -/

/-- An axiom derives its cell's conclusions at its addresses, up to order. -/
theorem ODeriv.Of.ax_inv {c : S.Cell} {ws : List Addr} {Θ : Plc} (h : (ODeriv.ax c ws).Of Θ) :
    ws.length = (S.concl c).length ∧ ((S.concl c).zip ws).Perm Θ := by
  generalize hT : ODeriv.ax c ws = T at h
  induction h with
  | ax c' ws' hl =>
      cases hT
      exact ⟨hl, List.Perm.refl _⟩
  | par _ => cases hT
  | tensor _ _ => cases hT
  | perm _ hp ih =>
      obtain ⟨hl, hp'⟩ := ih hT
      exact ⟨hl, hp'.trans hp⟩

/-- A last ⅋ at `x` derives a ⅋ at `x` beside formulas that, with the ⅋'s premises, its premise
derives. -/
theorem ODeriv.Of.par_inv {x : Addr} {T : ODeriv S} {Θ : Plc} (h : (ODeriv.par x T).Of Θ) :
    ∃ A B Θ₀, Θ.Perm ((.par A B, x) :: Θ₀) ∧ T.Of ((A, x.child .l) :: (B, x.child .r) :: Θ₀) := by
  generalize hT : ODeriv.par x T = T' at h
  induction h with
  | ax => cases hT
  | @par T₀ A B x₀ Θ₀ h₀ _ =>
      cases hT
      exact ⟨A, B, Θ₀, List.Perm.refl _, h₀⟩
  | tensor _ _ => cases hT
  | perm _ hp ih =>
      obtain ⟨A, B, Θ₀, hp', h₀⟩ := ih hT
      exact ⟨A, B, Θ₀, hp.symm.trans hp', h₀⟩

/-- A last ⊗ at `x` derives a ⊗ at `x` beside formulas that its two premises share out. -/
theorem ODeriv.Of.tensor_inv {x : Addr} {T₁ T₂ : ODeriv S} {Θ : Plc}
    (h : (ODeriv.tensor x T₁ T₂).Of Θ) :
    ∃ A B Θ₁ Θ₂, Θ.Perm ((.tensor A B, x) :: (Θ₁ ++ Θ₂)) ∧ T₁.Of ((A, x.child .l) :: Θ₁) ∧
      T₂.Of ((B, x.child .r) :: Θ₂) := by
  generalize hT : ODeriv.tensor x T₁ T₂ = T' at h
  induction h with
  | ax => cases hT
  | par _ => cases hT
  | @tensor T₁' T₂' A B x₀ Θ₁ Θ₂ h₁ h₂ _ _ =>
      cases hT
      exact ⟨A, B, Θ₁, Θ₂, List.Perm.refl _, h₁, h₂⟩
  | perm _ hp ih =>
      obtain ⟨A, B, Θ₁, Θ₂, hp', h₁, h₂⟩ := ih hT
      exact ⟨A, B, Θ₁, Θ₂, hp.symm.trans hp', h₁, h₂⟩

/-! ## Every valid o-derivation is an erasure -/

private theorem erase_cast {Γ Γ' : List Formula} (h : Γ = Γ') (d : CDeriv S Γ) (ws : List Addr) :
    (d.cast h).erase ws = d.erase ws := by
  subst h
  rfl

/-- Exchanges realise any permutation of a placed conclusion, behind a fixed prefix, without
changing the erasure. -/
private theorem exists_perm_erase {L L' : List (Formula × Addr)} (hp : L.Perm L') :
    ∀ (pre : List (Formula × Addr)) (d : CDeriv S ((pre ++ L).map Prod.fst)),
      ∃ d' : CDeriv S ((pre ++ L').map Prod.fst),
        d'.erase ((pre ++ L').map Prod.snd) = d.erase ((pre ++ L).map Prod.snd) := by
  induction hp with
  | nil => exact fun _ d => ⟨d, rfl⟩
  | @cons x l₁ l₂ _ ih =>
      intro pre d
      have e₁ : pre ++ x :: l₁ = (pre ++ [x]) ++ l₁ := by simp
      have e₂ : pre ++ x :: l₂ = (pre ++ [x]) ++ l₂ := by simp
      obtain ⟨d', hd'⟩ := ih (pre ++ [x]) (d.cast (by rw [e₁]))
      refine ⟨d'.cast (by rw [e₂]), ?_⟩
      have s₁ : (pre ++ x :: l₁).map Prod.snd = (pre ++ [x] ++ l₁).map Prod.snd := by rw [e₁]
      have s₂ : (pre ++ x :: l₂).map Prod.snd = (pre ++ [x] ++ l₂).map Prod.snd := by rw [e₂]
      rw [erase_cast, s₁, s₂]
      rwa [erase_cast] at hd'
  | swap x y l =>
      intro pre d
      have h₁ : (pre ++ y :: x :: l).map Prod.fst =
          pre.map Prod.fst ++ y.1 :: x.1 :: l.map Prod.fst := by simp
      have h₂ : pre.map Prod.fst ++ x.1 :: y.1 :: l.map Prod.fst =
          (pre ++ x :: y :: l).map Prod.fst := by simp
      refine ⟨(CDeriv.exch (pre.map Prod.fst) (d.cast h₁)).cast h₂, ?_⟩
      rw [erase_cast]
      show (d.cast h₁).erase (swapAt (pre.map Prod.fst).length _) = _
      rw [erase_cast]
      have hs : swapAt (pre.map Prod.fst).length ((pre ++ x :: y :: l).map Prod.snd) =
          (pre ++ y :: x :: l).map Prod.snd := by
        simp only [List.map_append, List.map_cons, List.length_map]
        rw [← List.length_map (f := Prod.snd), swapAt_append]
      rw [hs]
  | trans _ _ ih₁ ih₂ =>
      intro pre d
      obtain ⟨d₁, h₁⟩ := ih₁ pre d
      obtain ⟨d₂, h₂⟩ := ih₂ pre d₁
      exact ⟨d₂, h₂.trans h₁⟩

/-- A valid o-derivation is the erasure of a derivation of its placement's formulas, placed at its
placement's addresses. -/
theorem ODeriv.Of.exists_cderiv {T : ODeriv S} {Θ : Plc} (h : T.Of Θ) :
    ∃ d : CDeriv S (Θ.map Prod.fst), d.erase (Θ.map Prod.snd) = T := by
  induction h with
  | ax c ws hl =>
      have f : ((S.concl c).zip ws).map Prod.fst = S.concl c := List.map_fst_zip (by omega)
      have s : ((S.concl c).zip ws).map Prod.snd = ws := List.map_snd_zip (by omega)
      refine ⟨(CDeriv.ax c).cast f.symm, ?_⟩
      rw [erase_cast, s]
      rfl
  | @par T A B x Θ _ ih =>
      obtain ⟨d, hd⟩ := ih
      exact ⟨CDeriv.par d, by rw [← hd]; rfl⟩
  | @tensor T₁ T₂ A B x Θ₁ Θ₂ _ _ ih₁ ih₂ =>
      obtain ⟨d₁, hd₁⟩ := ih₁
      obtain ⟨d₂, hd₂⟩ := ih₂
      have f : Formula.tensor A B :: (Θ₁.map Prod.fst ++ Θ₂.map Prod.fst) =
          ((Formula.tensor A B, x) :: (Θ₁ ++ Θ₂)).map Prod.fst := by simp
      refine ⟨(CDeriv.tensor d₁ d₂).cast f, ?_⟩
      rw [erase_cast]
      have s : ((Formula.tensor A B, x) :: (Θ₁ ++ Θ₂)).map Prod.snd =
          x :: (Θ₁.map Prod.snd ++ Θ₂.map Prod.snd) := by simp
      rw [s]
      show ODeriv.tensor x (d₁.erase (x.child .l :: (Θ₁.map Prod.snd ++ Θ₂.map Prod.snd).take
          (Θ₁.map Prod.fst).length)) (d₂.erase (x.child .r :: (Θ₁.map Prod.snd ++
          Θ₂.map Prod.snd).drop (Θ₁.map Prod.fst).length)) = _
      have l : (Θ₁.map Prod.fst).length = (Θ₁.map Prod.snd).length := by simp
      rw [List.take_left' l.symm, List.drop_left' l.symm, ← hd₁, ← hd₂]
      rfl
  | @perm T Θ Θ' _ hp ih =>
      obtain ⟨d, hd⟩ := ih
      obtain ⟨d', hd'⟩ := exists_perm_erase hp [] d
      exact ⟨d', by simpa [hd] using hd'⟩

/-- **Every valid o-derivation is an erasure** (the existence half of the canonical form). -/
theorem ODeriv.exists_cderiv {T : ODeriv S} {Γ : List Formula} {ws : List Addr}
    (hT : T.Of (Γ.zip ws)) (hl : ws.length = Γ.length) : ∃ d : CDeriv S Γ, d.erase ws = T := by
  obtain ⟨d, hd⟩ := hT.exists_cderiv
  have f : (Γ.zip ws).map Prod.fst = Γ := List.map_fst_zip (by omega)
  have s : (Γ.zip ws).map Prod.snd = ws := List.map_snd_zip (by omega)
  refine ⟨d.cast f, ?_⟩
  rw [erase_cast, ← hd, s]

/-! ## The net of a valid o-derivation -/

private theorem cells_erase : ∀ {Γ : List Formula} (d : CDeriv S Γ) (ws : List Addr),
    ws.length = Γ.length → (d.erase ws).cells = d.cellsAt ws
  | _, .ax _, _, _ => rfl
  | _, .par _, [], h => by simp at h
  | _, .par d, w :: ws, h => cells_erase d _ (by simp only [List.length_cons] at h ⊢; omega)
  | _, .tensor _ _, [], h => by simp at h
  | _, .tensor (Γ := Γ) (Δ := Δ) d d', w :: ws, h => by
      simp only [List.length_cons, List.length_append, Nat.add_right_cancel_iff] at h
      show (d.erase _).cells ++ (d'.erase _).cells = d.cellsAt _ ++ d'.cellsAt _
      rw [cells_erase d _ (by simp; omega), cells_erase d' _ (by simp; omega)]
  | _, .exch Γ d, ws, h => cells_erase d _ (by rw [length_swapAt, h]; simp)

/-- **The cells of a valid o-derivation of an apart placement form a correct, connected net on
it**: it is an erasure (`exists_cderiv`), and derivations desequentialise. -/
theorem ODeriv.Of.net {T : ODeriv S} {Θ : Plc} (hA : Θ.Apart) (hT : T.Of Θ) :
    Covers Θ T.cells ∧ Correct Θ T.cells ∧ Connected Θ T.cells := by
  obtain ⟨d, hd⟩ := hT.exists_cderiv
  have hl : (Θ.map Prod.snd).length = (Θ.map Prod.fst).length := by simp
  have hz := zip_fst_snd Θ
  have hc : T.cells = d.cellsAt (Θ.map Prod.snd) := by
    rw [← hd]
    exact cells_erase d _ hl
  have := desequentialises S _ d _ hl (by rw [hz]; exact hA)
  rw [hz, ← hc] at this
  exact this

/-! ## An apart placement determines its entries by address -/

/-- In an apart placement, an entry is determined by its address. -/
theorem Plc.Apart.eq_of_mem {Θ : Plc} (hA : Θ.Apart) {e e' : Formula × Addr} (he : e ∈ Θ)
    (he' : e' ∈ Θ) (h : e.2 = e'.2) : e = e' :=
  hA.eq_of_below he he' (Addr.below_refl _) (by rw [h]; exact Addr.below_refl _)

/-- Two permuted apart placements with heads at one address have equal heads. -/
theorem Plc.Apart.perm_cons {e e' : Formula × Addr} {Θ Θ' : Plc} (hA : Plc.Apart (e :: Θ))
    (h : (e :: Θ).Perm (e' :: Θ')) (he : e.2 = e'.2) : e = e' ∧ Θ.Perm Θ' := by
  have e₀ : e = e' := hA.eq_of_mem List.mem_cons_self (h.symm.subset List.mem_cons_self) he
  subst e₀
  exact ⟨rfl, h.cons_inv⟩

/-- **A valid o-derivation determines its apart placement**, up to order. -/
theorem ODeriv.Of.perm_of_apart : ∀ {T : ODeriv S} {Θ Θ' : Plc}, T.Of Θ → T.Of Θ' → Θ.Apart →
    Θ.Perm Θ'
  | .ax _ _, _, _, h, h', _ => (h.ax_inv.2.symm.trans h'.ax_inv.2)
  | .par x _, _, _, h, h', hA => by
      obtain ⟨A, B, Θ₀, p, hU⟩ := h.par_inv
      obtain ⟨A', B', Θ₀', p', hU'⟩ := h'.par_inv
      have hA₀ : Plc.Apart ((A, x.child .l) :: (B, x.child .r) :: Θ₀) := (hA.perm p).children
      obtain ⟨e₁, q₁⟩ := hA₀.perm_cons (ODeriv.Of.perm_of_apart hU hU' hA₀) rfl
      obtain ⟨e₂, q₂⟩ := hA₀.of_cons.perm_cons q₁ rfl
      cases e₁
      cases e₂
      exact p.trans ((q₂.cons _).trans p'.symm)
  | .tensor x _ _, _, _, h, h', hA => by
      obtain ⟨A, B, Θ₁, Θ₂, p, h₁, h₂⟩ := h.tensor_inv
      obtain ⟨A', B', Θ₁', Θ₂', p', h₁', h₂'⟩ := h'.tensor_inv
      have hA₀ := hA.perm p
      have hA₁ : Plc.Apart ((A, x.child .l) :: Θ₁) := hA₀.child (List.sublist_append_left _ _) .l
      have hA₂ : Plc.Apart ((B, x.child .r) :: Θ₂) := hA₀.child (List.sublist_append_right _ _) .r
      obtain ⟨e₁, q₁⟩ := hA₁.perm_cons (ODeriv.Of.perm_of_apart h₁ h₁' hA₁) rfl
      obtain ⟨e₂, q₂⟩ := hA₂.perm_cons (ODeriv.Of.perm_of_apart h₂ h₂' hA₂) rfl
      cases e₁
      cases e₂
      exact p.trans (((q₁.append q₂).cons _).trans p'.symm)

/-- A root ⅋ named in an apart placement: its premise derives the expected placement. -/
theorem ODeriv.Of.par_inv_of_apart {x : Addr} {T : ODeriv S} {A B : Formula} {Θ : Plc}
    (h : (ODeriv.par x T).Of ((.par A B, x) :: Θ)) (hA : Plc.Apart ((.par A B, x) :: Θ)) :
    T.Of ((A, x.child .l) :: (B, x.child .r) :: Θ) := by
  obtain ⟨A', B', Θ₀, p, hT⟩ := h.par_inv
  obtain ⟨e, q⟩ := hA.perm_cons p rfl
  cases e
  exact hT.perm ((q.symm.cons _).cons _)

/-- A root ⊗ named in an apart placement: its premises derive a split of the other formulas. -/
theorem ODeriv.Of.tensor_inv_of_apart {x : Addr} {T₁ T₂ : ODeriv S} {A B : Formula} {Θ : Plc}
    (h : (ODeriv.tensor x T₁ T₂).Of ((.tensor A B, x) :: Θ))
    (hA : Plc.Apart ((.tensor A B, x) :: Θ)) :
    ∃ Θ₁ Θ₂, Θ.Perm (Θ₁ ++ Θ₂) ∧ T₁.Of ((A, x.child .l) :: Θ₁) ∧ T₂.Of ((B, x.child .r) :: Θ₂) := by
  obtain ⟨A', B', Θ₁, Θ₂, p, h₁, h₂⟩ := h.tensor_inv
  obtain ⟨e, q⟩ := hA.perm_cons p rfl
  cases e
  exact ⟨Θ₁, Θ₂, q, h₁, h₂⟩

/-! ## Commutations keep the placement and the cells -/

private theorem Of.par_congr {x : Addr} {U U' : ODeriv S}
    (h : ∀ {P : Plc}, P.Apart → U.Of P → U'.Of P) {Θ : Plc} (hA : Θ.Apart)
    (hT : (ODeriv.par x U).Of Θ) : (ODeriv.par x U').Of Θ := by
  obtain ⟨A, B, Θ₀, p, hU⟩ := hT.par_inv
  exact (ODeriv.Of.par (h (hA.perm p).children hU)).perm p.symm

private theorem Of.tensorL_congr {x : Addr} {U U' T₂ : ODeriv S}
    (h : ∀ {P : Plc}, P.Apart → U.Of P → U'.Of P) {Θ : Plc} (hA : Θ.Apart)
    (hT : (ODeriv.tensor x U T₂).Of Θ) : (ODeriv.tensor x U' T₂).Of Θ := by
  obtain ⟨A, B, Θ₁, Θ₂, p, h₁, h₂⟩ := hT.tensor_inv
  exact (ODeriv.Of.tensor (h ((hA.perm p).child (List.sublist_append_left _ _) .l) h₁) h₂).perm
    p.symm

private theorem Of.tensorR_congr {x : Addr} {T₁ U U' : ODeriv S}
    (h : ∀ {P : Plc}, P.Apart → U.Of P → U'.Of P) {Θ : Plc} (hA : Θ.Apart)
    (hT : (ODeriv.tensor x T₁ U).Of Θ) : (ODeriv.tensor x T₁ U').Of Θ := by
  obtain ⟨A, B, Θ₁, Θ₂, p, h₁, h₂⟩ := hT.tensor_inv
  exact (ODeriv.Of.tensor h₁ (h ((hA.perm p).child (List.sublist_append_right _ _) .r) h₂)).perm
    p.symm

/-- **A commutation keeps the apart placements derived.** At the root, an o-derivation determines
its apart placement (`Of.perm_of_apart`), so the placement of the side condition is this one. -/
theorem ODeriv.StepIn.of_iff {T T' : ODeriv S} (h : ODeriv.StepIn T T') {Θ : Plc}
    (hA : Θ.Apart) : T.Of Θ ↔ T'.Of Θ := by
  induction h generalizing Θ with
  | root h₀ h₀' _ =>
      exact ⟨fun hT => h₀'.perm (hT.perm_of_apart h₀ hA).symm,
        fun hT => h₀.perm (hT.perm_of_apart h₀' hA).symm⟩
  | par x _ ih =>
      exact ⟨Of.par_congr (fun hP => (ih hP).1) hA, Of.par_congr (fun hP => (ih hP).2) hA⟩
  | tensorL x T₂ _ ih =>
      exact ⟨Of.tensorL_congr (fun hP => (ih hP).1) hA, Of.tensorL_congr (fun hP => (ih hP).2) hA⟩
  | tensorR x T₁ _ ih =>
      exact ⟨Of.tensorR_congr (fun hP => (ih hP).1) hA, Of.tensorR_congr (fun hP => (ih hP).2) hA⟩

/-- A commutation pattern keeps the cells, up to order. -/
theorem ODeriv.Comm.cells_perm {T T' : ODeriv S} (h : ODeriv.Comm T T') :
    T.cells.Perm T'.cells := by
  cases h with
  | parPar | tensorPar₁ | tensorPar₂ => exact List.Perm.refl _
  | tensorTensor₁₁ _ _ T₁ T₂ T₃ =>
      show ((T₁.cells ++ T₂.cells) ++ T₃.cells).Perm ((T₁.cells ++ T₃.cells) ++ T₂.cells)
      exact (List.Perm.of_eq (List.append_assoc _ _ _)).trans
        ((List.Perm.append_left _ List.perm_append_comm).trans
          (List.Perm.of_eq (List.append_assoc _ _ _).symm))
  | tensorTensor₁₂ _ _ T₁ T₂ T₃ => exact List.Perm.of_eq (List.append_assoc _ _ _)
  | tensorTensor₂₁ _ _ T₁ T₂ T₃ => exact List.Perm.of_eq (List.append_assoc _ _ _).symm
  | tensorTensor₂₂ _ _ T₁ T₂ T₃ => exact List.perm_append_comm_assoc _ _ _

/-- **A commutation keeps the cells**, up to order. -/
theorem ODeriv.StepIn.cells_perm {T T' : ODeriv S} (h : ODeriv.StepIn T T') :
    T.cells.Perm T'.cells := by
  induction h with
  | root _ _ hc => exact hc.cells_perm
  | par _ _ ih => exact ih
  | tensorL _ _ _ ih => exact ih.append_right _
  | tensorR _ _ _ ih => exact ih.append_left _

/-! ## The commutation equivalence -/

/-- **The commutation equivalence keeps the apart placements derived.** -/
theorem ODeriv.Equiv.of_iff {T T' : ODeriv S} (h : ODeriv.Equiv T T') {Θ : Plc} (hA : Θ.Apart) :
    T.Of Θ ↔ T'.Of Θ := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | step h => exact h.of_iff hA

/-- **The commutation equivalence keeps the cells**, up to order. -/
theorem ODeriv.Equiv.cells_perm {T T' : ODeriv S} (h : ODeriv.Equiv T T') :
    T.cells.Perm T'.cells := by
  induction h with
  | refl => exact List.Perm.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | step h => exact h.cells_perm

/-- The commutation equivalence through a ⅋. -/
theorem ODeriv.Equiv.congrPar (x : Addr) {T T' : ODeriv S} (h : ODeriv.Equiv T T') :
    ODeriv.Equiv (.par x T) (.par x T') := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | step h => exact .step (.par x h)

/-- The commutation equivalence through a ⊗'s left premise. -/
theorem ODeriv.Equiv.congrTensorL (x : Addr) {T₁ T₁' : ODeriv S} (T₂ : ODeriv S)
    (h : ODeriv.Equiv T₁ T₁') : ODeriv.Equiv (.tensor x T₁ T₂) (.tensor x T₁' T₂) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | step h => exact .step (.tensorL x T₂ h)

/-- The commutation equivalence through a ⊗'s right premise. -/
theorem ODeriv.Equiv.congrTensorR (x : Addr) (T₁ : ODeriv S) {T₂ T₂' : ODeriv S}
    (h : ODeriv.Equiv T₂ T₂') : ODeriv.Equiv (.tensor x T₁ T₂) (.tensor x T₁ T₂') := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | step h => exact .step (.tensorR x T₁ h)

/-- The commutation equivalence through both premises of a ⊗. -/
theorem ODeriv.Equiv.congrTensor (x : Addr) {T₁ T₁' T₂ T₂' : ODeriv S} (h₁ : ODeriv.Equiv T₁ T₁')
    (h₂ : ODeriv.Equiv T₂ T₂') : ODeriv.Equiv (.tensor x T₁ T₂) (.tensor x T₁' T₂') :=
  (h₁.congrTensorL x T₂).trans (h₂.congrTensorR x T₁')

/-! ## L4, ⅋: a root ⅋ can be made the last rule -/

/-- An axiom's placement has no connective. -/
private theorem isLit_of_ax {c : S.Cell} {ws : List Addr} {Θ : Plc}
    (h : (ODeriv.ax c ws).Of Θ) {e : Formula × Addr} (he : e ∈ Θ) : IsLit e.1 :=
  S.concl_lit c _ (List.of_mem_zip (h.ax_inv.2.symm.subset he)).1

/-- **L4, ⅋**: an o-derivation of an apart placement with a root ⅋ at `x` is equivalent to one
whose last rule is that ⅋. The ⅋ is moved down through ⅋ and ⊗ (C⅋⅋, C⊗⅋). -/
theorem ODeriv.exists_par_last {A B : Formula} {x : Addr} :
    ∀ {T : ODeriv S} {Θ : Plc}, Plc.Apart ((.par A B, x) :: Θ) → T.Of ((.par A B, x) :: Θ) →
      ∃ T₁, (ODeriv.par x T₁).Of ((.par A B, x) :: Θ) ∧ ODeriv.Equiv T (.par x T₁)
  | .ax _ _, _, _, hT => by
      have := isLit_of_ax hT List.mem_cons_self
      simp [IsLit] at this
  | .par y U, Θ, hA, hT => by
      by_cases hxy : y = x
      · subst hxy
        exact ⟨U, hT, .refl _⟩
      obtain ⟨C, D, Θ₁, p, hU⟩ := hT.par_inv
      have hmem : (Formula.par A B, x) ∈ Θ₁ := by
        rcases List.mem_cons.1 (p.subset List.mem_cons_self) with h | h
        · exact absurd (congrArg Prod.snd h).symm hxy
        · exact h
      obtain ⟨Θ₂, p₂⟩ : ∃ Θ₂, Θ₁.Perm ((Formula.par A B, x) :: Θ₂) :=
        ⟨_, List.perm_cons_erase hmem⟩
      have q : ((C, y.child .l) :: (D, y.child .r) :: Θ₁).Perm
          ((Formula.par A B, x) :: (C, y.child .l) :: (D, y.child .r) :: Θ₂) := by
        perm_count [p₂]
      have hA' := (hA.perm p).children.perm q
      obtain ⟨U₁, hU₁, e⟩ := ODeriv.exists_par_last hA' (hU.perm q)
      have hU₁' := hU₁.par_inv_of_apart hA'
      have o₁ : (ODeriv.par y (ODeriv.par x U₁)).Of ((.par C D, y) :: (.par A B, x) :: Θ₂) :=
        ODeriv.Of.par (hU₁.perm (by perm_count []))
      have o₂ : (ODeriv.par x (ODeriv.par y U₁)).Of ((.par A B, x) :: (.par C D, y) :: Θ₂) := by
        have k₁ : U₁.Of ((C, y.child .l) :: (D, y.child .r) :: (A, x.child .l) ::
            (B, x.child .r) :: Θ₂) := hU₁'.perm (by perm_count [])
        have k₂ : (ODeriv.par y U₁).Of ((A, x.child .l) :: (B, x.child .r) :: (.par C D, y) ::
            Θ₂) := (ODeriv.Of.par k₁).perm (by perm_count [])
        exact ODeriv.Of.par k₂
      have r₁ : ((Formula.par C D, y) :: (Formula.par A B, x) :: Θ₂).Perm
          ((Formula.par A B, x) :: Θ) := by perm_count [p, p₂]
      have r₂ : ((Formula.par A B, x) :: (Formula.par C D, y) :: Θ₂).Perm
          ((Formula.par A B, x) :: Θ) := by perm_count [p, p₂]
      exact ⟨_, o₂.perm r₂, (e.congrPar y).trans
        (.step (.root (o₁.perm r₁) (o₂.perm r₂) (.parPar y x U₁)))⟩
  | .tensor y U₁ U₂, Θ, hA, hT => by
      obtain ⟨C, D, Θ₁, Θ₂, p, h₁, h₂⟩ := hT.tensor_inv
      have hA₀ : Plc.Apart ((Formula.tensor C D, y) :: (Θ₁ ++ Θ₂)) := hA.perm p
      have hmem : (Formula.par A B, x) ∈ Θ₁ ++ Θ₂ := by
        rcases List.mem_cons.1 (p.subset List.mem_cons_self) with h | h
        · cases h
        · exact h
      rcases List.mem_append.1 hmem with hm | hm
      · obtain ⟨Θ₁', p₁⟩ : ∃ Θ₁', Θ₁.Perm ((Formula.par A B, x) :: Θ₁') :=
          ⟨_, List.perm_cons_erase hm⟩
        have q : ((C, y.child .l) :: Θ₁).Perm
            ((Formula.par A B, x) :: (C, y.child .l) :: Θ₁') := by perm_count [p₁]
        have hA₁ := (hA₀.child (List.sublist_append_left _ _) .l).perm q
        obtain ⟨V, hV, e⟩ := ODeriv.exists_par_last hA₁ (h₁.perm q)
        have hV' := hV.par_inv_of_apart hA₁
        have o₁ : (ODeriv.tensor y (ODeriv.par x V) U₂).Of
            ((.tensor C D, y) :: (((.par A B, x) :: Θ₁') ++ Θ₂)) :=
          ODeriv.Of.tensor (hV.perm (by perm_count [])) h₂
        have o₂ : (ODeriv.par x (ODeriv.tensor y V U₂)).Of
            ((.par A B, x) :: (.tensor C D, y) :: (Θ₁' ++ Θ₂)) := by
          have k₁ : V.Of ((C, y.child .l) :: ((A, x.child .l) :: (B, x.child .r) :: Θ₁')) :=
            hV'.perm (by perm_count [])
          have k₂ : (ODeriv.tensor y V U₂).Of ((A, x.child .l) :: (B, x.child .r) ::
              (.tensor C D, y) :: (Θ₁' ++ Θ₂)) :=
            (ODeriv.Of.tensor k₁ h₂).perm (by perm_count [])
          exact ODeriv.Of.par k₂
        have r₁ : ((Formula.tensor C D, y) :: (((Formula.par A B, x) :: Θ₁') ++ Θ₂)).Perm
            ((Formula.par A B, x) :: Θ) := by perm_count [p, p₁]
        have r₂ : ((Formula.par A B, x) :: (Formula.tensor C D, y) :: (Θ₁' ++ Θ₂)).Perm
            ((Formula.par A B, x) :: Θ) := by perm_count [p, p₁]
        exact ⟨_, o₂.perm r₂, (e.congrTensorL y U₂).trans
          (.step (.root (o₁.perm r₁) (o₂.perm r₂) (.tensorPar₁ y x V U₂)))⟩
      · obtain ⟨Θ₂', p₂⟩ : ∃ Θ₂', Θ₂.Perm ((Formula.par A B, x) :: Θ₂') :=
          ⟨_, List.perm_cons_erase hm⟩
        have q : ((D, y.child .r) :: Θ₂).Perm
            ((Formula.par A B, x) :: (D, y.child .r) :: Θ₂') := by perm_count [p₂]
        have hA₂ := (hA₀.child (List.sublist_append_right _ _) .r).perm q
        obtain ⟨V, hV, e⟩ := ODeriv.exists_par_last hA₂ (h₂.perm q)
        have hV' := hV.par_inv_of_apart hA₂
        have o₁ : (ODeriv.tensor y U₁ (ODeriv.par x V)).Of
            ((.tensor C D, y) :: (Θ₁ ++ ((.par A B, x) :: Θ₂'))) :=
          ODeriv.Of.tensor h₁ (hV.perm (by perm_count []))
        have o₂ : (ODeriv.par x (ODeriv.tensor y U₁ V)).Of
            ((.par A B, x) :: (.tensor C D, y) :: (Θ₁ ++ Θ₂')) := by
          have k₁ : V.Of ((D, y.child .r) :: ((A, x.child .l) :: (B, x.child .r) :: Θ₂')) :=
            hV'.perm (by perm_count [])
          have k₂ : (ODeriv.tensor y U₁ V).Of ((A, x.child .l) :: (B, x.child .r) ::
              (.tensor C D, y) :: (Θ₁ ++ Θ₂')) :=
            (ODeriv.Of.tensor h₁ k₁).perm (by perm_count [])
          exact ODeriv.Of.par k₂
        have r₁ : ((Formula.tensor C D, y) :: (Θ₁ ++ ((Formula.par A B, x) :: Θ₂'))).Perm
            ((Formula.par A B, x) :: Θ) := by perm_count [p, p₂]
        have r₂ : ((Formula.par A B, x) :: (Formula.tensor C D, y) :: (Θ₁ ++ Θ₂')).Perm
            ((Formula.par A B, x) :: Θ) := by perm_count [p, p₂]
        exact ⟨_, o₂.perm r₂, (e.congrTensorR y U₁).trans
          (.step (.root (o₁.perm r₁) (o₂.perm r₂) (.tensorPar₂ y x U₁ V)))⟩

/-! ## L4, ⊗: a splitting root ⊗ can be made the last rule -/

/-- A member of a placement at its head, up to order. -/
private theorem exists_perm_cons {e : Formula × Addr} {Θ : Plc} (h : e ∈ Θ) :
    ∃ Θ', Θ.Perm (e :: Θ') :=
  ⟨_, List.perm_cons_erase h⟩

/-- **A ⅋ cannot join the two sides of a splitting ⊗** (the ⅋ case of L4⊗). Walks avoiding the
⊗'s node `x`, from its two premises to the ⅋'s two premises, one each, lift from the ⅋'s premise
placement to its conclusion, where the ⅋'s node joins them. -/
private theorem not_par_across {A B C D : Formula} {x y : Addr} {Φ : Plc}
    {cells : List (PCell S)} (hxy : ¬ y.Below x) (hx : (Formula.tensor A B, x) ∈ Φ)
    (hs : (cgraph ((.par C D, y) :: Φ) cells).SplitsAt (.inr x))
    (h : ((cgraph ((C, y.child .l) :: (D, y.child .r) :: Φ) cells).ReachAvoid (.inr x)
          (vtx cells A (x.child .l)) (vtx cells C (y.child .l)) ∧
        (cgraph ((C, y.child .l) :: (D, y.child .r) :: Φ) cells).ReachAvoid (.inr x)
          (vtx cells B (x.child .r)) (vtx cells D (y.child .r))) ∨
      ((cgraph ((C, y.child .l) :: (D, y.child .r) :: Φ) cells).ReachAvoid (.inr x)
          (vtx cells A (x.child .l)) (vtx cells D (y.child .r)) ∧
        (cgraph ((C, y.child .l) :: (D, y.child .r) :: Φ) cells).ReachAvoid (.inr x)
          (vtx cells B (x.child .r)) (vtx cells C (y.child .l)))) : False := by
  have hne : ∀ s : Side, y.child s ≠ x := fun s e => hxy (by rw [← e]; exact Addr.below_child y s)
  have hv : (Sum.inr x : Addr ⊕ Addr) ≠ .inr y := fun e => hxy (by
    rw [Sum.inr.inj e]
    exact Addr.below_refl y)
  have hj := par_joins (Θ := Φ) hv (vtx_ne_inr (cells := cells) (D := C) (hne .l)).symm
    (vtx_ne_inr (cells := cells) (D := D) (hne .r)).symm
  have hocc : (Formula.tensor A B, x) ∈ Plc.occs ((Formula.par C D, y) :: Φ) :=
    Plc.mem_occs.2 ⟨_, List.mem_cons_of_mem _ hx, self_mem_occs _ _⟩
  refine not_reachAvoid_of_splitsAt hocc hs ?_
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact reachAvoid_trans (reachAvoid_unpar h₁)
      (reachAvoid_trans hj (reachAvoid_symm (reachAvoid_unpar h₂)))
  · exact reachAvoid_trans (reachAvoid_unpar h₁)
      (reachAvoid_trans (reachAvoid_symm hj) (reachAvoid_symm (reachAvoid_unpar h₂)))

/-- **L4, ⊗**: an o-derivation of an apart placement with a root ⊗ at `x` that splits its coloured
graph is equivalent to one whose last rule is that ⊗. The ⊗ is moved down through ⊗ (C⊗⊗, which
always applies) and through ⅋ (C⅋⊗: the ⅋'s premises lie on one side of `x`, since otherwise the ⅋
would join the two sides, `not_par_across`). -/
theorem ODeriv.exists_tensor_last {A B : Formula} {x : Addr} :
    ∀ {T : ODeriv S} {Θ : Plc}, Plc.Apart ((.tensor A B, x) :: Θ) →
      T.Of ((.tensor A B, x) :: Θ) →
      (cgraph ((.tensor A B, x) :: Θ) T.cells).SplitsAt (.inr x) →
      ∃ T₁ T₂, (ODeriv.tensor x T₁ T₂).Of ((.tensor A B, x) :: Θ) ∧
        ODeriv.Equiv T (.tensor x T₁ T₂)
  | .ax _ _, _, _, hT, _ => by
      have := isLit_of_ax hT List.mem_cons_self
      simp [IsLit] at this
  | .par y U, Θ, hA, hT, hs => by
      obtain ⟨C, D, Θ₁, p, hU⟩ := hT.par_inv
      have hmem : (Formula.tensor A B, x) ∈ Θ₁ := by
        rcases List.mem_cons.1 (p.subset List.mem_cons_self) with h | h
        · cases h
        · exact h
      obtain ⟨Θ₂, p₂⟩ := exists_perm_cons hmem
      have q : ((C, y.child .l) :: (D, y.child .r) :: Θ₁).Perm
          ((Formula.tensor A B, x) :: (C, y.child .l) :: (D, y.child .r) :: Θ₂) := by
        perm_count [p₂]
      have hA₀ : Plc.Apart ((Formula.par C D, y) :: Θ₁) := hA.perm p
      have hA' := hA₀.children.perm q
      have hs' : (cgraph ((Formula.tensor A B, x) :: (C, y.child .l) :: (D, y.child .r) :: Θ₂)
          U.cells).SplitsAt (.inr x) :=
        CGraph.splitsAt_of_perm (cgraph_perm _ q)
          (splitsAt_unpar (CGraph.splitsAt_of_perm (cgraph_perm _ p) hs))
      obtain ⟨V₁, V₂, hV, e⟩ := ODeriv.exists_tensor_last hA' (hU.perm q) hs'
      obtain ⟨P₁, P₂, pP, hV₁, hV₂⟩ := hV.tensor_inv_of_apart hA'
      have o₁ : (ODeriv.par y (ODeriv.tensor x V₁ V₂)).Of
          ((.par C D, y) :: (.tensor A B, x) :: Θ₂) :=
        ODeriv.Of.par (hV.perm (by perm_count []))
      have r₁ : ((Formula.par C D, y) :: (Formula.tensor A B, x) :: Θ₂).Perm
          ((Formula.tensor A B, x) :: Θ) := by perm_count [p, p₂]
      -- the sides of the ⊗ at `x`, and the ⅋'s two premises
      have hAP : Plc.Apart ((Formula.tensor A B, x) :: (P₁ ++ P₂)) := hA'.perm (pP.cons _)
      have n₁ := hV₁.net (hAP.child (List.sublist_append_left _ _) .l)
      have n₂ := hV₂.net (hAP.child (List.sublist_append_right _ _) .r)
      obtain ⟨-, -, -, hel, her⟩ := tensor_sides hAP n₁.1 n₁.2.2 n₂.1 n₂.2.2
      have hPΦ : ((Formula.tensor A B, x) :: (P₁ ++ P₂)).Perm
          ((C, y.child .l) :: (D, y.child .r) :: (Formula.tensor A B, x) :: Θ₂) := by
        perm_count [pP]
      have hnd : (U.cells.flatMap PCell.addrs).Nodup := (hT.net hA).1.addrs_nodup hA
      have hsΦ : (cgraph ((Formula.par C D, y) :: (Formula.tensor A B, x) :: Θ₂)
          (V₁.cells ++ V₂.cells)).SplitsAt (.inr x) := by
        have h := CGraph.splitsAt_of_perm (cgraph_perm U.cells r₁.symm) hs
        rwa [cgraph_perm_cells hnd (e.cells_perm : U.cells.Perm (V₁.cells ++ V₂.cells))] at h
      have hxy : ¬ y.Below x := ((Plc.apart_cons.1 hA₀).1 _ hmem).1
      have hCD : (C, y.child .l) ≠ (D, y.child .r) := fun h =>
        Addr.Side.l_ne_r (Addr.child_inj (congrArg Prod.snd h)).2
      have hC : (C, y.child .l) ∈ P₁ ++ P₂ := pP.subset List.mem_cons_self
      have hD : (D, y.child .r) ∈ P₁ ++ P₂ := pP.subset (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases List.mem_append.1 hC with hC | hC <;> rcases List.mem_append.1 hD with hD | hD
      · -- both premises of the ⅋ in the left premise of the ⊗: C⅋⊗ there
        obtain ⟨P₁'', pp₁⟩ := exists_perm_cons hC
        obtain ⟨P₁', pp₂⟩ := exists_perm_cons
          ((List.mem_cons.1 (pp₁.subset hD)).resolve_left (Ne.symm hCD))
        have k₁ : V₁.Of ((C, y.child .l) :: (D, y.child .r) :: (A, x.child .l) :: P₁') :=
          hV₁.perm (by perm_count [pp₁, pp₂])
        have k₂ : (ODeriv.par y V₁).Of ((A, x.child .l) :: (.par C D, y) :: P₁') :=
          (ODeriv.Of.par k₁).perm (by perm_count [])
        have o₂ : (ODeriv.tensor x (ODeriv.par y V₁) V₂).Of
            ((.tensor A B, x) :: (((.par C D, y) :: P₁') ++ P₂)) :=
          ODeriv.Of.tensor k₂ hV₂
        have r₂ : ((Formula.tensor A B, x) :: (((Formula.par C D, y) :: P₁') ++ P₂)).Perm
            ((Formula.tensor A B, x) :: Θ) := by perm_count [p, p₂, pP, pp₁, pp₂]
        exact ⟨_, _, o₂.perm r₂, (e.congrPar y).trans
          (.symm (.step (.root (o₂.perm r₂) (o₁.perm r₁) (.tensorPar₁ x y V₁ V₂))))⟩
      · -- the ⅋'s premises on the two sides: impossible
        exact (not_par_across hxy List.mem_cons_self hsΦ
          (.inl ⟨CGraph.reachAvoid_of_perm (cgraph_perm _ hPΦ) (hel _ hC),
            CGraph.reachAvoid_of_perm (cgraph_perm _ hPΦ) (her _ hD)⟩)).elim
      · exact (not_par_across hxy List.mem_cons_self hsΦ
          (.inr ⟨CGraph.reachAvoid_of_perm (cgraph_perm _ hPΦ) (hel _ hD),
            CGraph.reachAvoid_of_perm (cgraph_perm _ hPΦ) (her _ hC)⟩)).elim
      · -- both premises of the ⅋ in the right premise of the ⊗: C⅋⊗ there
        obtain ⟨P₂'', pp₁⟩ := exists_perm_cons hC
        obtain ⟨P₂', pp₂⟩ := exists_perm_cons
          ((List.mem_cons.1 (pp₁.subset hD)).resolve_left (Ne.symm hCD))
        have k₁ : V₂.Of ((C, y.child .l) :: (D, y.child .r) :: (B, x.child .r) :: P₂') :=
          hV₂.perm (by perm_count [pp₁, pp₂])
        have k₂ : (ODeriv.par y V₂).Of ((B, x.child .r) :: (.par C D, y) :: P₂') :=
          (ODeriv.Of.par k₁).perm (by perm_count [])
        have o₂ : (ODeriv.tensor x V₁ (ODeriv.par y V₂)).Of
            ((.tensor A B, x) :: (P₁ ++ ((.par C D, y) :: P₂'))) :=
          ODeriv.Of.tensor hV₁ k₂
        have r₂ : ((Formula.tensor A B, x) :: (P₁ ++ ((Formula.par C D, y) :: P₂'))).Perm
            ((Formula.tensor A B, x) :: Θ) := by perm_count [p, p₂, pP, pp₁, pp₂]
        exact ⟨_, _, o₂.perm r₂, (e.congrPar y).trans
          (.symm (.step (.root (o₂.perm r₂) (o₁.perm r₁) (.tensorPar₂ x y V₁ V₂))))⟩
  | .tensor y U₁ U₂, Θ, hA, hT, hs => by
      by_cases hxy : y = x
      · subst hxy
        exact ⟨U₁, U₂, hT, .refl _⟩
      obtain ⟨C, D, Θ₁, Θ₂, p, h₁, h₂⟩ := hT.tensor_inv
      have hA₀ : Plc.Apart ((Formula.tensor C D, y) :: (Θ₁ ++ Θ₂)) := hA.perm p
      have hA₁ : Plc.Apart ((C, y.child .l) :: Θ₁) := hA₀.child (List.sublist_append_left _ _) .l
      have hA₂ : Plc.Apart ((D, y.child .r) :: Θ₂) := hA₀.child (List.sublist_append_right _ _) .r
      have hs₀ : (cgraph ((Formula.tensor C D, y) :: (Θ₁ ++ Θ₂)) (U₁.cells ++ U₂.cells)).SplitsAt
          (.inr x) := CGraph.splitsAt_of_perm (cgraph_perm _ p) hs
      obtain ⟨hs₁, hs₂⟩ := splitsAt_untensor hA₀ (h₁.net hA₁).1 hs₀
      have hmem : (Formula.tensor A B, x) ∈ Θ₁ ++ Θ₂ := by
        rcases List.mem_cons.1 (p.subset List.mem_cons_self) with h | h
        · exact absurd (congrArg Prod.snd h).symm hxy
        · exact h
      rcases List.mem_append.1 hmem with hm | hm
      · -- the ⊗ at `x` in the left premise of the ⊗ at `y`
        obtain ⟨Θ₁', p₁⟩ := exists_perm_cons hm
        have q : ((C, y.child .l) :: Θ₁).Perm ((Formula.tensor A B, x) :: (C, y.child .l) :: Θ₁') :=
          by perm_count [p₁]
        have hA₁' := hA₁.perm q
        obtain ⟨V₁, V₂, hV, e⟩ := ODeriv.exists_tensor_last hA₁' (h₁.perm q)
          (CGraph.splitsAt_of_perm (cgraph_perm _ q) hs₁)
        obtain ⟨P₁, P₂, pP, hV₁, hV₂⟩ := hV.tensor_inv_of_apart hA₁'
        have o₁ : (ODeriv.tensor y (ODeriv.tensor x V₁ V₂) U₂).Of
            ((.tensor C D, y) :: (((.tensor A B, x) :: Θ₁') ++ Θ₂)) :=
          ODeriv.Of.tensor (hV.perm (by perm_count [])) h₂
        have r₁ : ((Formula.tensor C D, y) :: (((Formula.tensor A B, x) :: Θ₁') ++ Θ₂)).Perm
            ((Formula.tensor A B, x) :: Θ) := by perm_count [p, p₁]
        rcases List.mem_append.1 (pP.subset List.mem_cons_self) with hC | hC
        · -- `y·l` with the left premise of `x`: C⊗⊗ ₁₁
          obtain ⟨P₁', pp⟩ := exists_perm_cons hC
          have k₁ : V₁.Of ((C, y.child .l) :: ((A, x.child .l) :: P₁')) :=
            hV₁.perm (by perm_count [pp])
          have k₂ : (ODeriv.tensor y V₁ U₂).Of
              ((A, x.child .l) :: ((.tensor C D, y) :: (P₁' ++ Θ₂))) :=
            (ODeriv.Of.tensor k₁ h₂).perm (by perm_count [])
          have o₂ : (ODeriv.tensor x (ODeriv.tensor y V₁ U₂) V₂).Of
              ((.tensor A B, x) :: (((.tensor C D, y) :: (P₁' ++ Θ₂)) ++ P₂)) :=
            ODeriv.Of.tensor k₂ hV₂
          have r₂ : ((Formula.tensor A B, x) :: (((Formula.tensor C D, y) :: (P₁' ++ Θ₂)) ++
              P₂)).Perm ((Formula.tensor A B, x) :: Θ) := by perm_count [p, p₁, pP, pp]
          exact ⟨_, _, o₂.perm r₂, (e.congrTensorL y U₂).trans
            (.symm (.step (.root (o₂.perm r₂) (o₁.perm r₁) (.tensorTensor₁₁ x y V₁ U₂ V₂))))⟩
        · -- `y·l` with the right premise of `x`: C⊗⊗ ₂₁
          obtain ⟨P₂', pp⟩ := exists_perm_cons hC
          have k₁ : V₂.Of ((C, y.child .l) :: ((B, x.child .r) :: P₂')) :=
            hV₂.perm (by perm_count [pp])
          have k₂ : (ODeriv.tensor y V₂ U₂).Of
              ((B, x.child .r) :: ((.tensor C D, y) :: (P₂' ++ Θ₂))) :=
            (ODeriv.Of.tensor k₁ h₂).perm (by perm_count [])
          have o₂ : (ODeriv.tensor x V₁ (ODeriv.tensor y V₂ U₂)).Of
              ((.tensor A B, x) :: (P₁ ++ ((.tensor C D, y) :: (P₂' ++ Θ₂)))) :=
            ODeriv.Of.tensor hV₁ k₂
          have r₂ : ((Formula.tensor A B, x) :: (P₁ ++ ((Formula.tensor C D, y) ::
              (P₂' ++ Θ₂)))).Perm ((Formula.tensor A B, x) :: Θ) := by perm_count [p, p₁, pP, pp]
          exact ⟨_, _, o₂.perm r₂, (e.congrTensorL y U₂).trans
            (.symm (.step (.root (o₂.perm r₂) (o₁.perm r₁) (.tensorTensor₂₁ x y V₂ U₂ V₁))))⟩
      · -- the ⊗ at `x` in the right premise of the ⊗ at `y`
        obtain ⟨Θ₂', p₂⟩ := exists_perm_cons hm
        have q : ((D, y.child .r) :: Θ₂).Perm ((Formula.tensor A B, x) :: (D, y.child .r) :: Θ₂') :=
          by perm_count [p₂]
        have hA₂' := hA₂.perm q
        obtain ⟨V₁, V₂, hV, e⟩ := ODeriv.exists_tensor_last hA₂' (h₂.perm q)
          (CGraph.splitsAt_of_perm (cgraph_perm _ q) hs₂)
        obtain ⟨P₁, P₂, pP, hV₁, hV₂⟩ := hV.tensor_inv_of_apart hA₂'
        have o₁ : (ODeriv.tensor y U₁ (ODeriv.tensor x V₁ V₂)).Of
            ((.tensor C D, y) :: (Θ₁ ++ ((.tensor A B, x) :: Θ₂'))) :=
          ODeriv.Of.tensor h₁ (hV.perm (by perm_count []))
        have r₁ : ((Formula.tensor C D, y) :: (Θ₁ ++ ((Formula.tensor A B, x) :: Θ₂'))).Perm
            ((Formula.tensor A B, x) :: Θ) := by perm_count [p, p₂]
        rcases List.mem_append.1 (pP.subset List.mem_cons_self) with hD | hD
        · -- `y·r` with the left premise of `x`: C⊗⊗ ₁₂
          obtain ⟨P₁', pp⟩ := exists_perm_cons hD
          have k₁ : V₁.Of ((D, y.child .r) :: ((A, x.child .l) :: P₁')) :=
            hV₁.perm (by perm_count [pp])
          have k₂ : (ODeriv.tensor y U₁ V₁).Of
              ((A, x.child .l) :: ((.tensor C D, y) :: (Θ₁ ++ P₁'))) :=
            (ODeriv.Of.tensor h₁ k₁).perm (by perm_count [])
          have o₂ : (ODeriv.tensor x (ODeriv.tensor y U₁ V₁) V₂).Of
              ((.tensor A B, x) :: (((.tensor C D, y) :: (Θ₁ ++ P₁')) ++ P₂)) :=
            ODeriv.Of.tensor k₂ hV₂
          have r₂ : ((Formula.tensor A B, x) :: (((Formula.tensor C D, y) :: (Θ₁ ++ P₁')) ++
              P₂)).Perm ((Formula.tensor A B, x) :: Θ) := by perm_count [p, p₂, pP, pp]
          exact ⟨_, _, o₂.perm r₂, (e.congrTensorR y U₁).trans
            (.symm (.step (.root (o₂.perm r₂) (o₁.perm r₁) (.tensorTensor₁₂ x y U₁ V₁ V₂))))⟩
        · -- `y·r` with the right premise of `x`: C⊗⊗ ₂₂
          obtain ⟨P₂', pp⟩ := exists_perm_cons hD
          have k₁ : V₂.Of ((D, y.child .r) :: ((B, x.child .r) :: P₂')) :=
            hV₂.perm (by perm_count [pp])
          have k₂ : (ODeriv.tensor y U₁ V₂).Of
              ((B, x.child .r) :: ((.tensor C D, y) :: (Θ₁ ++ P₂'))) :=
            (ODeriv.Of.tensor h₁ k₁).perm (by perm_count [])
          have o₂ : (ODeriv.tensor x V₁ (ODeriv.tensor y U₁ V₂)).Of
              ((.tensor A B, x) :: (P₁ ++ ((.tensor C D, y) :: (Θ₁ ++ P₂')))) :=
            ODeriv.Of.tensor hV₁ k₂
          have r₂ : ((Formula.tensor A B, x) :: (P₁ ++ ((Formula.tensor C D, y) ::
              (Θ₁ ++ P₂')))).Perm ((Formula.tensor A B, x) :: Θ) := by perm_count [p, p₂, pP, pp]
          exact ⟨_, _, o₂.perm r₂, (e.congrTensorR y U₁).trans
            (.symm (.step (.root (o₂.perm r₂) (o₁.perm r₁) (.tensorTensor₂₂ x y U₁ V₂ V₁))))⟩

/-! ## L2: a root ⊗ determines its premises -/

/-- Cells with pairwise distinct addresses, none empty, are pairwise distinct. -/
private theorem nodup_of_addrs_nodup : ∀ {cells : List (PCell S)},
    (cells.flatMap PCell.addrs).Nodup → (∀ c ∈ cells, c.addrs ≠ []) → cells.Nodup
  | [], _, _ => List.nodup_nil
  | c :: cs, hnd, hne => by
      rw [List.flatMap_cons, List.nodup_append] at hnd
      refine List.nodup_cons.2 ⟨fun hc => ?_,
        nodup_of_addrs_nodup hnd.2.1 fun c' h => hne c' (List.mem_cons_of_mem _ h)⟩
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hne c List.mem_cons_self)
      exact hnd.2.2 a ha a (List.mem_flatMap.2 ⟨c, hc, ha⟩) rfl

/-- **L2**: two o-derivations of one apart placement, with a root ⊗ at `x` and the same cells up
to order, have premises with the same placements and the same cells up to order. The premises'
cells and formulas are the two sides of `x` in the coloured graph (`tensor_sides_iff`), which the
placement and the cells determine. -/
theorem ODeriv.tensor_premises_eq {A B : Formula} {x : Addr} {Θ : Plc} {T₁ T₂ T₁' T₂' : ODeriv S}
    (hA : Plc.Apart ((.tensor A B, x) :: Θ))
    (hT : (ODeriv.tensor x T₁ T₂).Of ((.tensor A B, x) :: Θ))
    (hT' : (ODeriv.tensor x T₁' T₂').Of ((.tensor A B, x) :: Θ))
    (hc : (T₁.cells ++ T₂.cells).Perm (T₁'.cells ++ T₂'.cells)) :
    ∃ Θ₁ Θ₂, Θ.Perm (Θ₁ ++ Θ₂) ∧ T₁.Of ((A, x.child .l) :: Θ₁) ∧
      T₁'.Of ((A, x.child .l) :: Θ₁) ∧ T₂.Of ((B, x.child .r) :: Θ₂) ∧
      T₂'.Of ((B, x.child .r) :: Θ₂) ∧ T₁.cells.Perm T₁'.cells ∧ T₂.cells.Perm T₂'.cells := by
  obtain ⟨Θ₁, Θ₂, p, h₁, h₂⟩ := hT.tensor_inv_of_apart hA
  obtain ⟨Θ₁', Θ₂', p', h₁', h₂'⟩ := hT'.tensor_inv_of_apart hA
  have hA₀ : Plc.Apart ((Formula.tensor A B, x) :: (Θ₁ ++ Θ₂)) := hA.perm (p.cons _)
  have hA₀' : Plc.Apart ((Formula.tensor A B, x) :: (Θ₁' ++ Θ₂')) := hA.perm (p'.cons _)
  have n₁ := h₁.net (hA₀.child (List.sublist_append_left _ _) .l)
  have n₂ := h₂.net (hA₀.child (List.sublist_append_right _ _) .r)
  have n₁' := h₁'.net (hA₀'.child (List.sublist_append_left _ _) .l)
  have n₂' := h₂'.net (hA₀'.child (List.sublist_append_right _ _) .r)
  obtain ⟨c₁, -, e₁, -⟩ := tensor_sides_iff hA₀ n₁.1 n₁.2.2 n₂.1 n₂.2.2
  obtain ⟨c₁', -, e₁', -⟩ := tensor_sides_iff hA₀' n₁'.1 n₁'.2.2 n₂'.1 n₂'.2.2
  have hcov := Covers.append n₁.1 n₂.1
  have hcov' := Covers.append n₁'.1 n₂'.1
  have hnd := hcov.addrs_nodup hA₀.tensor_premises
  have hnd' := hcov'.addrs_nodup hA₀'.tensor_premises
  have pΘ : (Θ₁ ++ Θ₂).Perm (Θ₁' ++ Θ₂') := p.symm.trans p'
  -- the left sides of the two decompositions are one side
  have side : ∀ z, tensorSide (Θ₁ ++ Θ₂) (T₁.cells ++ T₂.cells) A B x .l z ↔
      tensorSide (Θ₁' ++ Θ₂') (T₁'.cells ++ T₂'.cells) A B x .l z :=
    fun z => ⟨tensorSide_perm hnd hc pΘ, tensorSide_perm hnd' hc.symm pΘ.symm⟩
  have hv : ∀ (D : Formula) (u : Addr),
      vtx (T₁.cells ++ T₂.cells) D u = vtx (T₁'.cells ++ T₂'.cells) D u :=
    fun _ u => vtx_congr fun _ => holder_perm hnd hc u
  -- the left premises' cells
  have hnc := nodup_of_addrs_nodup hnd fun c hc' => hcov.addrs_ne_nil hc'
  have hnc' := nodup_of_addrs_nodup hnd' fun c hc' => hcov'.addrs_ne_nil hc'
  have q₁ : T₁.cells.Perm T₁'.cells := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_append.1 hnc).1
      (List.nodup_append.1 hnc').1).2 fun c => ⟨fun h => ?_, fun h => ?_⟩
    · exact (c₁' c (hc.subset (List.mem_append_left _ h))).1
        ((side _).1 ((c₁ c (List.mem_append_left _ h)).2 h))
    · exact (c₁ c (hc.symm.subset (List.mem_append_left _ h))).1
        ((side _).2 ((c₁' c (List.mem_append_left _ h)).2 h))
  -- the left premises' formulas
  have hnΘ : (Θ₁ ++ Θ₂).Nodup := (hA₀.of_cons).nodup
  have hnΘ' : (Θ₁' ++ Θ₂').Nodup := (hA₀'.of_cons).nodup
  have q₂ : Θ₁.Perm Θ₁' := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_append.1 hnΘ).1
      (List.nodup_append.1 hnΘ').1).2 fun e => ⟨fun h => ?_, fun h => ?_⟩
    · refine (e₁' e (pΘ.subset (List.mem_append_left _ h))).1 ?_
      rw [← hv]
      exact (side _).1 ((e₁ e (List.mem_append_left _ h)).2 h)
    · refine (e₁ e (pΘ.symm.subset (List.mem_append_left _ h))).1 ?_
      rw [hv]
      exact (side _).2 ((e₁' e (List.mem_append_left _ h)).2 h)
  -- the right premises, by cancellation
  have q₃ : Θ₂.Perm Θ₂' :=
    (List.perm_append_left_iff Θ₁).1 (pΘ.trans (q₂.symm.append_right _))
  have q₄ : T₂.cells.Perm T₂'.cells :=
    (List.perm_append_left_iff T₁.cells).1 (hc.trans (q₁.symm.append_right _))
  exact ⟨Θ₁, Θ₂, p, h₁, h₁'.perm (q₂.symm.cons _), h₂, h₂'.perm (q₃.symm.cons _), q₁, q₄⟩

/-! ## Theorem K -/

/-- **Theorem K, ⟹**: two o-derivations of one apart placement with the same cells, up to order,
are related by the commutations. By induction on the second (Appendix B of the design): its last
rule is made the first's last rule, by L4⅋ (`exists_par_last`) or L4⊗ (`exists_tensor_last`, the ⊗
splitting by `tensor_sides`); the premises then have the same placements and cells (L2,
`tensor_premises_eq`). An axiom's placement has no connective, so both are that axiom. -/
theorem ODeriv.equiv_of_cells_perm : ∀ {T' T : ODeriv S} {Θ : Plc}, Θ.Apart → T.Of Θ →
    T'.Of Θ → T.cells.Perm T'.cells → ODeriv.Equiv T T'
  | .ax _ _, T, _, _, hT, hT', hc => by
      cases T with
      | ax c₀ ws₀ =>
          cases List.singleton_perm_singleton.1 hc
          exact .refl _
      | par y U =>
          obtain ⟨C, D, Θ₀, p, -⟩ := hT.par_inv
          have := isLit_of_ax hT' (p.symm.subset List.mem_cons_self)
          simp [IsLit] at this
      | tensor y U₁ U₂ =>
          obtain ⟨C, D, Θ₁, Θ₂, p, -, -⟩ := hT.tensor_inv
          have := isLit_of_ax hT' (p.symm.subset List.mem_cons_self)
          simp [IsLit] at this
  | .par x U', T, _, hA, hT, hT', hc => by
      obtain ⟨A, B, Θ₀, p, hU'⟩ := hT'.par_inv
      have hA₀ : Plc.Apart ((Formula.par A B, x) :: Θ₀) := hA.perm p
      obtain ⟨U, hU, e⟩ := ODeriv.exists_par_last hA₀ (hT.perm p)
      exact e.trans (ODeriv.Equiv.congrPar x (ODeriv.equiv_of_cells_perm hA₀.children
        (hU.par_inv_of_apart hA₀) hU' (e.cells_perm.symm.trans hc)))
  | .tensor x U₁' U₂', T, _, hA, hT, hT', hc => by
      obtain ⟨A, B, Θ₁, Θ₂, p, h₁', h₂'⟩ := hT'.tensor_inv
      have hA₀ : Plc.Apart ((Formula.tensor A B, x) :: (Θ₁ ++ Θ₂)) := hA.perm p
      have n₁ := h₁'.net (hA₀.child (List.sublist_append_left _ _) .l)
      have n₂ := h₂'.net (hA₀.child (List.sublist_append_right _ _) .r)
      obtain ⟨hs, -⟩ := tensor_sides hA₀ n₁.1 n₁.2.2 n₂.1 n₂.2.2
      have hnd := (Covers.append n₁.1 n₂.1).addrs_nodup hA₀.tensor_premises
      have hc' : (U₁'.cells ++ U₂'.cells).Perm T.cells := hc.symm
      rw [cgraph_perm_cells hnd hc'] at hs
      obtain ⟨V₁, V₂, hV, e⟩ := ODeriv.exists_tensor_last hA₀ (hT.perm p) hs
      obtain ⟨Φ₁, Φ₂, pΦ, hV₁, hU₁', hV₂, hU₂', c₁, c₂⟩ :=
        ODeriv.tensor_premises_eq hA₀ hV (ODeriv.Of.tensor h₁' h₂') (e.cells_perm.symm.trans hc)
      have hA₁ : Plc.Apart ((Formula.tensor A B, x) :: (Φ₁ ++ Φ₂)) := hA₀.perm (pΦ.cons _)
      exact e.trans (ODeriv.Equiv.congrTensor x
        (ODeriv.equiv_of_cells_perm (hA₁.child (List.sublist_append_left _ _) .l) hV₁ hU₁' c₁)
        (ODeriv.equiv_of_cells_perm (hA₁.child (List.sublist_append_right _ _) .r) hV₂ hU₂' c₂))

/-- **Theorem K, the commutation layer**: two o-derivations of one apart placement have the same
placed cells, up to order, exactly when they are related by the MLL commutations. -/
theorem commutationLayer : CommutationLayer := fun _ _ hA _ _ hT hT' =>
  ⟨ODeriv.equiv_of_cells_perm hA hT hT', ODeriv.Equiv.cells_perm⟩

end TranscendentalSyntax.MLL.CellNets
