import TranscendentalSyntax.CellDerivationMoves

/-!
# O-derivations: erasure, inversion, and the commutations

The facts about o-derivations that both layers of the proof identity of cell derivations use:
the exchange layer (`CellDerivationExchange`), the commutation layer
(`CellDerivationCommutation`), and their assembly (`CellProofIdentity`). The module imports only
the interface `CellDerivationMoves`.

- **Erasures** (`CDeriv.cells_erase`, `CDeriv.erase_of`). An erasure has the derivation's cells,
  when the placement has the conclusion's length, and derives its placement.
- **Inversions** (`ODeriv.Of.ax_inv`, `ODeriv.Of.par_inv`, `ODeriv.Of.tensor_inv`). `ODeriv.Of`
  is closed under permutation, so an o-derivation of a placement ends with its root rule, up to
  the order of the placement.
- **Every valid o-derivation is an erasure** (`ODeriv.exists_cderiv`), by induction on `Of`: each
  rule is the derivation's rule, and a permutation is realised by exchanges, which do not change
  the erasure. This is the existence half of a canonical form.
- **An o-derivation determines its apart placement**, up to order (`ODeriv.Of.perm_of_apart`): an
  apart placement holds one entry at each address.
- **Commutations** (`ODeriv.StepIn.of_iff`, `ODeriv.StepIn.cells_perm`, and the same for
  `ODeriv.Equiv`). A commutation keeps the cells up to order, and keeps the apart placements an
  o-derivation derives. The congruences (`ODeriv.Equiv.congrPar`, `ODeriv.Equiv.congrTensor`) lift
  the equivalence through the rules.

**Its place.** A supporting module (role S): the bookkeeping of o-derivations that the two layers
of proof identity share (#58, C3; promotion package 6). Until a layer imports it, in package 6's
PR C or D, it is a root entry by exemption.

**Scope: where apartness is needed.** Two statements hold only at apart placements, and assume
it. Both counterexamples are by hand (#58, issuecomment-7172608618).
- `ODeriv.Of.perm_of_apart`: with a cell `c` concluding `X, Y, Z`, `par x (ax c [x·l, x·r, x·l])`
  derives both `X ⅋ Y` and `Z ⅋ Y` at `x`.
- `ODeriv.StepIn.of_iff`: with a cell concluding `X0, …, X3` at `x·l, x·r, x·l·l, x·l·r`, the
  o-derivations `⅋x(⅋x·l U)` and `⅋x·l(⅋x U)` are one C⅋⅋ step apart, but only the first derives
  `[((X2 ⅋ X3) ⅋ X1, x), (X0, x·l)]`.

Every use in proof identity is at an apart placement.

**Sources.** [derived] in #58 (issuecomment-7171231671), proved here [Lean].

**Changes from the research proofs.** The research module `TranscendentalSyntax/ODerivations.lean`
of branch `research/c3-cell-identity` at 9e170ce, whole and unchanged. The header is new.
-/

namespace TranscendentalSyntax.MLL.CellNets

variable {S : CellSig}

/-! ## Erasures -/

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

end TranscendentalSyntax.MLL.CellNets
