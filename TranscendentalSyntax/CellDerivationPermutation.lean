import TranscendentalSyntax.CellNetDesequentialisation

/-!
# Cell nets: permuting a placement

Supporting lemmas for `CellSequentialisation`.

- **Derivations** (`CDeriv.exists_perm`). A derivation of `Γ` placed at `ws` gives a derivation of
  every permuted conclusion, with the same cells up to order. Adjacent exchanges realise the
  permutation, and an exchange moves no cell.
- **Nets** (`CNet.ofPerm`). A net on a placement is a net on any permutation of it, with the same
  cells. When the placement is apart, its incidence multigraphs do not change (`incidence_perm`),
  so correctness and connectedness are kept.

**Its place.** A supporting module (role S): the bookkeeping of order for the sequentialisation of
cell nets (#58, C3; promotion package 5).

**Changes from the research proofs.** The research module
`TranscendentalSyntax/CellDerivationPermutation.lean` of branch `research/c3-cell-nets` at
59f08f1, whole, unchanged but for the names of package 5's earlier PRs.
-/

namespace TranscendentalSyntax.MLL.CellNets

variable {S : CellSig}

/-- A derivation, read at an equal conclusion. -/
def CDeriv.cast {Γ Γ' : List Formula} (h : Γ = Γ') (d : CDeriv S Γ) : CDeriv S Γ' := h ▸ d

theorem CDeriv.cellsAt_cast {Γ Γ' : List Formula} (h : Γ = Γ') (d : CDeriv S Γ) (ws : List Addr) :
    (d.cast h).cellsAt ws = d.cellsAt ws := by
  subst h
  rfl

/-- Exchanges realise any permutation of a placed conclusion, behind a fixed prefix. -/
theorem CDeriv.exists_perm_aux {L L' : List (Formula × Addr)} (hp : L.Perm L') :
    ∀ (pre : List (Formula × Addr)) (d : CDeriv S ((pre ++ L).map Prod.fst)),
      ∃ d' : CDeriv S ((pre ++ L').map Prod.fst),
        (d'.cellsAt ((pre ++ L').map Prod.snd)).Perm (d.cellsAt ((pre ++ L).map Prod.snd)) := by
  induction hp with
  | nil => exact fun _ d => ⟨d, List.Perm.refl _⟩
  | @cons x l₁ l₂ _ ih =>
      intro pre d
      have e₁ : pre ++ x :: l₁ = (pre ++ [x]) ++ l₁ := by simp
      have e₂ : pre ++ x :: l₂ = (pre ++ [x]) ++ l₂ := by simp
      obtain ⟨d', hd'⟩ := ih (pre ++ [x]) (d.cast (by rw [e₁]))
      refine ⟨d'.cast (by rw [e₂]), ?_⟩
      have s₁ : (pre ++ x :: l₁).map Prod.snd = (pre ++ [x] ++ l₁).map Prod.snd := by rw [e₁]
      have s₂ : (pre ++ x :: l₂).map Prod.snd = (pre ++ [x] ++ l₂).map Prod.snd := by rw [e₂]
      rw [CDeriv.cellsAt_cast, s₁, s₂]
      rwa [CDeriv.cellsAt_cast] at hd'
  | swap x y l =>
      intro pre d
      have h₁ : (pre ++ y :: x :: l).map Prod.fst =
          pre.map Prod.fst ++ y.1 :: x.1 :: l.map Prod.fst := by simp
      have h₂ : pre.map Prod.fst ++ x.1 :: y.1 :: l.map Prod.fst =
          (pre ++ x :: y :: l).map Prod.fst := by simp
      refine ⟨(CDeriv.exch (pre.map Prod.fst) (d.cast h₁)).cast h₂, ?_⟩
      rw [CDeriv.cellsAt_cast, CDeriv.cellsAt_exch, CDeriv.cellsAt_cast]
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

/-- **A derivation of a permuted placement, with the same cells up to order.** -/
theorem CDeriv.exists_perm {Γ Γ' : List Formula} {ws ws' : List Addr} (d : CDeriv S Γ)
    (hl : ws.length = Γ.length) (hl' : ws'.length = Γ'.length)
    (h : (Γ.zip ws).Perm (Γ'.zip ws')) :
    ∃ d' : CDeriv S Γ', (d'.cellsAt ws').Perm (d.cellsAt ws) := by
  have f₁ : (Γ.zip ws).map Prod.fst = Γ := List.map_fst_zip (by omega)
  have s₁ : (Γ.zip ws).map Prod.snd = ws := List.map_snd_zip (by omega)
  have f₂ : (Γ'.zip ws').map Prod.fst = Γ' := List.map_fst_zip (by omega)
  have s₂ : (Γ'.zip ws').map Prod.snd = ws' := List.map_snd_zip (by omega)
  obtain ⟨d', hd'⟩ := CDeriv.exists_perm_aux h [] (d.cast (by simp [f₁]))
  refine ⟨d'.cast (by simp [f₂]), ?_⟩
  rw [CDeriv.cellsAt_cast]
  simp only [List.nil_append, s₁, s₂, CDeriv.cellsAt_cast] at hd'
  exact hd'

/-- **Incidence does not see the order of an apart placement.** -/
theorem incidence_perm {Θ Θ' : Plc} {cells : List (PCell S)} (hA : Θ.Apart) (hp : Θ.Perm Θ')
    (hcov : Covers Θ cells) (σ : Switching) : incidence Θ' cells σ = incidence Θ cells σ := by
  refine incidence_congr fun p hp' => ?_
  obtain ⟨c, hc, q, hq, e⟩ := Plc.exists_comps σ (cellAddrs_leaf hcov hp')
  rw [← e, Plc.compOf_eq hA σ hc hq, Plc.compOf_eq (hA.perm hp) σ (hp.subset hc) hq]

theorem CNet.covers {Θ : Plc} (N : CNet S Θ) : Covers Θ N.cells := ⟨N.length_eq, N.cover⟩

/-- **A net moved to a permuted placement**: the same cells. -/
def CNet.ofPerm {Θ Θ' : Plc} (h : Θ.Perm Θ') (N : CNet S Θ) : CNet S Θ' :=
  ⟨N.cells, N.length_eq, N.cover.trans (h.flatMap_right _)⟩

@[simp] theorem CNet.ofPerm_cells {Θ Θ' : Plc} (h : Θ.Perm Θ') (N : CNet S Θ) :
    (N.ofPerm h).cells = N.cells := rfl

theorem CNet.ofPerm_correct {Θ Θ' : Plc} (hA : Θ.Apart) (h : Θ.Perm Θ') (N : CNet S Θ)
    (hN : N.Correct) : (N.ofPerm h).Correct := fun σ => by
  show (incidence Θ' N.cells σ).Acyclic
  rw [incidence_perm hA h N.covers σ]
  exact hN σ

theorem CNet.ofPerm_connected {Θ Θ' : Plc} (hA : Θ.Apart) (h : Θ.Perm Θ') (N : CNet S Θ)
    (hC : N.Connected) : (N.ofPerm h).Connected := fun σ => by
  show (incidence Θ' N.cells σ).Connected
  rw [incidence_perm hA h N.covers σ]
  exact hC σ

end TranscendentalSyntax.MLL.CellNets
