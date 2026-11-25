import TranscendentalSyntax.CellDerivationPermutation

/-!
# Cell nets: removing a root ⅋ (W2.5)

Supporting lemmas for `CellSequentialisation`.

- **Removing a root ⅋** (`CNet.unpar`): a net on `(A ⅋ B, w) :: Θ` is a net on
  `(A, w·l) :: (B, w·r) :: Θ`, with the same cells. For every switching σ the premise placement's
  incidence multigraph is the conclusion's with the component `w` renamed `w·(σ w)`, its kept
  premise; the renaming is injective on vertices, so a correct, connected net stays correct and
  connected (`CNet.unpar_correct_connected`).
-/

namespace TranscendentalSyntax.MLL.CellNets

open LocalYeo

variable {S : CellSig}

theorem topRename_topRename {t x r : Addr} (h : r ≠ t) :
    topRename x t (topRename t x r) = r := by
  unfold topRename
  by_cases hr : r = x
  · simp [hr]
  · simp [hr, h]

theorem topRename_ne_self {t x r : Addr} (h : t ≠ x) : topRename t x r ≠ x := by
  unfold topRename
  by_cases hr : r = x
  · simp [hr, h]
  · simp [hr]

/-- An incidence multigraph of a placement with leaves has an edge. -/
theorem incidence_ne_nil {Θ : Plc} {cells : List (PCell S)} (hcov : Covers Θ cells)
    (hne : Θ.leaves ≠ []) (σ : Switching) : incidence Θ cells σ ≠ [] := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨p, hp, -⟩ := leaf_mem_cellAddrs hcov (List.mem_map_of_mem (f := Prod.snd) hx)
  rw [incidence_eq]
  exact List.ne_nil_of_mem (List.mem_map_of_mem hp)

theorem CNet.isTree {Θ : Plc} (N : CNet S Θ) (hN : N.Correct) (hC : N.Connected)
    (hne : Θ.leaves ≠ []) (σ : Switching) : (incidence Θ N.cells σ).IsTree :=
  ⟨incidence_ne_nil N.covers hne σ, hN σ, hC σ⟩

theorem leaves_par (A B : Formula) (w : Addr) (Θ : Plc) :
    Plc.leaves ((Formula.par A B, w) :: Θ) = Plc.leaves ((A, w.child .l) :: (B, w.child .r) :: Θ) := by
  simp [Plc.leaves_cons, litLeaves, List.append_assoc]

/-- **W2.5: a net on a placement with a root ⅋, read on its premises**: the same cells. -/
def CNet.unpar {A B : Formula} {w : Addr} {Θ : Plc} (N : CNet S ((.par A B, w) :: Θ)) :
    CNet S ((A, w.child .l) :: (B, w.child .r) :: Θ) :=
  ⟨N.cells, N.length_eq, leaves_par A B w Θ ▸ N.cover⟩

@[simp] theorem CNet.unpar_cells {A B : Formula} {w : Addr} {Θ : Plc}
    (N : CNet S ((.par A B, w) :: Θ)) : N.unpar.cells = N.cells := rfl

/-- **W2.5: removing a root ⅋ keeps a net correct and connected.** -/
theorem CNet.unpar_correct_connected {A B : Formula} {w : Addr} {Θ : Plc}
    (hA : Plc.Apart ((Formula.par A B, w) :: Θ)) (N : CNet S ((.par A B, w) :: Θ))
    (hN : N.Correct) (hC : N.Connected) : N.unpar.Correct ∧ N.unpar.Connected := by
  have hA' : Plc.Apart ((A, w.child .l) :: (B, w.child .r) :: Θ) := hA.children
  have hcov' : Covers ((A, w.child .l) :: (B, w.child .r) :: Θ) N.cells := N.unpar.covers
  have hne : Plc.leaves ((Formula.par A B, w) :: Θ) ≠ [] := by
    rw [Plc.leaves_cons]
    exact fun h => litLeaves_ne_nil _ _ (List.append_eq_nil_iff.1 h).1
  have key : ∀ σ, (incidence ((A, w.child .l) :: (B, w.child .r) :: Θ) N.cells σ).IsTree := by
    intro σ
    have hfree : ∀ c ∈ (A, w.child .l) :: (B, w.child .r) :: Θ, ¬ c.2.Below w := by
      intro c hc
      obtain ⟨hw, -⟩ := Plc.apart_cons.1 hA
      rcases List.mem_cons.1 hc with rfl | hc
      · exact Addr.not_child_below w .l
      rcases List.mem_cons.1 hc with rfl | hc
      · exact Addr.not_child_below w .r
      · exact (hw c hc).2
    rw [incidence_rename (Θ := (Formula.par A B, w) :: Θ) (σ := σ)
      (topRename (w.child (σ w)) w) fun p hp => ?_]
    · refine CGraph.IsTree.map ?_ (N.isTree hN hC hne σ)
      refine renameC_inj fun hx => ?_
      obtain ⟨p, hp, h | h⟩ := mem_incidence_vertices hx
      · exact Sum.inr_ne_inl h
      · have hu := cellAddrs_leaf hcov' hp
        rw [compOf_par_premise hA σ hu] at h
        exact topRename_ne_self (Addr.child_ne w (σ w)).symm (Sum.inr.inj h).symm
    · have hu := cellAddrs_leaf hcov' hp
      rw [compOf_par_premise hA σ hu, topRename_topRename
        (compOf_ne_of_apart hA' σ hu hfree)]
  exact ⟨fun σ => (key σ).2.1, fun σ => (key σ).2.2⟩

end TranscendentalSyntax.MLL.CellNets
