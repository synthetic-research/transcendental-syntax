import TranscendentalSyntax.CellNetDesequentialisation
import TranscendentalSyntax.CellNetSplitting
import TranscendentalSyntax.CellNetColouring
import TranscendentalSyntax.LocalYeoPerm

/-!
# The sequentialisation of cell nets

The two theorems of `CellNets`, for nets whose axioms are cells of any arity.

- **Desequentialisation** (`desequentialises`): the cells of a derivation, placed at an apart
  placement of its conclusion, cover the placement and form a correct, connected net. For every
  switching the incidence multigraph is a tree (`cellsAt_covers_isTree`), by induction on the
  derivation: an axiom gives a star, ⅋ renames the kept premise's component, ⊗ glues the two
  premises' trees at the merged component, and exchange permutes the placement.
- **Sequentialisation**, by induction on the connectives. Its ⅋ step (`seq_par`): a root ⅋ is
  moved to the head (`CNet.ofPerm`), removed (`CNet.unpar`), and put back by the ⅋ rule, with
  exchanges restoring the order (`CDeriv.exists_perm`). Its ⊗ step starts from a splitting root
  ⊗ (`exists_splitting_tensor`), moved to the head (`exists_head_splitting_tensor`); splitting does
  not depend on the order of the coloured graph's edges (`CGraph.splitsAt_of_perm`).
-/

namespace TranscendentalSyntax.MLL.CellNets

variable {S : CellSig}

/-- **Derivations give correct, connected nets** (desequentialisation). -/
theorem desequentialises : Desequentialises := desequentialises_cells

theorem zip_fst_snd {α β : Type} : ∀ (L : List (α × β)), (L.map Prod.fst).zip (L.map Prod.snd) = L
  | [] => rfl
  | x :: L => by simp [zip_fst_snd L]

/-- A derivation of a permuted placement, from one of the placement. -/
theorem exists_perm_plc {Θ Θ' : Plc} (hp : Θ.Perm Θ') (d : CDeriv S (Θ.map Prod.fst)) :
    ∃ d' : CDeriv S (Θ'.map Prod.fst),
      (d'.cellsAt (Θ'.map Prod.snd)).Perm (d.cellsAt (Θ.map Prod.snd)) :=
  CDeriv.exists_perm d (by simp) (by simp) (by rw [zip_fst_snd, zip_fst_snd]; exact hp)

/-- **The ⅋ step**: a net with a root ⅋ is sequentialised by sequentialising its premise net. -/
theorem seq_par {A B : Formula} {w : Addr} {Θ Θ' : Plc}
    (hp : Θ.Perm ((Formula.par A B, w) :: Θ')) (hA : Θ.Apart) (N : CNet S Θ) (hN : N.Correct)
    (hC : N.Connected)
    (ih : ∀ N' : CNet S ((A, w.child .l) :: (B, w.child .r) :: Θ'), N'.Correct → N'.Connected →
      ∃ d : CDeriv S (((A, w.child .l) :: (B, w.child .r) :: Θ').map Prod.fst),
        (d.cellsAt (((A, w.child .l) :: (B, w.child .r) :: Θ').map Prod.snd)).Perm N'.cells) :
    ∃ d : CDeriv S (Θ.map Prod.fst), (d.cellsAt (Θ.map Prod.snd)).Perm N.cells := by
  have hA₁ : Plc.Apart ((Formula.par A B, w) :: Θ') := hA.perm hp
  let N₁ := N.ofPerm hp
  obtain ⟨hN₂, hC₂⟩ := CNet.unpar_correct_connected hA₁ N₁
    (CNet.ofPerm_correct hA hp N hN) (CNet.ofPerm_connected hA hp N hC)
  obtain ⟨d₂, hd₂⟩ := ih N₁.unpar hN₂ hC₂
  let d₁ : CDeriv S (((Formula.par A B, w) :: Θ').map Prod.fst) := CDeriv.par d₂
  have hd₁ : (d₁.cellsAt (((Formula.par A B, w) :: Θ').map Prod.snd)).Perm N.cells := hd₂
  obtain ⟨d, hd⟩ := exists_perm_plc hp.symm d₁
  exact ⟨d, hd.trans hd₁⟩

/-- **The ⊗ step's start**: a correct net with no root ⅋ and some root ⊗ has a splitting root
⊗, which can be moved to the head of the placement. -/
theorem exists_head_splitting_tensor (hY : LocalYeo.Principle) {Θ : Plc} (hA : Θ.Apart)
    (N : CNet S Θ) (hN : N.Correct) (hpar : ∀ e ∈ Θ, ∀ a b, e.1 ≠ .par a b)
    (htens : ∃ e ∈ Θ, ∃ a b, e.1 = .tensor a b) :
    ∃ A B w Θ', Θ.Perm ((Formula.tensor A B, w) :: Θ') ∧
      (cgraph ((Formula.tensor A B, w) :: Θ') N.cells).SplitsAt (.inr w) := by
  obtain ⟨A, B, w, hmem, hs⟩ := exists_splitting_tensor hY hA N hN hpar htens
  have hp : Θ.Perm ((Formula.tensor A B, w) :: Θ.erase (Formula.tensor A B, w)) :=
    List.perm_cons_erase hmem
  refine ⟨A, B, w, _, hp, LocalYeo.CGraph.splitsAt_of_perm ?_ hs⟩
  exact hp.flatMap_right _

end TranscendentalSyntax.MLL.CellNets
