import Experiments.LocalisedStellar.GDerivationBlocks
import TranscendentalSyntax.CellNetPartitions
import TranscendentalSyntax.CellNetDesequentialisation

/-!
# The localised stellar model: G's cells, and G-derivations as cell derivations

Layer 2 of the generalised sequentialisation (the main library's `CellNets`) is stated for any cell
signature. Here is G's, and G's derivations in its terms; everything is static: no constellation,
no execution and no `hMGU`.
- **G's cell signature** (`GSig`): the cells are the generalised axioms `{e // GAxiom e}`,
  concluding `GAxiom.sequent e`; not empty (`polar` gives an entry) and of literals.
- **Addresses**: layer 2's `Side` and `Addr` against the library's `Branch` and `SequentVertex`
  (`CellNets.Side.toBranch` and `CellNets.Addr.toVertex` of the main library's `CellNetPartitions`,
  and `vertexToAddr` here), inverse to each other and commuting with `child`.
- **Derivations**: cut-free G-derivations and layer 2's derivations over `GSig` are the same trees
  (`GDeriv.toCDeriv`, `GDeriv.ofCDeriv`, and `GDeriv.ofCDeriv_toCDeriv`), and the latter are
  cut-free as G-derivations (`GDeriv.cutFree_ofCDeriv`).
- **A placed cell as a block** (`toBlock`): sign, address and variable of each entry.
- **The blocks of the net are the cells** (`blocks_ofCDeriv`): the blocks of `GDeriv.ofCDeriv d₀`
  are the cells of `d₀` placed at the roots, as blocks. Generalised over placements
  (`blocks_ofCDeriv_at`): the blocks, each address `(k, π)` moved to `π` above the `k`-th address
  of `ws` (`addrMove`), are the cells placed at `ws`. By induction on `d₀`: at a ⅋ and a ⊗ the
  address maps prepend a branch where `cellsAt` appends a side; at an exchange the positions of
  `exchIso` are the adjacent swap (`exchIso_pos_getElem?`), as is `swapAt` on the addresses
  (`getElem?_cellSwapAt`).

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library. G and its cells are not in the sources.

**The proof** (#58 issuecomment-7169802351).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.GDerivationBlocks` and `LocalisedStellar.GeneralisedAxiomSyntax`, and the main
library's `CellNets`, `CellNetPartitions` and `CellNetDesequentialisation`, through their theorems.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryCells.lean`, of branch `research/c3-v0-multiplicative` at d10a4f5, unchanged but
for these:
- the namespace: the model's, `TranscendentalSyntax.MLL.LocalisedStellar`. By the rule that the
  model puts nothing in the main library's namespaces, the probe's `CellNets.CDeriv.toGDeriv` and
  `CellNets.CDeriv.toGDeriv_cutFree` are `GDeriv.ofCDeriv` and `GDeriv.cutFree_ofCDeriv`, as
  `GDeriv.ofDerivation`; so `d.toGDeriv` is written `GDeriv.ofCDeriv d`, and
  `GDeriv.toGDeriv_toCDeriv`, `blocks_toGDeriv_at` and `blocks_toGDeriv` are
  `GDeriv.ofCDeriv_toCDeriv`, `blocks_ofCDeriv_at` and `blocks_ofCDeriv`;
- `length_cellSwapAt` is `main`'s `CellNets.length_swapAt`, with the same statement, and is not
  ported; nor is `CDeriv.toCDeriv_toGDeriv`, the other round trip, which no promoted result uses;
- four docstrings no longer name research labels;
- since promotion package 8's PRs 8A and 8A′, G's syntax and the static net are in
  `LocalisedStellar.GeneralisedAxiomSyntax` and `LocalisedStellar.GDerivationBlocks`, and the module
  imports the second in place of `LocalisedStellar.DerivationNets`, of which it used only the
  static net.

**Scope.** Syntax only: no execution and no `hMGU`. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## G's cell signature -/

/-- **G's cells**: the generalised axioms. -/
def GSig : CellNets.CellSig where
  Cell := {e : List GEntry // GAxiom e}
  concl c := GAxiom.sequent c.1
  concl_ne c := fun he => by
    obtain ⟨i, z, h, -⟩ := c.2.polar
    have : c.1 = [] := List.map_eq_nil_iff.mp he
    rw [this] at h
    cases h
  concl_lit c := fun A hA => by
    obtain ⟨⟨s, i, z⟩, -, rfl⟩ := List.mem_map.mp hA
    cases s <;> trivial

/-! ## Addresses -/

/-- **A branch, as a side.** -/
def branchToSide : Branch → CellNets.Side
  | .left => .l
  | .right => .r

/-- **A sequent vertex, as a layer-2 address**: the inverse of `CellNets.Addr.toVertex`. -/
def vertexToAddr (v : SequentVertex) : CellNets.Addr :=
  (v.1, v.2.map branchToSide)

theorem vertexToAddr_toVertex (a : CellNets.Addr) :
    vertexToAddr a.toVertex = a := by
  obtain ⟨k, l⟩ := a
  simp only [CellNets.Addr.toVertex, vertexToAddr, List.map_map]
  congr 1
  conv => rhs; rw [← List.map_id l]
  exact List.map_congr_left fun s _ => by cases s <;> rfl

theorem toVertex_vertexToAddr (v : SequentVertex) :
    (vertexToAddr v).toVertex = v := by
  obtain ⟨k, l⟩ := v
  simp only [CellNets.Addr.toVertex, vertexToAddr, List.map_map]
  congr 1
  conv => rhs; rw [← List.map_id l]
  exact List.map_congr_left fun s _ => by cases s <;> rfl

/-- **`toVertex` commutes with `child`.** -/
theorem toVertex_child (a : CellNets.Addr) (s : CellNets.Side) :
    (a.child s).toVertex = child a.toVertex s.toBranch := by
  simp [CellNets.Addr.child, CellNets.Addr.toVertex, child]

/-! ## Derivations -/

/-- **A cut-free G-derivation, as a layer-2 derivation.** -/
def GDeriv.toCDeriv : {Γ : List Formula} →
    (d : GDeriv Γ) → d.CutFree →
      CellNets.CDeriv GSig Γ
  | _, .ax e h, _ => .ax (S := GSig) ⟨e, h⟩
  | _, .par d, hd => .par (d.toCDeriv hd)
  | _, .tensor d d', hd => .tensor (d.toCDeriv hd.1) (d'.toCDeriv hd.2)
  | _, .exch Γ d, hd => .exch Γ (d.toCDeriv hd)
  | _, .cut _ _, hd => hd.elim

/-- **A layer-2 derivation over `GSig`, as a G-derivation.** -/
def GDeriv.ofCDeriv : {Γ : List Formula} →
    CellNets.CDeriv GSig Γ → GDeriv Γ
  | _, .ax c => .ax c.1 c.2
  | _, .par d => .par (GDeriv.ofCDeriv d)
  | _, .tensor d d' => .tensor (GDeriv.ofCDeriv d) (GDeriv.ofCDeriv d')
  | _, .exch Γ d => .exch Γ (GDeriv.ofCDeriv d)

/-- **It is cut-free.** -/
theorem GDeriv.cutFree_ofCDeriv : ∀ {Γ : List Formula}
    (d : CellNets.CDeriv GSig Γ), (GDeriv.ofCDeriv d).CutFree
  | _, .ax _ => trivial
  | _, .par d => (GDeriv.cutFree_ofCDeriv d)
  | _, .tensor d d' => ⟨(GDeriv.cutFree_ofCDeriv d), (GDeriv.cutFree_ofCDeriv d')⟩
  | _, .exch _ d => (GDeriv.cutFree_ofCDeriv d)

/-- **The round trips are the identity.** -/
theorem GDeriv.ofCDeriv_toCDeriv : ∀ {Γ : List Formula}
    (d : GDeriv Γ) (hd : d.CutFree), GDeriv.ofCDeriv (d.toCDeriv hd) = d
  | _, .ax _ _, _ => rfl
  | _, .par d, hd => congrArg _ (GDeriv.ofCDeriv_toCDeriv d hd)
  | _, .tensor d d', hd => by
      show GDeriv.tensor (GDeriv.ofCDeriv (d.toCDeriv hd.1))
        (GDeriv.ofCDeriv (d'.toCDeriv hd.2)) = _
      rw [GDeriv.ofCDeriv_toCDeriv d hd.1, GDeriv.ofCDeriv_toCDeriv d' hd.2]
  | _, .exch _ d, hd => congrArg _ (GDeriv.ofCDeriv_toCDeriv d hd)
  | _, .cut _ _, hd => hd.elim

/-! ## Placed cells as blocks -/

/-- **A placed cell as a block** of a derivation's net (`Block`): sign, address and variable of
each entry. -/
def toBlock (c : CellNets.PCell GSig) :
    Block :=
  (c.cell.1.zip c.addrs).map fun x => (x.1.1, x.2.toVertex, x.1.2.2)

/-! ## The blocks of the net are the cells -/

/-- **A placement's move**: the address `(k, π)` read as `π` above the `k`-th address of `ws`, and
unchanged when `ws` has no `k`-th address. -/
def addrMove (ws : List CellNets.Addr) (v : SequentVertex) : SequentVertex :=
  match ws[v.1]? with
  | some w => (w.toVertex.1, w.toVertex.2 ++ v.2)
  | none => v

theorem Block.move_move (f g : SequentVertex → SequentVertex) (b : Block) :
    Block.move f (Block.move g b) = Block.move (f ∘ g) b := by
  simp only [Block.move, List.map_map]
  rfl

theorem Block.move_congr {f g : SequentVertex → SequentVertex} {b : Block}
    (h : ∀ c ∈ b, f c.2.1 = g c.2.1) : Block.move f b = Block.move g b :=
  List.map_congr_left fun c hc => by rw [h c hc]

theorem Block.move_id : Block.move id = id := by
  funext b
  simp [Block.move]

/-- The index that the adjacent exchange at `n` sends `k` to. -/
def swapIndex (n k : Nat) : Nat := if k = n then n + 1 else if k = n + 1 then n else k

/-- **Layer 2's `swapAt`, entry by entry.** -/
theorem getElem?_cellSwapAt {α : Type} : ∀ (n : Nat) (l : List α) (k : Nat), n + 1 < l.length →
    (CellNets.swapAt n l)[k]? = l[swapIndex n k]?
  | 0, a :: b :: l, k, _ => by
      match k with
      | 0 => rfl
      | 1 => rfl
      | k + 2 => simp [CellNets.swapAt, swapIndex]
  | n + 1, a :: l, k, h => by
      match k with
      | 0 => simp [CellNets.swapAt, swapIndex]
      | k + 1 =>
          have := getElem?_cellSwapAt n l k (by simp at h; omega)
          simp only [CellNets.swapAt, List.getElem?_cons_succ, this, swapIndex]
          by_cases h₁ : k = n
          · subst h₁; simp
          · by_cases h₂ : k = n + 1
            · subst h₂; simp
            · simp [h₁, h₂]
  | 0, [], _, h => absurd h (by simp)
  | 0, [_], _, h => absurd h (by simp)
  | _ + 1, [], _, h => absurd h (by simp)

/-- **The positions of the adjacent exchange**: `exchIso` sends the root `k` to `swapIndex`. -/
theorem exchIso_pos_getElem? (Γ : List Formula) (A B : Formula) (Δ : List Formula) (k : Nat)
    (hk : k < (Γ ++ A :: B :: Δ).length) :
    ((exchIso Γ A B Δ).pos[k]?).map Prod.snd = some (swapIndex Γ.length k) := by
  simp only [exchIso, ListIso.cast, ListIso.swap, List.append_assoc]
  simp only [List.length_append, List.length_cons] at hk
  by_cases h₁ : k < Γ.length
  · rw [List.getElem?_append_left (by simpa using h₁), List.getElem?_zipIdx,
      List.getElem?_eq_getElem h₁]
    have h₂ : k ≠ Γ.length := by omega
    have h₃ : k ≠ Γ.length + 1 := by omega
    simp only [Option.map_some, Nat.zero_add, swapIndex, h₂, h₃, ↓reduceIte]
  · rw [List.getElem?_append_right (by simpa using h₁)]
    simp only [List.length_zipIdx]
    by_cases h₂ : k = Γ.length
    · subst h₂
      simp [swapIndex]
    · by_cases h₃ : k = Γ.length + 1
      · subst h₃
        simp [swapIndex]
      · have h₄ : k - Γ.length = (k - Γ.length - 2) + 1 + 1 := by omega
        rw [h₄]
        simp only [List.zipIdx_singleton, List.singleton_append, List.getElem?_cons_succ,
          List.getElem?_zipIdx]
        rw [List.getElem?_eq_getElem (by omega)]
        simp only [Option.map_some, swapIndex, h₂, h₃, ↓reduceIte, List.length_singleton]
        congr 1
        omega

/-- **The blocks of the net are the cells, placed at `ws`**: each address `(k, π)` moved to `π`
above the `k`-th address of `ws`. -/
theorem blocks_ofCDeriv_at : ∀ {Γ : List Formula} (d₀ : CellNets.CDeriv GSig Γ)
    (ws : List CellNets.Addr), ws.length = Γ.length →
      (GDeriv.ofCDeriv d₀).blocks.map (Block.move (addrMove ws)) = (d₀.cellsAt ws).map toBlock
  | _, .ax c, ws, hl => by
      have hl' : ws.length = c.1.length := by
        simpa [GSig, GAxiom.sequent] using hl
      show (GDeriv.ax c.1 c.2).blocks.map _ = [toBlock ⟨c, ws⟩]
      simp only [GDeriv.blocks, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      apply List.ext_getElem
      · simp [toBlock, Block.move, hl']
      · intro i h₁ h₂
        simp only [Block.move, toBlock, List.getElem_map, List.getElem_ofFn, List.getElem_zip]
        have hi : i < ws.length := by simp [Block.move] at h₁; omega
        simp [addrMove, List.getElem?_eq_getElem hi]
  | _, .par _, [], hl => absurd hl (by simp)
  | _, .par d, w :: ws, hl => by
      have ih := blocks_ofCDeriv_at d (w.child .l :: w.child .r :: ws) (by simpa using hl)
      show ((GDeriv.ofCDeriv d).blocks.map (Block.move parAddr)).map _ = (d.cellsAt _).map toBlock
      rw [← ih, List.map_map]
      refine List.map_congr_left fun b hb => ?_
      rw [Function.comp_apply, Block.move_move]
      refine Block.move_congr fun c hc => ?_
      have hlt := GDeriv.blocks_lt _ (GDeriv.cutFree_ofCDeriv d) b hb c hc
      obtain ⟨s, ⟨k, π⟩, z⟩ := c
      simp only [List.length_cons] at hlt
      match k, hlt with
      | 0, _ => simp [parAddr, addrMove, CellNets.Addr.toVertex, CellNets.Addr.child,
          CellNets.Side.toBranch]
      | 1, _ => simp [parAddr, addrMove, CellNets.Addr.toVertex, CellNets.Addr.child,
          CellNets.Side.toBranch]
      | k + 2, h =>
          have : k < ws.length := by simp at hl; omega
          simp [parAddr, addrMove, List.getElem?_eq_getElem this]
  | _, .tensor _ _, [], hl => absurd hl (by simp)
  | _, .tensor (Γ := Γ) (Δ := Δ) d d', w :: ws, hl => by
      have hl' : ws.length = Γ.length + Δ.length := by simpa using hl
      have ih₁ := blocks_ofCDeriv_at d (w.child .l :: ws.take Γ.length) (by simp; omega)
      have ih₂ := blocks_ofCDeriv_at d' (w.child .r :: ws.drop Γ.length) (by simp; omega)
      show ((GDeriv.ofCDeriv d).blocks.map (Block.move tensorAddrL) ++
        (GDeriv.ofCDeriv d').blocks.map (Block.move (tensorAddrR Γ.length))).map _ =
          (d.cellsAt _ ++ d'.cellsAt _).map toBlock
      rw [List.map_append, List.map_append, ← ih₁, ← ih₂, List.map_map, List.map_map]
      congr 1
      · refine List.map_congr_left fun b hb => ?_
        rw [Function.comp_apply, Block.move_move]
        refine Block.move_congr fun c hc => ?_
        have hlt := GDeriv.blocks_lt _ (GDeriv.cutFree_ofCDeriv d) b hb c hc
        obtain ⟨s, ⟨k, π⟩, z⟩ := c
        simp only [List.length_cons] at hlt
        match k, hlt with
        | 0, _ => simp [tensorAddrL, addrMove, CellNets.Addr.toVertex, CellNets.Addr.child,
            CellNets.Side.toBranch]
        | k + 1, h =>
            simp [tensorAddrL, addrMove, show k < Γ.length by omega]
      · refine List.map_congr_left fun b hb => ?_
        rw [Function.comp_apply, Block.move_move]
        refine Block.move_congr fun c hc => ?_
        have hlt := GDeriv.blocks_lt _ (GDeriv.cutFree_ofCDeriv d') b hb c hc
        obtain ⟨s, ⟨k, π⟩, z⟩ := c
        simp only [List.length_cons] at hlt
        match k, hlt with
        | 0, _ => simp [tensorAddrR, addrMove, CellNets.Addr.toVertex, CellNets.Addr.child,
            CellNets.Side.toBranch]
        | k + 1, h =>
            simp only [tensorAddrR, Function.comp_apply, addrMove, List.getElem?_cons_succ,
              List.getElem?_drop]
            rw [show Γ.length + 1 + k = (Γ.length + k) + 1 by omega, List.getElem?_cons_succ,
              List.getElem?_eq_getElem (show Γ.length + k < ws.length by omega)]
  | _, .exch Γ (A := A) (B := B) (Δ := Δ) d, ws, hl => by
      have hl' : ws.length = (Γ ++ A :: B :: Δ).length := by simpa using hl
      have ih := blocks_ofCDeriv_at d (CellNets.swapAt Γ.length ws)
        (by rw [CellNets.length_swapAt]; exact hl')
      show ((GDeriv.ofCDeriv d).blocks.map (Block.move (permAddr (exchIso Γ A B Δ).pos))).map _ =
        (d.cellsAt _).map toBlock
      rw [← ih, List.map_map]
      refine List.map_congr_left fun b hb => ?_
      rw [Function.comp_apply, Block.move_move]
      refine Block.move_congr fun c hc => ?_
      have hlt := GDeriv.blocks_lt _ (GDeriv.cutFree_ofCDeriv d) b hb c hc
      obtain ⟨s, ⟨k, π⟩, z⟩ := c
      obtain ⟨q, hq, hq'⟩ := Option.map_eq_some_iff.mp (exchIso_pos_getElem? Γ A B Δ k hlt)
      simp only [Function.comp_apply, permAddr, hq, Option.map_some, Option.getD_some, hq',
        addrMove]
      simp only [List.length_append, List.length_cons] at hl' hlt
      have hs : swapIndex Γ.length k < ws.length := by
        unfold swapIndex
        split
        · omega
        · split <;> omega
      rw [getElem?_cellSwapAt _ _ _ (by omega), List.getElem?_eq_getElem hs]

/-- **At the roots the move is the identity.** -/
theorem addrMove_rootAddrs (n : Nat) : addrMove (CellNets.rootAddrs 0 n) = id := by
  funext v
  obtain ⟨k, π⟩ := v
  unfold addrMove CellNets.rootAddrs
  by_cases h : k < n
  · simp [List.getElem?_map, List.getElem?_range h, CellNets.Addr.toVertex]
  · simp [h]

/-- **The blocks of the net are the cells placed at the roots.** -/
theorem blocks_ofCDeriv {Γ : List Formula} (d₀ : CellNets.CDeriv GSig Γ) :
    (GDeriv.ofCDeriv d₀).blocks = (d₀.cellsAt (CellNets.rootAddrs 0 Γ.length)).map toBlock := by
  rw [← blocks_ofCDeriv_at d₀ _ (by simp [CellNets.rootAddrs]), addrMove_rootAddrs,
    Block.move_id, List.map_id]

end TranscendentalSyntax.MLL.LocalisedStellar
