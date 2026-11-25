import TranscendentalSyntax.ProofStructures
import TranscendentalSyntax.LocalYeoGraphs

/-!
# Cell nets: nets whose axioms are cells of any arity, and their derivations

The interface of the sequentialisation of cell nets: definitions, and the two theorems as
propositions (`Desequentialises`, `Sequentialises`). This module has definitions only;
`CellSequentialisation` proves `desequentialises` and `sequentialises`, the latter from
`LocalYeo.Principle` as an argument.

- **Addresses** (`Addr`, `Addr.child`, `Addr.Below`). A root index and a path from the root, root
  first, as in the library's located addresses. Placements (`Plc`) put formulas at addresses, and
  `litLeaves` lists the literal occurrences of a placed formula, left to right.
- **Cells** (`CellSig`, `PCell`). A cell signature gives each cell its non-empty list of literal
  conclusions. A placed cell gives each conclusion an address; its name is the address of its
  first leaf (`PCell.name`).
- **Nets** (`CNet`): placed cells whose leaves are exactly those of the placement, each once.
- **Derivations** (`CDeriv`): ⅋, ⊗ and adjacent exchange as in `Derivation` and `GDeriv`, with an
  axiom rule that takes any cell, and no MIX or cut. `CDeriv.cellsAt` places a derivation's cells,
  with every premise at the children of its principal formula's address, so no leaf moves.
- **Switchings** (`Switching`, `comps`, `Plc.compOf`). A switching picks the premise each ⅋ keeps;
  each leaf lies in the switched component named by the address of its root.
- **Correctness** (`incidence`, `Correct`, `Connected`). For every switching, the multigraph joining
  each cell to the component of each of its leaves has no cycle (Danos–Regnier acyclicity, for
  cells of any arity), and, separately, is connected.
- **The coloured graph** (`cgraph`): cells and connective nodes, one edge per non-root occurrence,
  coloured as in the paper's §6.5 (`lit/local-yeo.md` §2A): at a cell, the leaf's position in it;
  at a node, `2` downwards, and `0`, `1` at a ⊗ or `0`, `0` at a ⅋ upwards. Conclusions are left
  out; they would be the paper's partial edges.

**Sources and labels.** The colouring is that of Di Guardia, Laurent, Tortora de Falco and Vaux
Auclair, *Yeo's Theorem for Locally Colored Graphs: the Path to Sequentialization in Linear Logic*,
arXiv:2603.03262v1, §6.5, for cells of any arity [derived]. Correctness as acyclicity of the
cell–component incidence multigraph is Danos–Regnier's criterion with each switched component
collapsed to a vertex [derived]; connectedness is a separate condition, so dropping it would give
the MIX version.
-/

namespace TranscendentalSyntax.MLL.CellNets

open LocalYeo

/-- **A side**: the left or the right premise of a connective. -/
inductive Side | l | r
  deriving DecidableEq, Repr

/-- **An address**: a root index and a path from the root, root first, as in the library
(`child w b = (w.1, w.2 ++ [b])`). -/
abbrev Addr := Nat × List Side

/-- The child of `w` on side `s`. -/
def Addr.child (w : Addr) (s : Side) : Addr := (w.1, w.2 ++ [s])

/-- `v` is at `w` or above it. -/
def Addr.Below (w v : Addr) : Prop := w.1 = v.1 ∧ w.2 <+: v.2

/-- A child differs from its parent: the lengths of their paths differ. -/
theorem Addr.child_ne (w : Addr) (s : Side) : w.child s ≠ w := fun h => by
  have := congrArg (fun v : Addr => v.2.length) h
  simp [Addr.child] at this

/-- **A placement**: formulas at addresses. -/
abbrev Plc := List (Formula × Addr)

/-- **Apart**: no address of the placement is at or above another. -/
def Plc.Apart (Θ : Plc) : Prop := Θ.Pairwise fun c d => ¬ c.2.Below d.2 ∧ ¬ d.2.Below c.2

/-- The roots `k`, …, `k + n − 1`. -/
def rootAddrs (k n : Nat) : List Addr := (List.range n).map fun j => (k + j, [])

/-- **A literal**: an atom or a negated atom. -/
def IsLit : Formula → Prop
  | .atom _ | .negAtom _ => True
  | _ => False

/-- **The literal occurrences** of `C` at `w`, left to right. -/
def litLeaves : Formula → Addr → List (Formula × Addr)
  | .atom i, w => [(.atom i, w)]
  | .negAtom i, w => [(.negAtom i, w)]
  | .tensor a b, w | .par a b, w => litLeaves a (w.child .l) ++ litLeaves b (w.child .r)

/-- The literal occurrences of a placement, formula by formula. -/
def Plc.leaves (Θ : Plc) : List (Formula × Addr) := Θ.flatMap fun c => litLeaves c.1 c.2

/-- **A cell signature**: the cells, and the literals each concludes, in order. -/
structure CellSig where
  /-- The cells. -/
  Cell : Type
  /-- The literals a cell concludes, in order. -/
  concl : Cell → List Formula
  concl_ne : ∀ c, concl c ≠ []
  concl_lit : ∀ c, ∀ A ∈ concl c, IsLit A

/-- **A placed cell**: a cell, and an address for each of its conclusions. -/
structure PCell (S : CellSig) where
  /-- The cell. -/
  cell : S.Cell
  /-- The addresses of its conclusions, in order. -/
  addrs : List Addr

variable {S : CellSig}

/-- The leaves of a placed cell: its conclusions with their addresses. -/
def PCell.leaves (c : PCell S) : List (Formula × Addr) := (S.concl c.cell).zip c.addrs

/-- **A cell's name**: the address of its first leaf. It does not change when cells are added,
removed or reordered. -/
def PCell.name (c : PCell S) : Addr := c.addrs.headD (0, [])

/-- **A cell structure on `Θ`**: placed cells whose leaves are exactly those of `Θ`, each once,
with the same literals. -/
structure CNet (S : CellSig) (Θ : Plc) where
  /-- The placed cells. -/
  cells : List (PCell S)
  length_eq : ∀ c ∈ cells, c.addrs.length = (S.concl c.cell).length
  cover : (cells.flatMap PCell.leaves).Perm Θ.leaves

/-- **Derivations whose axiom rule takes any cell.**
- The ⅋, ⊗ and exchange rules are those of the library's `Derivation` (cut-free MLL+MIX) and of
  `GDeriv`.
- ⅋ acts on the first two formulas, ⊗ on the first formula of each premise, and exchange swaps two
  adjacent formulas.
- There is no MIX rule and no cut. -/
inductive CDeriv (S : CellSig) : List Formula → Type where
  | ax (c : S.Cell) : CDeriv S (S.concl c)
  | par {A B : Formula} {Γ : List Formula} : CDeriv S (A :: B :: Γ) → CDeriv S (.par A B :: Γ)
  | tensor {A B : Formula} {Γ Δ : List Formula} :
      CDeriv S (A :: Γ) → CDeriv S (B :: Δ) → CDeriv S (.tensor A B :: (Γ ++ Δ))
  | exch (Γ : List Formula) {A B : Formula} {Δ : List Formula} :
      CDeriv S (Γ ++ A :: B :: Δ) → CDeriv S (Γ ++ B :: A :: Δ)

/-- The entries at `n` and `n + 1` exchanged; a copy of the library's `swapAt`. -/
def swapAt {α : Type} : Nat → List α → List α
  | 0, a :: b :: l => b :: a :: l
  | n + 1, a :: l => a :: swapAt n l
  | _, l => l

/-- **The cells of a derivation, with its conclusion placed at `ws`.** Premises are placed at the
children of the principal formula's address, so no leaf ever moves. -/
def CDeriv.cellsAt : {Γ : List Formula} → CDeriv S Γ → List Addr → List (PCell S)
  | _, .ax c, ws => [⟨c, ws⟩]
  | _, .par d, w :: ws => d.cellsAt (w.child .l :: w.child .r :: ws)
  | _, .tensor (Γ := Γ) d d', w :: ws =>
      d.cellsAt (w.child .l :: ws.take Γ.length) ++ d'.cellsAt (w.child .r :: ws.drop Γ.length)
  | _, .exch Γ d, ws => d.cellsAt (swapAt Γ.length ws)
  | _, _, [] => []

/-- **A switching**: the premise each ⅋ keeps, read at the ⅋'s address. Values at other addresses
are ignored. -/
abbrev Switching := Addr → Side

/-- **The switched components** of `C` at `w`: for each leaf, left to right, the address of the
root of its component under `σ`. `top` names the component that contains `w`. -/
def comps (σ : Switching) : Formula → Addr → Addr → List (Addr × Addr)
  | .atom _, w, top | .negAtom _, w, top => [(w, top)]
  | .tensor a b, w, top => comps σ a (w.child .l) top ++ comps σ b (w.child .r) top
  | .par a b, w, top =>
      match σ w with
      | .l => comps σ a (w.child .l) top ++ comps σ b (w.child .r) (w.child .r)
      | .r => comps σ a (w.child .l) (w.child .l) ++ comps σ b (w.child .r) top

/-- **The component of the leaf at `a`**, named by the address of its root. -/
def Plc.compOf (Θ : Plc) (σ : Switching) (a : Addr) : Addr :=
  ((Θ.flatMap fun c => comps σ c.1 c.2 c.2).lookup a).getD a

/-- **The incidence multigraph of a switching.** A vertex for each cell (`inl`, its name) and for
each switched component (`inr`, its root's address). One edge per leaf, from its cell to its
component, listed cell by cell. Colours play no role here (all `0`). -/
def incidence (Θ : Plc) (cells : List (PCell S)) (σ : Switching) : CGraph (Addr ⊕ Addr) :=
  cells.flatMap fun c => c.addrs.map fun a => ⟨.inl c.name, .inr (Θ.compOf σ a), 0, 0, nofun⟩

/-- **Correct**: Danos–Regnier acyclicity, for cells of any arity. No switching's incidence
multigraph has a cycle. -/
def Correct (Θ : Plc) (cells : List (PCell S)) : Prop := ∀ σ, (incidence Θ cells σ).Acyclic

/-- **Connected**: every switching's incidence multigraph is connected. -/
def Connected (Θ : Plc) (cells : List (PCell S)) : Prop := ∀ σ, (incidence Θ cells σ).Connected

/-- **The cells cover `Θ`**: the conditions of `CNet`, as a proposition. -/
def Covers (Θ : Plc) (cells : List (PCell S)) : Prop :=
  (∀ c ∈ cells, c.addrs.length = (S.concl c.cell).length) ∧
    (cells.flatMap PCell.leaves).Perm Θ.leaves

/-- A net is correct when its cells are. -/
abbrev CNet.Correct {Θ : Plc} (N : CNet S Θ) : Prop := CellNets.Correct Θ N.cells

/-- A net is connected when its cells are. -/
abbrev CNet.Connected {Θ : Plc} (N : CNet S Θ) : Prop := CellNets.Connected Θ N.cells

/-- The cell holding the leaf at `a`, by name, and the leaf's position in it. -/
def holder (cells : List (PCell S)) (a : Addr) : Addr × Nat :=
  match cells.find? (fun c => c.addrs.contains a) with
  | some c => (c.name, c.addrs.idxOf a)
  | none => (a, 0)

/-- The edge from the premise `C` at `u` up to its connective's node at `w`, with colour `colour`
at the node. -/
def premiseEdge (cells : List (PCell S)) (C : Formula) (u w : Addr) (h : u ≠ w) (colour : Nat) :
    CEdge (Addr ⊕ Addr) :=
  match C with
  | .atom _ | .negAtom _ =>
      ⟨.inl (holder cells u).1, .inr w, (holder cells u).2, colour, nofun⟩
  | _ => ⟨.inr u, .inr w, 2, colour, fun e => h (Sum.inr.inj e)⟩

/-- The edges of the formula `C` at `w`, except its own down edge. -/
def treeEdges (cells : List (PCell S)) : Formula → Addr → CGraph (Addr ⊕ Addr)
  | .atom _, _ | .negAtom _, _ => []
  | .tensor a b, w =>
      premiseEdge cells a (w.child .l) w (Addr.child_ne w .l) 0 ::
        premiseEdge cells b (w.child .r) w (Addr.child_ne w .r) 1 ::
          (treeEdges cells a (w.child .l) ++ treeEdges cells b (w.child .r))
  | .par a b, w =>
      premiseEdge cells a (w.child .l) w (Addr.child_ne w .l) 0 ::
        premiseEdge cells b (w.child .r) w (Addr.child_ne w .r) 0 ::
          (treeEdges cells a (w.child .l) ++ treeEdges cells b (w.child .r))

/-- **The coloured graph** of a cell structure.
- Vertices: cells (`inl`, by name) and connective nodes (`inr`, by address).
- Edges: one for each non-root occurrence, from its own vertex to its parent's node.
- Colours at a cell: the leaf's position in the cell.
- Colours at a node: `2` on the edge down; on the edges up, `0` and `1` at a ⊗, `0` and `0` at a ⅋.
- Conclusions are left out; they would be the paper's partial edges. -/
def cgraph (Θ : Plc) (cells : List (PCell S)) : CGraph (Addr ⊕ Addr) :=
  Θ.flatMap fun c => treeEdges cells c.1 c.2

/-- **Derivations give correct, connected nets** (desequentialisation). -/
def Desequentialises : Prop :=
  ∀ (S : CellSig) (Γ : List Formula) (d : CDeriv S Γ) (ws : List Addr),
    ws.length = Γ.length → Plc.Apart (Γ.zip ws) →
      Covers (Γ.zip ws) (d.cellsAt ws) ∧ Correct (Γ.zip ws) (d.cellsAt ws) ∧
        Connected (Γ.zip ws) (d.cellsAt ws)

/-- **Correct connected nets are nets of derivations** (sequentialisation). The conclusion must be
non-empty: a net on the empty placement has no cells, and no derivation concludes `[]`. -/
def Sequentialises : Prop :=
  ∀ (S : CellSig) (Γ : List Formula) (ws : List Addr), ws.length = Γ.length →
    Plc.Apart (Γ.zip ws) → Γ ≠ [] → ∀ N : CNet S (Γ.zip ws), N.Correct → N.Connected →
      ∃ d : CDeriv S Γ, (d.cellsAt ws).Perm N.cells

end TranscendentalSyntax.MLL.CellNets
