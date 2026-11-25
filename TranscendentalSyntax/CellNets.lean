import TranscendentalSyntax.ProofStructures
import TranscendentalSyntax.LocallyColouredGraphs

/-!
# Cell nets: nets whose axioms are cells of any arity, and their derivations

The generic structure of multiplicative nets whose axiom links are cells of any arity, and their
Danos–Regnier correctness. `CellNetDesequentialisation` proves that derivations give correct,
connected nets. The sequentialisation of cell nets, the converse, comes in package 5's PR E.

- **Addresses** (`Addr`, `Addr.child`, `Addr.Below`). An address is a root index and a path from
  the root, root first, as in the library's located addresses.
- **Placements** (`Plc`). A placement puts formulas at addresses. `litLeaves` lists the literal
  occurrences of a placed formula, left to right.
- **Cells** (`CellSig`, `PCell`). A cell signature gives each cell its non-empty list of literal
  conclusions. A placed cell gives each conclusion an address; its name is the address of its
  first leaf (`PCell.name`).
- **Nets** (`CNet`): placed cells whose leaves are exactly those of the placement, each once.
- **Derivations** (`CDeriv`): ⅋, ⊗ and adjacent exchange, as in the library's `Derivation`, with
  an axiom rule that takes any cell, and no MIX or cut.
  - `CDeriv.cellsAt` places a derivation's cells, with every premise at the children of its
    principal formula's address, so no leaf moves.
- **Switchings** (`Switching`, `comps`, `Plc.compOf`). A switching picks the premise each ⅋ keeps.
  Each leaf lies in the switched component named by the address of its root.
- **Correctness** (`incidence`, `Correct`, `Connected`). For every switching, the multigraph that
  joins each cell to the component of each of its leaves has no cycle. This is Danos–Regnier
  acyclicity, for cells of any arity. Connectedness is a separate condition, also for every
  switching; dropping it would give the MIX version.

**Its place.** Public theory (role P) in the main library, for its own mathematical content: the
generic structure of multiplicative nets with cells of any arity, and their Danos–Regnier
correctness. The axiom links of MLL are the binary case. A correct, connected cell net is
sequentialisable by the parametrised Local Yeo theorem, whatever its cells are. That makes these
nets a setting for proof nets of calculi whose axioms are not binary, such as the generalised
axioms of the localised stellar model (#58, C3; promotion package 5).

**The degenerate cases.** The incidence multigraphs are graphs of `LocallyColouredGraphs`, in
their edge-supported, total-edge, loopless fragment.
- **Vertices.** There is no isolated vertex. A cell is a vertex only through its leaves, and a
  component only through the leaves in it.
- **Trees.** `IsTree` asks for at least one edge; the one-vertex tree with no edge is not
  represented. The nets that matter never need it. A cell has at least one conclusion
  (`CellSig.concl_ne`), so a net with a cell has an incidence edge for every switching.
- **No cell.** A net on the empty placement has no cell. Its incidence multigraph has no edge, so
  it is `Correct` and `Connected` vacuously, yet no derivation concludes the empty sequent. The
  sequentialisation therefore asks for a non-empty conclusion (`Γ ≠ []`, PR E).
- **One cell.** A single axiom cell `c`, with its conclusion placed apart, has as incidence
  multigraph a star: one edge from the cell to each of its leaves, each its own component. The
  star has `(S.concl c).length ≥ 1` edges, so it is a tree. `CellNetDesequentialisation` proves
  this for the axiom rule (`isTree_star`, `ax_covers_isTree`).

**No stellar import.** The module imports `ProofStructures`, for formulas, and
`LocallyColouredGraphs`, and nothing about stellar resolution. So it keeps its own `swapAt`, the
entries at `n` and `n + 1` exchanged, a copy of `LocatedSoundness.swapAt`, which sits in a
stellar module. This duplication is known, for a later clean-up.

**Sources.** Correctness as acyclicity of the cell–component incidence multigraph is Danos and
Regnier's criterion, with each switched component collapsed to a vertex. The form for cells of any
arity is Di Guardia, Laurent, Tortora de Falco and Vaux Auclair's generalised proof structures
(*Yeo's Theorem for Locally Colored Graphs: the Path to Sequentialization in Linear Logic*,
arXiv:2603.03262v1, §6.5, p. 29), here in terms of cells and components; that reading is ours.

**Changes from the research proofs.** The research interface `TranscendentalSyntax/CellNets.lean`
of branch `research/c3-cell-nets` at 59f08f1, renamed as in #413: `LocalYeo.CGraph` is
`LocallyColouredGraph`, and `LocalYeo.CEdge` is `LocallyColouredGraph.Edge`. Three of its parts
are elsewhere:
- the coloured graph of a net (`premiseEdge`, `treeEdges`, `cgraph`), the sequentialisation's
  tool, goes with it in PR E;
- `Sequentialises` goes beside `sequentialises` (PR E);
- `Desequentialises` is beside `desequentialises`, in `CellNetDesequentialisation`.
-/

namespace TranscendentalSyntax.MLL.CellNets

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
with the same literals.

`CNet` does not ask `Θ` to be apart. Cells and components are named by addresses (`PCell.name`,
`Plc.compOf` by first match, `incidence`). So `Correct` and `Connected` express Danos–Regnier
correctness, and connectedness, only on apart placements: on a placement where one address
occurs twice, two leaves are identified. An example [hand]:
- `Θ = [(A ⊗ B, w), (A, w·l), (C, z)]`, with roots `w` and `z` and literals `A`, `B`, `C`;
- cells at `[w·l]`, `[w·r]` and `[z, w·l]`, concluding `[A]`, `[B]` and `[C, A]`.

The cells cover `Θ`. Both leaves at `w·l` are assigned to `w`'s component, and every
switching's incidence multigraph is a tree. The theorems about nets (`desequentialises`, and
`sequentialises` in `CellSequentialisation`) assume `Plc.Apart`. -/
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

/-- The entries at `n` and `n + 1` exchanged: a copy of `LocatedSoundness.swapAt`, which sits in a
stellar module (a known duplication, for a later clean-up). -/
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

/-- **The component of the leaf at `a`**, named by the address of its root. It is found by first
match, so it is the leaf's component when `a` occurs once in `Θ`, as on apart placements. -/
def Plc.compOf (Θ : Plc) (σ : Switching) (a : Addr) : Addr :=
  ((Θ.flatMap fun c => comps σ c.1 c.2 c.2).lookup a).getD a

/-- **The incidence multigraph of a switching.** A vertex for each cell (`inl`, its name) and for
each switched component (`inr`, its root's address). One edge per leaf, from its cell to its
component, listed cell by cell. Colours play no role here (all `0`). -/
def incidence (Θ : Plc) (cells : List (PCell S)) (σ : Switching) :
    LocallyColouredGraph (Addr ⊕ Addr) :=
  cells.flatMap fun c => c.addrs.map fun a => ⟨.inl c.name, .inr (Θ.compOf σ a), 0, 0, nofun⟩

/-- **Correct**: Danos–Regnier acyclicity, for cells of any arity. No switching's incidence
multigraph has a cycle. This is the correctness criterion on apart placements only (see `CNet`). -/
def Correct (Θ : Plc) (cells : List (PCell S)) : Prop := ∀ σ, (incidence Θ cells σ).Acyclic

/-- **Connected**: every switching's incidence multigraph is connected. As with `Correct`, this has
its intended meaning on apart placements only (see `CNet`). -/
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

end TranscendentalSyntax.MLL.CellNets
