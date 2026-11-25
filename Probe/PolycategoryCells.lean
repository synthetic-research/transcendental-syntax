import Probe.PolycategoryNetInterp
import TranscendentalSyntax.CellNets

/-!
# Probe (research only, #58 C3): G's cells and derivations, in layer 2's terms (track D)

Track D, WP3 of the Lean design for the generalised sequentialisation (`lit/seq-design.md` §4.1).
Every result is [Lean].

- **G's cell signature** (`ProbeMultiplicative.GSig`): the cells are the generalised axioms
  `{e // GAxiom e}`, concluding `GAxiom.sequent e`; not empty (`polar` gives an entry) and of
  literals (`lit s i` is `Xᵢ` or `Xᵢ^⊥`).
- **Addresses**: layer 2's `Side` and `Addr` against the library's `Branch` and `SequentVertex`
  (`CellNets.Side.toBranch`, `CellNets.Addr.toVertex`, `ProbeMultiplicative.vertexToAddr`), inverse
  to each other and commuting with `child`.
- **Derivations**: cut-free G-derivations and layer 2's derivations over `GSig` are the same trees
  (`ProbeMultiplicative.GDeriv.toCDeriv`, `CellNets.CDeriv.toGDeriv`, both round trips), and the
  latter are cut-free (`CellNets.CDeriv.toGDeriv_cutFree`).
- **A placed cell as a block** (`ProbeMultiplicative.toBlock`): sign, address and variable of each
  entry.

**Not here** (next): `blocks_toGDeriv`, that Track D's blocks are the cells placed at the roots.

Scope: the localised stellar model's G-derivations and layer 2's interface, unchanged; no `hMGU`.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar LocalisedStellar

/-! ## G's cell signature -/

/-- **G's cells**: the generalised axioms. -/
def ProbeMultiplicative.GSig : CellNets.CellSig where
  Cell := {e : List ProbeMultiplicative.GEntry // ProbeMultiplicative.GAxiom e}
  concl c := ProbeMultiplicative.GAxiom.sequent c.1
  concl_ne c := fun he => by
    obtain ⟨i, z, h, -⟩ := c.2.polar
    have : c.1 = [] := List.map_eq_nil_iff.mp he
    rw [this] at h
    cases h
  concl_lit c := fun A hA => by
    obtain ⟨⟨s, i, z⟩, -, rfl⟩ := List.mem_map.mp hA
    cases s <;> trivial

/-! ## Addresses -/

/-- **A side, as a branch.** -/
def CellNets.Side.toBranch : CellNets.Side → Branch
  | .l => .left
  | .r => .right

/-- **A branch, as a side.** -/
def ProbeMultiplicative.branchToSide : Branch → CellNets.Side
  | .left => .l
  | .right => .r

/-- **A layer-2 address, as a sequent vertex.** -/
def CellNets.Addr.toVertex (a : CellNets.Addr) : SequentVertex :=
  (a.1, a.2.map CellNets.Side.toBranch)

/-- **A sequent vertex, as a layer-2 address**: the inverse. -/
def ProbeMultiplicative.vertexToAddr (v : SequentVertex) : CellNets.Addr :=
  (v.1, v.2.map ProbeMultiplicative.branchToSide)

theorem ProbeMultiplicative.vertexToAddr_toVertex (a : CellNets.Addr) :
    ProbeMultiplicative.vertexToAddr a.toVertex = a := by
  obtain ⟨k, l⟩ := a
  simp only [CellNets.Addr.toVertex, ProbeMultiplicative.vertexToAddr, List.map_map]
  congr 1
  conv => rhs; rw [← List.map_id l]
  exact List.map_congr_left fun s _ => by cases s <;> rfl

theorem ProbeMultiplicative.toVertex_vertexToAddr (v : SequentVertex) :
    (ProbeMultiplicative.vertexToAddr v).toVertex = v := by
  obtain ⟨k, l⟩ := v
  simp only [CellNets.Addr.toVertex, ProbeMultiplicative.vertexToAddr, List.map_map]
  congr 1
  conv => rhs; rw [← List.map_id l]
  exact List.map_congr_left fun s _ => by cases s <;> rfl

/-- **`toVertex` commutes with `child`.** -/
theorem ProbeMultiplicative.toVertex_child (a : CellNets.Addr) (s : CellNets.Side) :
    (a.child s).toVertex = child a.toVertex s.toBranch := by
  simp [CellNets.Addr.child, CellNets.Addr.toVertex, child]

/-! ## Derivations -/

/-- **A cut-free G-derivation, as a layer-2 derivation.** -/
def ProbeMultiplicative.GDeriv.toCDeriv : {Γ : List Formula} →
    (d : ProbeMultiplicative.GDeriv Γ) → d.CutFree →
      CellNets.CDeriv ProbeMultiplicative.GSig Γ
  | _, .ax e h, _ => .ax (S := ProbeMultiplicative.GSig) ⟨e, h⟩
  | _, .par d, hd => .par (d.toCDeriv hd)
  | _, .tensor d d', hd => .tensor (d.toCDeriv hd.1) (d'.toCDeriv hd.2)
  | _, .exch Γ d, hd => .exch Γ (d.toCDeriv hd)
  | _, .cut _ _, hd => hd.elim

/-- **A layer-2 derivation over `GSig`, as a G-derivation.** -/
def CellNets.CDeriv.toGDeriv : {Γ : List Formula} →
    CellNets.CDeriv ProbeMultiplicative.GSig Γ → ProbeMultiplicative.GDeriv Γ
  | _, .ax c => .ax c.1 c.2
  | _, .par d => .par d.toGDeriv
  | _, .tensor d d' => .tensor d.toGDeriv d'.toGDeriv
  | _, .exch Γ d => .exch Γ d.toGDeriv

/-- **It is cut-free.** -/
theorem CellNets.CDeriv.toGDeriv_cutFree : ∀ {Γ : List Formula}
    (d : CellNets.CDeriv ProbeMultiplicative.GSig Γ), d.toGDeriv.CutFree
  | _, .ax _ => trivial
  | _, .par d => d.toGDeriv_cutFree
  | _, .tensor d d' => ⟨d.toGDeriv_cutFree, d'.toGDeriv_cutFree⟩
  | _, .exch _ d => d.toGDeriv_cutFree

/-- **The round trips are the identity.** -/
theorem ProbeMultiplicative.GDeriv.toGDeriv_toCDeriv : ∀ {Γ : List Formula}
    (d : ProbeMultiplicative.GDeriv Γ) (hd : d.CutFree), (d.toCDeriv hd).toGDeriv = d
  | _, .ax _ _, _ => rfl
  | _, .par d, hd => congrArg _ (d.toGDeriv_toCDeriv hd)
  | _, .tensor d d', hd => by
      show ProbeMultiplicative.GDeriv.tensor (d.toCDeriv hd.1).toGDeriv
        (d'.toCDeriv hd.2).toGDeriv = _
      rw [d.toGDeriv_toCDeriv hd.1, d'.toGDeriv_toCDeriv hd.2]
  | _, .exch _ d, hd => congrArg _ (d.toGDeriv_toCDeriv hd)
  | _, .cut _ _, hd => hd.elim

theorem CellNets.CDeriv.toCDeriv_toGDeriv : ∀ {Γ : List Formula}
    (d : CellNets.CDeriv ProbeMultiplicative.GSig Γ),
      d.toGDeriv.toCDeriv d.toGDeriv_cutFree = d
  | _, .ax _ => rfl
  | _, .par d => congrArg _ d.toCDeriv_toGDeriv
  | _, .tensor d d' => by
      show CellNets.CDeriv.tensor (d.toGDeriv.toCDeriv _) (d'.toGDeriv.toCDeriv _) = _
      rw [d.toCDeriv_toGDeriv, d'.toCDeriv_toGDeriv]
  | _, .exch _ d => congrArg _ d.toCDeriv_toGDeriv

/-! ## Placed cells as blocks -/

/-- **A placed cell as one of Track D's blocks**: sign, address and variable of each entry. -/
def ProbeMultiplicative.toBlock (c : CellNets.PCell ProbeMultiplicative.GSig) :
    ProbeMultiplicative.Block :=
  (c.cell.1.zip c.addrs).map fun x => (x.1.1, x.2.toVertex, x.1.2.2)

end TranscendentalSyntax.MLL
