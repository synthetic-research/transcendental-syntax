import Probe.PolycategoryCutReduction
import Probe.PolycategoryStaticFusionDefs
import Probe.PolycategoryStaticCorrectness
import Probe.PolycategorySequentialisation

/-!
# Probe (research only, #58 C3): static composition of G-nets, closure, and `compDS` (P4)

Package P4 of the static-composition design (`lit/static-composition-design.md` §§3.5–3.7, 7.2).
Every result is [Lean].

**Static composition is the primary construction.** The composite of two G-nets is the static
fusion of their blocks along the cut's wires (`GNet.fuseBlocks`, `GNet.fuse`, `compP`): no
execution, no `hMGU`, no cut reduction. The executed composite (`compRep`, `GNet.comp`, `compN`) is
its interpretation in the stellar model; that the two agree (`compP = compN hMGU`) is C = E, which
P5 proves on representatives and P6 states on the quotients. Composition on derivations is
syntactic cut elimination (`compDS`), and the bijection with the G-nets carries it to static
composition (S = C).

**The static fusion of two G-nets** (§3.5, `GNet.fuseBlocks`): the blocks of their cells
(`GNet.cells`, `toBlock`), named as `compRep` names its operands, fused along the wires of the cut
(`fuseCut`, P1's interface), at root placements.

**Closure** (§3.6, `GNet.fuseBlocks_gnet`, route R-a): the fusion of two correct G-nets is G-shaped
and satisfies (e).
1. Sequentialisation gives cut-free derivations whose nets present the operands
   (`GNet.exists_gderiv_net'`).
2. Their blocks present the cells (F0′), so their static composite presents the fusion of the
   G-nets (F1′, uniqueness, F0: `fuseCut_congr`).
3. Weak normalisation (P2) reduces the cut-form to a cut-free `d`.
4. The net of `d` presents the static composite (S = C, P3's statement `StepsCutFormNetStmt`).
5. The net of `d` is G-shaped and satisfies (e) (B1, from Theorem W), and both move along the
   presentation (B4).

Nothing executes. `GNet.fuse` builds the G-net through `gnet_iff`'s constructor `GNet.ofShape`, with
the fusion as its stars, literally (`GNet.fuse_stars`).

**Definitions hold no proof of closure.** `GNet.fuse` takes closure as a proposition (`FuseClosed`),
and `fuseClosed` proves it from Theorem W, the laws of fusion and S = C. So the definitions of
`GNet.fuse` and `compP` reduce no cut and sequentialise nothing; only the closure theorem does,
which route R-a allows. Relocation is treated the same way (`ActClosed`, `actClosed`): its closure
goes through sequentialisation and exchange words (`GNet.actBlocks_gnet`).

**The static `∗`-polycategory** (§3.7). `NetP Γ` is the G-nets at the roots of `Γ` up to
presentation of their stars (`presSetoid`).
- `compP`: the class of the static fusion, well defined by F0′, F1′ and uniqueness
  (`GNet.fuse_congr`).
- `actP`: relocation of the blocks of the cells along the list isomorphism (`GNet.actBlocks`),
  well defined by F0′ and F0.
- `identP`: the class of the static G-net of the identity derivation (`GDeriv.gnetStatic_of`),
  whose stars are the canonical identity (`net_identDeriv`).

**Composition by cut elimination** (§7.2, `compDS`): the class of a cut-free reduct of the
cut-form of representatives, the representatives and the reduct chosen (weak normalisation, P2).
Its definition uses only syntax: no fusion, no net, no execution.
- `compDS_mk`: it is the class of every cut-free reduct of the cut-form of every pair of
  representatives. Static: S = C for both reducts, F0′ and F1′ for the operands, and A2's kernel
  (`cutForm_reducts_equiv`).
- On cut-forms, P3's `normalForm_equiv` follows from S = C and the kernel
  (`normalForm_equiv_cutForm`). In general, `normalForm_equiv` (`NormalFormEquivStmt`) makes the
  class of the cut-free reducts of any derivation well defined (`FusionClosure.normalClass_eq`).

**The static bijection** (`derivToNetS`, `[d] ↦ [d.net]`): well defined and injective by A2's
kernel, onto by sequentialisation, as in B3's `GDeriv.net_correspondence_static`. It carries
`compDS` to `compP` (`derivToNetS_compDS`, S = C), `actD` to `actP` (`derivToNetS_actD`, an
exchange word relocates the blocks) and `identD` to `identP` (literally). So it is an isomorphism
of the operations (`derivIsoS : StarIsoUnits …`), with no `hMGU`.

**Hypotheses** (`Prop` arguments until their packages land):
- `hW : CellNets.WitnessOrthogonal`, Theorem W (proved in `main`, #419);
- `hF : FusionLaws`, the laws of fusion (P1);
- `hSC : StepsCutFormNetStmt` and `hNF : NormalFormEquivStmt`, P3's two theorems, with the
  design's statements (§4.5–4.6) and P3's `hF`;
- `hC : FuseClosed` and `hA : ActClosed`, discharged by `fuseClosed hW hF hSC` and
  `actClosed hW hF`.

Scope: G-nets and cut-free G-derivations at root placements; the calculus G with cut, unchanged.
Equality kinds: presentation equivalence of constellations (`PresentationEquivalent`), of block
lists (`BlocksPresEquiv`), and `GDeriv.Equiv` on derivations.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar

/-! ## P3's two theorems, as hypotheses -/

section Hypotheses

/-- **P3's `GDeriv.normalForm_equiv`** (design §4.5), with P3's argument `hF`: two cut-free reducts
of one derivation are `GDeriv.Equiv`. A hypothesis until P3 lands. -/
def NormalFormEquivStmt : Prop :=
  FusionLaws → ∀ {Γ : List Formula} {D d d' : GDeriv Γ} (hd : d.CutFree) (hd' : d'.CutFree),
    GDeriv.Steps D d → GDeriv.Steps D d' → GDeriv.Equiv d d' hd hd'

/-- **P3's `steps_cutForm_net`** (design §4.6, S = C), with P3's argument `hF`: the net of every
cut-free reduct of the cut-form presents the static fusion of the operands' nets. A hypothesis
until P3 lands. -/
def StepsCutFormNetStmt : Prop :=
  FusionLaws → ∀ {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)),
    d₂.CutFree → ∀ (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)), d₁.CutFree →
      ∀ {d : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)}, d.CutFree → GDeriv.Steps (cutForm A d₂ d₁) d →
        d.net.PresentationEquivalent (blockNet (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.blocks d₁.blocks))

end Hypotheses

namespace FusionClosure

/-! ## Presentations: constellations and blocks -/

section Presentations

theorem pe_refl (Φ : RawConstellation signature) : Φ.PresentationEquivalent Φ :=
  ⟨RawConstellation.PresentationEquiv.refl Φ⟩

theorem pe_symm {Φ Φ' : RawConstellation signature} (h : Φ.PresentationEquivalent Φ') :
    Φ'.PresentationEquivalent Φ :=
  let ⟨e⟩ := h; ⟨e.symm⟩

theorem pe_trans {Φ Φ' Φ'' : RawConstellation signature} (h : Φ.PresentationEquivalent Φ')
    (h' : Φ'.PresentationEquivalent Φ'') : Φ.PresentationEquivalent Φ'' :=
  let ⟨e⟩ := h; let ⟨e'⟩ := h'; ⟨e.trans e'⟩

theorem blockVariant_move (f : SequentVertex → SequentVertex) {b b' : Block}
    (h : BlockVariant b b') : BlockVariant (Block.move f b) (Block.move f b') := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ, ?_⟩
  have e : ((Block.move f b).map fun c => (c.1, c.2.1, φ.forward c.2.2)) =
      ((b.map fun c => (c.1, c.2.1, φ.forward c.2.2)).map fun c => (c.1, f c.2.1, c.2.2)) := by
    simp only [Block.move, List.map_map]
    rfl
  rw [e]
  exact hφ.map _

theorem blockVariant_refl (b : Block) : BlockVariant b b := by
  refine ⟨VariablePermutation.identity, ?_⟩
  conv => rhs; rw [← List.map_id b]
  exact .of_eq (List.map_congr_left fun c _ => rfl)

theorem blocksVariant_refl : ∀ bs : List Block, BlocksVariant bs bs
  | [] => .nil
  | b :: bs => .cons (blockVariant_refl b) (blocksVariant_refl bs)

theorem blocksVariant_append {bs₁ bs₁' bs₂ bs₂' : List Block} :
    BlocksVariant bs₁ bs₁' → BlocksVariant bs₂ bs₂' → BlocksVariant (bs₁ ++ bs₂) (bs₁' ++ bs₂')
  | .nil, h => h
  | .cons hb h, h' => .cons hb (blocksVariant_append h h')

theorem blocksVariant_map_move (f : SequentVertex → SequentVertex) {bs bs' : List Block} :
    BlocksVariant bs bs' → BlocksVariant (bs.map (Block.move f)) (bs'.map (Block.move f))
  | .nil => .nil
  | .cons hb h => .cons (blockVariant_move f hb) (blocksVariant_map_move f h)

theorem bpe_of_perm {bs bs' : List Block} (h : bs.Perm bs') : BlocksPresEquiv bs bs' :=
  ⟨bs, h, blocksVariant_refl bs⟩

theorem bpe_of_eq {bs bs' : List Block} (h : bs = bs') : BlocksPresEquiv bs bs' :=
  bpe_of_perm (h ▸ List.Perm.refl bs)

theorem bpe_map_move (f : SequentVertex → SequentVertex) {bs bs' : List Block}
    (h : BlocksPresEquiv bs bs') :
    BlocksPresEquiv (bs.map (Block.move f)) (bs'.map (Block.move f)) := by
  obtain ⟨bs'', hp, hv⟩ := h
  exact ⟨bs''.map (Block.move f), hp.map _, blocksVariant_map_move f hv⟩

theorem bpe_append {bs₁ bs₁' bs₂ bs₂' : List Block} (h₁ : BlocksPresEquiv bs₁ bs₁')
    (h₂ : BlocksPresEquiv bs₂ bs₂') : BlocksPresEquiv (bs₁ ++ bs₂) (bs₁' ++ bs₂') := by
  obtain ⟨c₁, hp₁, hv₁⟩ := h₁
  obtain ⟨c₂, hp₂, hv₂⟩ := h₂
  exact ⟨c₁ ++ c₂, hp₁.append hp₂, blocksVariant_append hv₁ hv₂⟩

theorem map_move_map_move (f g : SequentVertex → SequentVertex) (bs : List Block) :
    (bs.map (Block.move f)).map (Block.move g) = bs.map (Block.move fun u => g (f u)) := by
  rw [List.map_map]
  exact List.map_congr_left fun b _ => Block.move_move g f b

theorem map_move_id (bs : List Block) : bs.map (Block.move fun u => u) = bs := by
  conv => rhs; rw [← List.map_id bs]
  refine List.map_congr_left fun b _ => ?_
  simp [Block.move]

/-- **The blocks of the cells of a G-net at the roots present it** (`GNet.toCNet_stars`). -/
theorem cells_presents {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) :
    N.stars.PresentationEquivalent (blockNet (N.cells.map toBlock)) := by
  have h := N.toCNet_stars
  unfold blockNet
  rw [List.map_map]
  exact h

end Presentations

/-! ## The laws of fusion, in the forms used here -/

section Laws

variable (hF : FusionLaws)
include hF

/-- **The chosen fusion is a fusion** (existence). -/
theorem fuseBlocks_spec (W : List Wire) (bs : List Block) : IsFusion W bs (fuseBlocks W bs) := by
  unfold fuseBlocks
  rw [dite_eq_left (hF.exists_fusion W bs)]
  exact (hF.exists_fusion W bs).choose_spec

/-- **Fusion respects presentations of its input** (F1′ and uniqueness). -/
theorem fuseBlocks_congr {W : List Wire} {bs bs' : List Block} (h : BlocksPresEquiv bs bs') :
    BlocksPresEquiv (fuseBlocks W bs) (fuseBlocks W bs') := by
  obtain ⟨out', h', e⟩ := hF.presEquiv W bs bs' _ h (fuseBlocks_spec hF W bs)
  exact hF.presEquiv_trans _ _ _ e (hF.unique W bs' out' _ h' (fuseBlocks_spec hF W bs'))

/-- **The static composite respects presentations of its operands.** -/
theorem fuseCut_congr {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {g g' f f' : List Block}
    (hg : BlocksPresEquiv g g') (hf : BlocksPresEquiv f f') :
    BlocksPresEquiv (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ g f) (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ g' f') :=
  fuseBlocks_congr hF (bpe_append (bpe_map_move _ hf) (bpe_map_move _ hg))

/-- **Presentation-equivalent G-nets have presentation-equivalent cells** (F0′). -/
theorem cells_congr {Γ : List Formula} {N N' : GNet (rootPlacement Γ 0)}
    (h : N.stars.PresentationEquivalent N'.stars) :
    BlocksPresEquiv (N.cells.map toBlock) (N'.cells.map toBlock) :=
  hF.decode _ _ (pe_trans (pe_symm (cells_presents N)) (pe_trans h (cells_presents N')))

/-- **A derivation whose net presents a G-net has blocks presenting its cells** (F0′). -/
theorem blocks_cells {Γ : List Formula} {d : GDeriv Γ} {N : GNet (rootPlacement Γ 0)}
    (h : d.net.PresentationEquivalent N.stars) : BlocksPresEquiv d.blocks (N.cells.map toBlock) :=
  hF.decode _ _ (pe_trans h (cells_presents N))

end Laws

/-! ## Root maps, and the blocks of exchanges -/

section RootMaps

theorem permAddr_of_length_le {Q : List (Formula × Nat)} {v : SequentVertex} (h : Q.length ≤ v.1) :
    permAddr Q v = v := by
  simp [permAddr, List.getElem?_eq_none h]

/-- **Composed permutations move roots one after the other.** -/
theorem permAddr_trans {Γ Γ' Γ'' : List Formula} (σ : ListIso Γ Γ') (τ : ListIso Γ' Γ'')
    (v : SequentVertex) : permAddr (σ.trans τ).pos v = permAddr τ.pos (permAddr σ.pos v) := by
  obtain ⟨j, π⟩ := v
  by_cases hj : j < σ.pos.length
  · have hlt : σ.pos[j].2 < τ.pos.length := by
      rw [τ.length_pos]
      exact σ.lt_of_mem (List.getElem_mem hj)
    have hj' : j < (σ.trans τ).pos.length := by
      show j < (σ.pos.map _).length
      rw [List.length_map]
      exact hj
    have e : ((σ.trans τ).pos[j]'hj').2 = (τ.pos[σ.pos[j].2]'hlt).2 := by
      simp only [ListIso.trans, List.getElem_map, ListIso.renameBy, List.getElem?_eq_getElem hlt,
        Option.map_some, Option.getD_some]
    simp only [permAddr, List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some, List.getElem?_eq_getElem hlt, e]
  · have h₁ : (σ.trans τ).pos.length ≤ j := by
      show (σ.pos.map _).length ≤ j
      rw [List.length_map]
      omega
    have h₂ : τ.pos.length ≤ j := by
      rw [τ.length_pos, ← σ.length_eq, ← σ.length_pos]
      omega
    have h₀ : σ.pos.length ≤ (j, π).1 := Nat.le_of_not_lt hj
    rw [permAddr_of_length_le h₁, permAddr_of_length_le h₀, permAddr_of_length_le h₂]

/-- **The identity permutation moves no root.** -/
theorem permAddr_zipIdx (Γ : List Formula) (v : SequentVertex) : permAddr Γ.zipIdx v = v := by
  obtain ⟨j, π⟩ := v
  simp only [permAddr, List.getElem?_zipIdx]
  by_cases hj : j < Γ.length
  · simp [List.getElem?_eq_getElem hj]
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt hj)]

theorem permAddr_ofEq {Γ Γ' : List Formula} (h : Γ = Γ') (v : SequentVertex) :
    permAddr (ListIso.ofEq h).pos v = v :=
  permAddr_zipIdx Γ' v

theorem blocks_cast {L L' : List Formula} (h : L = L') (d : GDeriv L) :
    (d.cast h).blocks = d.blocks := by
  subst h
  rfl

/-- **An exchange at a position moves the roots of the blocks by its permutation.** -/
theorem blocks_exchAt (i : Nat) {L : List Formula} (d : GDeriv L) :
    (d.exchAt i).blocks = d.blocks.map (Block.move (permAddr (swapIso i L).pos)) := by
  unfold GDeriv.exchAt swapIso
  by_cases h : i + 1 < L.length
  · simp only [h, ↓reduceDIte, blocks_cast]
    show (d.cast _).blocks.map _ = _
    rw [blocks_cast]
    congr 2
    funext v
    rw [permAddr_trans, permAddr_trans, permAddr_ofEq, permAddr_ofEq]
  · simp only [h, ↓reduceDIte, blocks_cast]
    rw [show permAddr (ListIso.ofEq (Coxeter.swapAt_of_length_le (Nat.le_of_not_lt h)).symm).pos =
      fun v => v from funext (permAddr_ofEq _), map_move_id]

/-- **A word of exchanges moves the roots of the blocks by its permutation.** -/
theorem blocks_exchWord : ∀ (V : Coxeter.Word) {L : List Formula} (d : GDeriv L),
    (d.exchWord V).blocks = d.blocks.map (Block.move (permAddr (wordIso V L).pos))
  | [], L, d => by
      show d.blocks = d.blocks.map (Block.move (permAddr L.zipIdx))
      rw [show permAddr L.zipIdx = fun v => v from funext (permAddr_zipIdx L), map_move_id]
  | i :: V, L, d => by
      show ((d.exchWord V).exchAt i).blocks =
        d.blocks.map (Block.move (permAddr ((wordIso V L).trans (swapIso i _)).pos))
      rw [blocks_exchAt, blocks_exchWord V d, map_move_map_move]
      congr 2
      funext v
      rw [permAddr_trans]

end RootMaps

end FusionClosure

open FusionClosure

/-! ## The static fusion of two G-nets, and its closure (§3.5–3.6) -/

section Closure

/-- **The static fusion of two G-nets at the roots** (§3.5): the blocks of their cells, named as
`compRep` names its operands, fused along the cut's wires. Nothing executes. -/
noncomputable def GNet.fuseBlocks {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    List Block :=
  fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ (N₂.cells.map toBlock) (N₁.cells.map toBlock)

/-- **Closure of static fusion, as a proposition**: the static fusion of two G-nets at the roots
is G-shaped and satisfies (e) at the roots of the composite. `GNet.fuse` takes it as an argument,
so that the definition of composition holds no proof of closure; `fuseClosed` proves it. -/
def FuseClosed : Prop :=
  ∀ {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)),
    GShape (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0) (blockNet (GNet.fuseBlocks N₂ N₁)) ∧
      CondE (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0) (blockNet (GNet.fuseBlocks N₂ N₁))

/-- **Closure: the static fusion of correct G-nets is a correct G-net** (§3.6), by route R-a.
Sequentialisation gives cut-free derivations of the operands (`GNet.exists_gderiv_net'`); their
blocks present the cells (F0′), so their static composite presents the fusion of the G-nets (F1′,
uniqueness, F0). Weak normalisation reduces the cut-form to a cut-free `d` (P2), whose net presents
the static composite (S = C, P3's statement). The net of `d` is G-shaped and satisfies (e) (B1),
and both move along the presentation (B4). Nothing executes. -/
theorem GNet.fuseBlocks_gnet (hW : CellNets.WitnessOrthogonal) (hF : FusionLaws)
    (hSC : StepsCutFormNetStmt) {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    GShape (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0) (blockNet (GNet.fuseBlocks N₂ N₁)) ∧
      CondE (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0) (blockNet (GNet.fuseBlocks N₂ N₁)) := by
  obtain ⟨d₁, h₁, e₁⟩ := GNet.exists_gderiv_net' N₁
  obtain ⟨d₂, h₂, e₂⟩ := GNet.exists_gderiv_net' N₂
  obtain ⟨d, hd, hs⟩ := GDeriv.exists_cutFree_steps (cutForm A d₂ d₁)
  have hf := fuseCut_congr hF (A := A) (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂) (Δ₁ := Δ₁) (Δ₂ := Δ₂)
    (blocks_cells hF e₂) (blocks_cells hF e₁)
  obtain ⟨e⟩ := pe_trans (hSC hF d₂ h₂ d₁ h₁ hd hs) (hF.bridge _ _ hf)
  exact ⟨(d.net_gShape hd).of_presentationEquiv e, (d.net_condE_of hW hd).of_presentationEquiv e⟩

/-- **Closure of static fusion** (§3.6), from Theorem W, the laws of fusion and S = C. -/
theorem fuseClosed (hW : CellNets.WitnessOrthogonal) (hF : FusionLaws) (hSC : StepsCutFormNetStmt) :
    FuseClosed :=
  fun N₂ N₁ => GNet.fuseBlocks_gnet hW hF hSC N₂ N₁

/-- **The static fusion of two G-nets, as a G-net** (through `gnet_iff`'s constructor
`GNet.ofShape`): its stars are the static fusion, literally (`GNet.fuse_stars`). -/
noncomputable def GNet.fuse (hC : FuseClosed) {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    GNet (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0) :=
  GNet.ofShape (hC N₂ N₁).1 (hC N₂ N₁).2

theorem GNet.fuse_stars (hC : FuseClosed) {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    (GNet.fuse hC N₂ N₁).stars = blockNet (GNet.fuseBlocks N₂ N₁) :=
  rfl

end Closure

/-! ## The relocation of a G-net along a list isomorphism -/

section Action

/-- **A G-net relocated along a list isomorphism**: the blocks of its cells, each root `k` moved
to `σ.pos[k].2`. -/
noncomputable def GNet.actBlocks {Γ Γ' : List Formula} (σ : ListIso Γ Γ')
    (N : GNet (rootPlacement Γ 0)) : List Block :=
  (N.cells.map toBlock).map (Block.move (permAddr σ.pos))

/-- **Closure of relocation, as a proposition**: a G-net at the roots, relocated along a list
isomorphism, is G-shaped and satisfies (e) at the new roots. `GNet.act` takes it as an argument, as
`GNet.fuse` takes `FuseClosed`; `actClosed` proves it. -/
def ActClosed : Prop :=
  ∀ {Γ Γ' : List Formula} (σ : ListIso Γ Γ') (N : GNet (rootPlacement Γ 0)),
    GShape (rootPlacement Γ' 0) (blockNet (GNet.actBlocks σ N)) ∧
      CondE (rootPlacement Γ' 0) (blockNet (GNet.actBlocks σ N))

/-- **The relocation of a correct G-net is a correct G-net**, statically. Sequentialisation gives
a cut-free derivation `d` whose net presents the G-net; the exchange word of a word realising `σ`
relocates the blocks of `d` by `σ` (`blocks_exchWord`, `wordOf_spec`), and the net of a cut-free
derivation is G-shaped and satisfies (e) (B1); both move along the presentation (F0′, F0, B4). -/
theorem GNet.actBlocks_gnet (hW : CellNets.WitnessOrthogonal) (hF : FusionLaws)
    {Γ Γ' : List Formula} (σ : ListIso Γ Γ') (N : GNet (rootPlacement Γ 0)) :
    GShape (rootPlacement Γ' 0) (blockNet (GNet.actBlocks σ N)) ∧
      CondE (rootPlacement Γ' 0) (blockNet (GNet.actBlocks σ N)) := by
  obtain ⟨d, hd, e⟩ := GNet.exists_gderiv_net' N
  have hd' : ((d.exchWord (wordOf σ)).cast (wordOf_spec σ).1).CutFree :=
    GDeriv.cutFree_cast _ (GDeriv.cutFree_exchWord _ hd)
  have hb : ((d.exchWord (wordOf σ)).cast (wordOf_spec σ).1).blocks =
      d.blocks.map (Block.move (permAddr σ.pos)) := by
    rw [blocks_cast, blocks_exchWord, (wordOf_spec σ).2]
  have hp : BlocksPresEquiv ((d.exchWord (wordOf σ)).cast (wordOf_spec σ).1).blocks
      (GNet.actBlocks σ N) := by
    rw [hb]
    exact bpe_map_move _ (blocks_cells hF e)
  obtain ⟨e'⟩ := hF.bridge _ _ hp
  exact ⟨(GDeriv.net_gShape _ hd').of_presentationEquiv e',
    (GDeriv.net_condE_of hW _ hd').of_presentationEquiv e'⟩

/-- **Closure of relocation**, from Theorem W and the laws of fusion. -/
theorem actClosed (hW : CellNets.WitnessOrthogonal) (hF : FusionLaws) : ActClosed :=
  fun σ N => GNet.actBlocks_gnet hW hF σ N

/-- **The relocated G-net.** -/
noncomputable def GNet.act (hA : ActClosed) {Γ Γ' : List Formula} (σ : ListIso Γ Γ')
    (N : GNet (rootPlacement Γ 0)) : GNet (rootPlacement Γ' 0) :=
  GNet.ofShape (hA σ N).1 (hA σ N).2

theorem GNet.act_stars (hA : ActClosed) {Γ Γ' : List Formula} (σ : ListIso Γ Γ')
    (N : GNet (rootPlacement Γ 0)) : (GNet.act hA σ N).stars = blockNet (GNet.actBlocks σ N) :=
  rfl

end Action

/-! ## The static `∗`-polycategory `NetP` (§3.7) -/

section NetP

/-- **Presentation equivalence on the G-nets of a root placement.** -/
def presSetoid (Γ : List Formula) : Setoid (GNet (rootPlacement Γ 0)) where
  r N N' := N.stars.PresentationEquivalent N'.stars
  iseqv := ⟨fun N => pe_refl N.stars, fun h => pe_symm h, fun h h' => pe_trans h h'⟩

/-- **The G-nets on the root placement of `Γ`, up to presentation.** -/
def NetP (Γ : List Formula) : Type := Quotient (presSetoid Γ)

/-- **The class of a G-net.** -/
def NetP.mk {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) : NetP Γ :=
  Quotient.mk (presSetoid Γ) N

theorem NetP.mk_eq_iff {Γ : List Formula} {N N' : GNet (rootPlacement Γ 0)} :
    NetP.mk N = NetP.mk N' ↔ N.stars.PresentationEquivalent N'.stars :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

@[elab_as_elim]
theorem NetP.ind {Γ : List Formula} {P : NetP Γ → Prop}
    (h : ∀ N : GNet (rootPlacement Γ 0), P (NetP.mk N)) (x : NetP Γ) : P x :=
  Quotient.ind h x

/-- **The static fusion respects presentations of its operands** (F0′, F1′, uniqueness, F0). -/
theorem GNet.fuse_congr (hC : FuseClosed) (hF : FusionLaws) {A : Formula}
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {N₂ N₂' : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0)}
    {N₁ N₁' : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)}
    (e₂ : N₂.stars.PresentationEquivalent N₂'.stars)
    (e₁ : N₁.stars.PresentationEquivalent N₁'.stars) :
    (GNet.fuse hC N₂ N₁).stars.PresentationEquivalent (GNet.fuse hC N₂' N₁').stars :=
  hF.bridge _ _ (fuseCut_congr hF (cells_congr hF e₂) (cells_congr hF e₁))

/-- **Static composition** (§3.7): the class of the static fusion, `[GNet.fuse hC N₂ N₁]`. Well
defined by F0′, F1′ and uniqueness. Nothing executes, and no cut is reduced. -/
noncomputable def compP (hC : FuseClosed) (hF : FusionLaws) (A : Formula)
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} :
    NetP (Ψ₁ ++ A.dual :: Ψ₂) → NetP (Δ₁ ++ A :: Δ₂) → NetP (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) :=
  Quotient.lift₂ (fun N₂ N₁ => NetP.mk (GNet.fuse hC N₂ N₁))
    fun _ _ _ _ e₂ e₁ => Quotient.sound (GNet.fuse_congr hC hF e₂ e₁)

theorem compP_mk (hC : FuseClosed) (hF : FusionLaws) {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    compP hC hF A (NetP.mk N₂) (NetP.mk N₁) = NetP.mk (GNet.fuse hC N₂ N₁) :=
  rfl

/-- **Relocation respects presentations** (F0′, F0). -/
theorem GNet.act_congr (hA : ActClosed) (hF : FusionLaws) {Γ Γ' : List Formula}
    (σ : ListIso Γ Γ') {N N' : GNet (rootPlacement Γ 0)}
    (e : N.stars.PresentationEquivalent N'.stars) :
    (GNet.act hA σ N).stars.PresentationEquivalent (GNet.act hA σ N').stars :=
  hF.bridge _ _ (bpe_map_move _ (cells_congr hF e))

/-- **The action, statically**: relocation along the list isomorphism (§3.7). -/
noncomputable def actP (hA : ActClosed) (hF : FusionLaws) {Γ Γ' : List Formula}
    (σ : ListIso Γ Γ') : NetP Γ → NetP Γ' :=
  Quotient.lift (fun N => NetP.mk (GNet.act hA σ N))
    fun _ _ e => Quotient.sound (GNet.act_congr hA hF σ e)

theorem actP_mk (hA : ActClosed) (hF : FusionLaws) {Γ Γ' : List Formula}
    (σ : ListIso Γ Γ') (N : GNet (rootPlacement Γ 0)) :
    actP hA hF σ (NetP.mk N) = NetP.mk (GNet.act hA σ N) :=
  rfl

/-- **The identities, statically**: the class of the static G-net of the identity derivation
(`GDeriv.gnetStatic_of`), whose stars are its net, the canonical identity (`net_identDeriv`). -/
def identP (hW : CellNets.WitnessOrthogonal) (A : Formula) : NetP [A, A.dual] :=
  NetP.mk (GDeriv.gnetStatic_of hW (identDeriv A) (identDeriv_cutFree A))

end NetP

/-! ## Composition by cut elimination on `DerivE`, and the static bijection (§7.2) -/

section CompDS

/-- **A representative of a class**, chosen (core Lean has no `Quotient.out`). -/
noncomputable def FusionClosure.repOf {α : Type} {s : Setoid α} (q : Quotient s) : α :=
  Classical.choose (Quotient.exists_rep q)

theorem FusionClosure.mk_repOf {α : Type} {s : Setoid α} (q : Quotient s) :
    Quotient.mk s (FusionClosure.repOf q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

/-- **A cut-free reduct of a derivation**, chosen through weak normalisation (P2's
`GDeriv.exists_cutFree_steps`). -/
noncomputable def FusionClosure.reductOf {Γ : List Formula} (D : GDeriv Γ) : GDeriv Γ :=
  Classical.choose (GDeriv.exists_cutFree_steps D)

theorem FusionClosure.reductOf_cutFree {Γ : List Formula} (D : GDeriv Γ) :
    (FusionClosure.reductOf D).CutFree :=
  (Classical.choose_spec (GDeriv.exists_cutFree_steps D)).1

theorem FusionClosure.steps_reductOf {Γ : List Formula} (D : GDeriv Γ) :
    GDeriv.Steps D (FusionClosure.reductOf D) :=
  (Classical.choose_spec (GDeriv.exists_cutFree_steps D)).2

/-- **The class of the cut-free reducts of a derivation**, the reduct chosen through weak
normalisation. By P3's `normalForm_equiv`, it is the class of every cut-free reduct
(`normalClass_eq`). -/
noncomputable def FusionClosure.normalClass {Γ : List Formula} (D : GDeriv Γ) : DerivE Γ :=
  DerivE.mk (FusionClosure.reductOf D) (FusionClosure.reductOf_cutFree D)

theorem FusionClosure.normalClass_eq (hNF : NormalFormEquivStmt) (hF : FusionLaws)
    {Γ : List Formula} {D d : GDeriv Γ} (hd : d.CutFree) (h : GDeriv.Steps D d) :
    FusionClosure.normalClass D = DerivE.mk d hd :=
  DerivE.mk_eq_iff.2 (hNF hF _ hd (FusionClosure.steps_reductOf D) h)

/-- **Composition on `DerivE`, by syntactic cut elimination** (§7.2): the class of a cut-free
reduct of the cut-form of representatives, the reduct chosen through weak normalisation. The
definition uses only syntax: representatives, the cut-form and the reduction steps; no fusion, no
net and no execution. That the class is that of any cut-free reduct of the cut-form of any
representatives is `compDS_mk`, which is static. -/
noncomputable def compDS (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (x₂ : DerivE (Ψ₁ ++ A.dual :: Ψ₂)) (x₁ : DerivE (Δ₁ ++ A :: Δ₂)) :
    DerivE (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) :=
  FusionClosure.normalClass (cutForm A (FusionClosure.repOf x₂).1 (FusionClosure.repOf x₁).1)

/-- **Two cut-free reducts of the cut-forms of equivalent operands are equivalent**: S = C for
both, F0′ and F1′ for the operands, and A2's static kernel. -/
theorem cutForm_reducts_equiv (hF : FusionLaws) (hSC : StepsCutFormNetStmt) {A : Formula}
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {d₂ d₂' : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)} {h₂ : d₂.CutFree}
    {h₂' : d₂'.CutFree} {d₁ d₁' : GDeriv (Δ₁ ++ A :: Δ₂)} {h₁ : d₁.CutFree} {h₁' : d₁'.CutFree}
    (e₂ : GDeriv.Equiv d₂ d₂' h₂ h₂') (e₁ : GDeriv.Equiv d₁ d₁' h₁ h₁')
    {d d' : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)} (hd : d.CutFree) (hd' : d'.CutFree)
    (h : GDeriv.Steps (cutForm A d₂ d₁) d) (h' : GDeriv.Steps (cutForm A d₂' d₁') d') :
    GDeriv.Equiv d d' hd hd' := by
  apply (GDeriv.net_presentationEquivalent_iff d d' hd hd').1
  have p₂ := (GDeriv.net_presentationEquivalent_iff d₂ d₂' h₂ h₂').2 e₂
  have p₁ := (GDeriv.net_presentationEquivalent_iff d₁ d₁' h₁ h₁').2 e₁
  have hb := fuseCut_congr hF (A := A) (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂) (Δ₁ := Δ₁) (Δ₂ := Δ₂)
    (hF.decode _ _ p₂) (hF.decode _ _ p₁)
  exact pe_trans (hSC hF d₂ h₂ d₁ h₁ hd h)
    (pe_trans (hF.bridge _ _ hb) (pe_symm (hSC hF d₂' h₂' d₁' h₁' hd' h')))

/-- **`compDS` is the class of any cut-free reduct of the cut-form of any representatives**
(static: S = C, the laws of fusion and A2's kernel). -/
theorem compDS_mk (hF : FusionLaws) (hSC : StepsCutFormNetStmt) {A : Formula}
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (h₂ : d₂.CutFree)
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) {d : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)}
    (hd : d.CutFree) (h : GDeriv.Steps (cutForm A d₂ d₁) d) :
    compDS A (DerivE.mk d₂ h₂) (DerivE.mk d₁ h₁) = DerivE.mk d hd := by
  apply DerivE.mk_eq_iff.2
  have e₂ : GDeriv.Equiv (FusionClosure.repOf (DerivE.mk d₂ h₂)).1 d₂
      (FusionClosure.repOf (DerivE.mk d₂ h₂)).2 h₂ :=
    Quotient.exact (FusionClosure.mk_repOf (DerivE.mk d₂ h₂))
  have e₁ : GDeriv.Equiv (FusionClosure.repOf (DerivE.mk d₁ h₁)).1 d₁
      (FusionClosure.repOf (DerivE.mk d₁ h₁)).2 h₁ :=
    Quotient.exact (FusionClosure.mk_repOf (DerivE.mk d₁ h₁))
  exact cutForm_reducts_equiv hF hSC e₂ e₁ _ hd (FusionClosure.steps_reductOf _) h

/-- **P3's `normalForm_equiv` at the cut-forms follows from S = C** and A2's kernel: two cut-free
reducts of one cut-form are equivalent. -/
theorem normalForm_equiv_cutForm (hF : FusionLaws) (hSC : StepsCutFormNetStmt) {A : Formula}
    {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (h₂ : d₂.CutFree)
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) {d d' : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)}
    (hd : d.CutFree) (hd' : d'.CutFree) (h : GDeriv.Steps (cutForm A d₂ d₁) d)
    (h' : GDeriv.Steps (cutForm A d₂ d₁) d') : GDeriv.Equiv d d' hd hd' :=
  cutForm_reducts_equiv hF hSC (h₂ := h₂) (h₂' := h₂) (h₁ := h₁) (h₁' := h₁) (GEquiv.refl _)
    (GEquiv.refl _) hd hd' h h'

/-- **The class of a cut-free derivation in `NetP`**: its static G-net, whose stars are its net. -/
def derivToNetS (hW : CellNets.WitnessOrthogonal) {Γ : List Formula} : DerivE Γ → NetP Γ :=
  Quotient.lift (fun d => NetP.mk (GDeriv.gnetStatic_of hW d.1 d.2))
    fun d d' e => Quotient.sound ((GDeriv.net_presentationEquivalent_iff d.1 d'.1 d.2 d'.2).2 e)

theorem derivToNetS_mk (hW : CellNets.WitnessOrthogonal) {Γ : List Formula} (d : GDeriv Γ)
    (hd : d.CutFree) : derivToNetS hW (DerivE.mk d hd) = NetP.mk (GDeriv.gnetStatic_of hW d hd) :=
  rfl

/-- **Injective: A2's static kernel.** -/
theorem derivToNetS_injective (hW : CellNets.WitnessOrthogonal) {Γ : List Formula} :
    Function.Injective (derivToNetS hW (Γ := Γ)) := fun a b =>
  Quotient.inductionOn₂ a b fun d d' h =>
    Quotient.sound ((GDeriv.net_presentationEquivalent_iff d.1 d'.1 d.2 d'.2).1 (Quotient.exact h))

/-- **Surjective: sequentialisation** (`GNet.exists_gderiv_net'`), over every list. -/
theorem derivToNetS_surjective (hW : CellNets.WitnessOrthogonal) {Γ : List Formula} :
    Function.Surjective (derivToNetS hW (Γ := Γ)) := fun n =>
  Quotient.inductionOn n fun N => by
    obtain ⟨d, hd, e⟩ := GNet.exists_gderiv_net' N
    exact ⟨DerivE.mk d hd, Quotient.sound e⟩

/-- **The inverse**: a chosen cut-free derivation whose net presents the G-net. -/
noncomputable def netToDerivS (hW : CellNets.WitnessOrthogonal) {Γ : List Formula} (n : NetP Γ) :
    DerivE Γ :=
  Classical.choose (derivToNetS_surjective hW n)

theorem derivToNetS_netToDerivS (hW : CellNets.WitnessOrthogonal) {Γ : List Formula}
    (n : NetP Γ) : derivToNetS hW (netToDerivS hW n) = n :=
  Classical.choose_spec (derivToNetS_surjective hW n)

theorem netToDerivS_derivToNetS (hW : CellNets.WitnessOrthogonal) {Γ : List Formula}
    (x : DerivE Γ) : netToDerivS hW (derivToNetS hW x) = x :=
  derivToNetS_injective hW (derivToNetS_netToDerivS hW _)

/-- **S = C on the quotients**: the static G-net of the composite by cut elimination is the static
composite of the static G-nets. -/
theorem derivToNetS_compDS (hW : CellNets.WitnessOrthogonal) (hC : FuseClosed) (hF : FusionLaws)
    (hSC : StepsCutFormNetStmt) (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (x₂ : DerivE (Ψ₁ ++ A.dual :: Ψ₂)) (x₁ : DerivE (Δ₁ ++ A :: Δ₂)) :
    derivToNetS hW (compDS A x₂ x₁) = compP hC hF A (derivToNetS hW x₂) (derivToNetS hW x₁) := by
  induction x₂ using DerivE.ind with | h d₂ h₂ => ?_
  induction x₁ using DerivE.ind with | h d₁ h₁ => ?_
  obtain ⟨d, hd, hs⟩ := GDeriv.exists_cutFree_steps (cutForm A d₂ d₁)
  rw [compDS_mk hF hSC d₂ h₂ d₁ h₁ hd hs, derivToNetS_mk, derivToNetS_mk, derivToNetS_mk, compP_mk]
  apply Quotient.sound
  show d.net.PresentationEquivalent (blockNet (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂
    ((GDeriv.gnetStatic_of hW d₂ h₂).cells.map toBlock)
    ((GDeriv.gnetStatic_of hW d₁ h₁).cells.map toBlock)))
  exact pe_trans (hSC hF d₂ h₂ d₁ h₁ hd hs) (hF.bridge _ _ (fuseCut_congr hF
    (blocks_cells hF (pe_refl _)) (blocks_cells hF (pe_refl _))))

/-- **The action commutes with the bijection**: an exchange word relocates the blocks
(`blocks_exchWord`). -/
theorem derivToNetS_actD (hW : CellNets.WitnessOrthogonal) (hA : ActClosed) (hF : FusionLaws)
    {Γ Γ' : List Formula} (σ : ListIso Γ Γ') (x : DerivE Γ) :
    derivToNetS hW (actD σ x) = actP hA hF σ (derivToNetS hW x) := by
  induction x using DerivE.ind with | h d hd => ?_
  rw [actD_mk, derivToNetS_mk, derivToNetS_mk, actP_mk]
  apply Quotient.sound
  show blockNet ((d.exchWord (wordOf σ)).cast (wordOf_spec σ).1).blocks |>.PresentationEquivalent
    (blockNet (((GDeriv.gnetStatic_of hW d hd).cells.map toBlock).map
      (Block.move (permAddr σ.pos))))
  rw [blocks_cast, blocks_exchWord, (wordOf_spec σ).2]
  exact hF.bridge _ _ (bpe_map_move _ (blocks_cells hF (pe_refl _)))

theorem derivToNetS_identD (hW : CellNets.WitnessOrthogonal) (A : Formula) :
    derivToNetS hW (identD A) = identP hW A :=
  rfl

/-- **The static correspondence, with the operations**: the cut-free G-derivations up to
`GDeriv.Equiv`, with composition by cut elimination (`compDS`), the action by exchange words
(`actD`) and the identity derivations (`identD`), and the G-nets up to presentation, with static
composition (`compP`), relocation (`actP`) and the static identities (`identP`), are isomorphic on
the same objects, by `[d] ↦ [d.net]`. Static: Theorem W, the laws of fusion and S = C as
hypotheses; nothing executes. -/
noncomputable def derivIsoS (hW : CellNets.WitnessOrthogonal) (hC : FuseClosed) (hA : ActClosed)
    (hF : FusionLaws) (hSC : StepsCutFormNetStmt) :
    StarIsoUnits Formula.dual DerivE NetP actD (actP hA hF) compDS (compP hC hF) identD
      (identP hW) where
  toFun := derivToNetS hW
  invFun := netToDerivS hW
  left_inv := netToDerivS_derivToNetS hW
  right_inv := derivToNetS_netToDerivS hW
  map_act := fun σ a => derivToNetS_actD hW hA hF σ a
  map_comp := fun A _ _ _ _ g f => derivToNetS_compDS hW hC hF hSC A g f
  map_ident := derivToNetS_identD hW

end CompDS

end TranscendentalSyntax.MLL.ProbeMultiplicative
