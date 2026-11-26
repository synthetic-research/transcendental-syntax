import Probe.PolycategoryCutReduction
import Probe.PolycategoryStaticFusionDefs
import Probe.PolycategoryStaticCorrectness
import Probe.PolycategorySequentialisation

/-!
# Probe (research only, #58 C3): static composition of G-nets, `NetP`, and `compDS` (P4)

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

**The laws, statically** (`netP_rightStarUnits`: Shulman's Definition 7.2 for `X = {0} × N`, with
units, as transcribed in `Probe/PolycategoryStarDef.lean`). Every law is proved on blocks from the
laws of fusion; each side is one fusion of the operands' blocks, moved to their final places, along
the cuts' wires, and uniqueness concludes (`bpe_of_isFusion`).
- The action: functorial (`actP_refl`, `actP_trans`), the permutation of a composite permutation.
- Equivariance (2.7, `compP_equivariance`): F3 moves the composite by the induced permutation
  (`equivariance_blocks`); the roots of each operand land where equivariance puts them.
- The clause on composites (`compP_composites`): the dual composite fuses the same blocks along the
  same wires, read the other way round (`composites_blocks`, `isFusion_swap`).
- The units (`compP_unit_left`, `compP_unit_right`): F6 on the identity derivation's blocks, which
  are its η-blocks (`identDeriv_blocks`, from `links_etaExpansion`), against a G-net that holds
  each leaf of the cut formula once with its literal's sign (`cells_count`, `cells_sign`, from the
  covering of its cells).
- Sequential and parallel associativity (2.4)–(2.6) (`compP_assoc_after`, `compP_assoc_before`,
  `compP_parallel_out_ba`, `compP_parallel_out_ab`, `compP_parallel_in_ab`,
  `compP_parallel_in_ba`): a composite with a composite operand is one fusion along both cuts
  (`isFusion_nestRight`, `isFusion_nestLeft`: F3 twice, F4, F1, F2). Both interfaces are sent to
  fresh roots past the conclusion (`fresh`), the inner one before it is moved under the outer
  naming, so a nested interface never meets an outer root: the trap of design §4.5 cannot arise,
  and F7 is not needed. The two sides then fuse the same moved blocks (`perm_rot`, …) along the
  same wires.

The root maps are in closed form (`cutLeft`, `cutRight`, `blockRoot`, `fresh`; the namings by
`permAddr_leftNames`, `permAddr_rightNames`, `permAddr_swap`), and each identity of root maps is
checked region by region by `omega`.

**Composition by cut elimination** (§7.2, `compDS`): the class of a cut-free reduct of the
cut-form of representatives, the representatives and the reduct chosen (weak normalisation, P2).
Its definition uses only syntax: no fusion, no net, no execution.
- `compDS_mk`: it is the class of every cut-free reduct of the cut-form of every pair of
  representatives. Static: S = C for both reducts, F0′ and F1′ for the operands, and A2's kernel
  (`cutForm_reducts_equiv`). So the well-definedness of `compDS` goes through the static net, while
  its definition stays syntactic: `normalForm_equiv` alone relates the reducts of one derivation
  only, not those of the cut-forms of equivalent operands.
- On cut-forms, P3's `normalForm_equiv` follows from S = C and the kernel
  (`normalForm_equiv_cutForm`). In general, `normalForm_equiv` (`NormalFormEquivStmt`) makes the
  class of the cut-free reducts of any derivation well defined (`FusionClosure.normalClass_eq`).

**The static bijection** (`derivToNetS`, `[d] ↦ [d.net]`): well defined and injective by A2's
kernel, onto by sequentialisation, as in B3's `GDeriv.net_correspondence_static`. It carries
`compDS` to `compP` (`derivToNetS_compDS`, S = C), `actD` to `actP` (`derivToNetS_actD`, an
exchange word relocates the blocks) and `identD` to `identP` (literally). So it is an isomorphism
of the operations (`derivIsoS : StarIsoUnits …`), with no `hMGU`, and the laws transfer to the
derivations with composition by cut elimination (`derivArrowsS_rightStarUnits`).

**Independence** (checked on the constant closures). The definitions `GNet.fuse`, `compP`,
`actP`, `identP` and `NetP` use no execution, no `hMGU`, no `compN` or `compD`, no cut reduction
and no sequentialisation. `compDS` uses cut reduction (`GDeriv.Steps`, weak normalisation) and no
fusion and no execution. Only the closure theorems (`fuseClosed`, `actClosed`), the static
bijection's inverse and the statements about `compDS` go through sequentialisation or S = C.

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

/-- Resolve the conditions of `if`s by `omega`. -/
local macro "ite_omega" : tactic =>
  `(tactic| simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, true_or,
    or_true, false_or, or_false])

/-- Close an equation of addresses with one route by `omega` on the roots. -/
local macro "pair_omega" : tactic =>
  `(tactic| (simp only [Option.getD_some, Prod.mk.injEq, and_true, List.length_range', Nat.one_mul,
    List.length_append, List.length_cons, List.length_nil]; try omega))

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

/-! ## The blocks of composites and relocations -/

section Blocks

/-- **The blocks of the static fusion of two G-nets present the static composite of their blocks**
(F0′). -/
theorem blk_fuse (hC : FuseClosed) (hF : FusionLaws) {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (N₂ : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0))
    (N₁ : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) :
    BlocksPresEquiv ((GNet.fuse hC N₂ N₁).cells.map toBlock)
      (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ (N₂.cells.map toBlock) (N₁.cells.map toBlock)) :=
  hF.decode _ _ (pe_symm (cells_presents (GNet.fuse hC N₂ N₁)))

/-- **The blocks of a relocated G-net present its relocated blocks** (F0′). -/
theorem blk_act (hA : ActClosed) (hF : FusionLaws) {Γ Γ' : List Formula} (σ : ListIso Γ Γ')
    (N : GNet (rootPlacement Γ 0)) :
    BlocksPresEquiv ((GNet.act hA σ N).cells.map toBlock)
      ((N.cells.map toBlock).map (Block.move (permAddr σ.pos))) :=
  hF.decode _ _ (pe_symm (cells_presents (GNet.act hA σ N)))

/-- **An equality of lists relocates nothing.** -/
theorem blk_act_ofEq (hA : ActClosed) (hF : FusionLaws) {Γ Γ' : List Formula} (h : Γ = Γ')
    (N : GNet (rootPlacement Γ 0)) :
    BlocksPresEquiv ((GNet.act hA (ListIso.ofEq h) N).cells.map toBlock) (N.cells.map toBlock) := by
  have e := blk_act hA hF (ListIso.ofEq h) N
  rwa [show permAddr (ListIso.ofEq h).pos = fun v => v from funext (permAddr_ofEq h),
    map_move_id] at e

/-- **Two G-nets whose blocks present each other present each other** (F0). -/
theorem stars_of_blk (hF : FusionLaws) {Γ : List Formula} {N N' : GNet (rootPlacement Γ 0)}
    (h : BlocksPresEquiv (N.cells.map toBlock) (N'.cells.map toBlock)) :
    N.stars.PresentationEquivalent N'.stars :=
  pe_trans (cells_presents N) (pe_trans (hF.bridge _ _ h) (pe_symm (cells_presents N')))

end Blocks

/-! ## The laws of `NetP`: the action -/

section ActLaws

variable (hA : ActClosed) (hF : FusionLaws)

/-- **The identity permutation acts trivially.** -/
theorem actP_refl {Γ : List Formula} (x : NetP Γ) : actP hA hF (ListIso.refl Γ) x = x := by
  induction x using NetP.ind with | h N => ?_
  refine NetP.mk_eq_iff.2 (pe_trans ?_ (pe_symm (cells_presents N)))
  show (blockNet ((N.cells.map toBlock).map
    (Block.move (permAddr (Γ.zipIdx))))).PresentationEquivalent _
  rw [show permAddr Γ.zipIdx = fun v => v from funext (permAddr_zipIdx Γ), map_move_id]
  exact pe_refl _

/-- **The action is functorial.** -/
theorem actP_trans {Γ Γ' Γ'' : List Formula} (σ : ListIso Γ Γ') (τ : ListIso Γ' Γ'')
    (x : NetP Γ) : actP hA hF (σ.trans τ) x = actP hA hF τ (actP hA hF σ x) := by
  induction x using NetP.ind with | h N => ?_
  refine NetP.mk_eq_iff.2 (hF.bridge _ _ ?_)
  show BlocksPresEquiv ((N.cells.map toBlock).map (Block.move (permAddr (σ.trans τ).pos)))
    (((GNet.act hA σ N).cells.map toBlock).map (Block.move (permAddr τ.pos)))
  refine hF.presEquiv_symm _ _ (hF.presEquiv_trans _ _ _ (bpe_map_move _ (blk_act hA hF σ N)) ?_)
  rw [map_move_map_move]
  refine bpe_of_eq ?_
  congr 2
  funext v
  exact (permAddr_trans σ τ v).symm

end ActLaws

namespace FusionClosure

/-! ## Tools: blocks, wires and the definition of fusion -/

section FusionTools

theorem blocksHold_map_move {f : SequentVertex → SequentVertex} {bs : List Block}
    {u : SequentVertex} :
    BlocksHold (bs.map (Block.move f)) u ↔ ∃ v, BlocksHold bs v ∧ f v = u := by
  constructor
  · rintro ⟨b, hb, c, hc, rfl⟩
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    exact ⟨c₀.2.1, ⟨b₀, hb₀, c₀, hc₀, rfl⟩, rfl⟩
  · rintro ⟨v, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨Block.move f b, List.mem_map_of_mem hb, (c.1, f c.2.1, c.2.2), List.mem_map_of_mem hc,
      rfl⟩

theorem blocksHold_append {bs bs' : List Block} {u : SequentVertex} :
    BlocksHold (bs ++ bs') u ↔ BlocksHold bs u ∨ BlocksHold bs' u := by
  constructor
  · rintro ⟨b, hb, h⟩
    rcases List.mem_append.1 hb with hb | hb
    · exact .inl ⟨b, hb, h⟩
    · exact .inr ⟨b, hb, h⟩
  · rintro (⟨b, hb, h⟩ | ⟨b, hb, h⟩)
    · exact ⟨b, List.mem_append_left _ hb, h⟩
    · exact ⟨b, List.mem_append_right _ hb, h⟩

theorem map_move_congr {bs : List Block} {f g : SequentVertex → SequentVertex}
    (h : ∀ u, BlocksHold bs u → f u = g u) : bs.map (Block.move f) = bs.map (Block.move g) := by
  refine List.map_congr_left fun b hb => List.map_congr_left fun c hc => ?_
  rw [h c.2.1 ⟨b, hb, c, hc, rfl⟩]

/-- **The entries of a fusion are entries of its blocks, off the wire ends.** -/
theorem isFusion_hold {W : List Wire} {bs out : List Block} (h : IsFusion W bs out)
    {u : SequentVertex} (hu : BlocksHold out u) : BlocksHold bs u ∧ ¬ AtEnd W u := by
  obtain ⟨f, ν, -, -, -, -, hout⟩ := h
  obtain ⟨b, hb, c, hc, rfl⟩ := hu
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have hc' := (hout i hi).subset hc
  simp only [compEntries, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map] at hc'
  obtain ⟨k, ⟨hk, -⟩, c₀, ⟨hc₀, hn⟩, rfl⟩ := hc'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hc₀
  refine ⟨⟨bs[k], List.getElem_mem hk, c₀, hc₀, rfl⟩, ?_⟩
  simpa using hn

/-- **A fusion depends on its wires only through their membership.** -/
theorem isFusion_congr_wires {W W' : List Wire} (hW : ∀ w, w ∈ W ↔ w ∈ W') (bs out : List Block) :
    IsFusion W bs out ↔ IsFusion W' bs out := by
  have hA : ∀ u, AtEnd W u ↔ AtEnd W' u := fun u => by
    simp only [AtEnd]
    exact ⟨fun ⟨w, hw, h⟩ => ⟨w, (hW w).1 hw, h⟩, fun ⟨w, hw, h⟩ => ⟨w, (hW w).2 hw, h⟩⟩
  have hL : WireLink bs W = WireLink bs W' := by
    funext a c
    apply propext
    simp only [WireLink]
    exact ⟨fun ⟨w, hw, h⟩ => ⟨w, (hW w).1 hw, h⟩, fun ⟨w, hw, h⟩ => ⟨w, (hW w).2 hw, h⟩⟩
  have hJ : BlockJoin bs W = BlockJoin bs W' := by
    simp only [BlockJoin, hL]
  have hC : compEntries bs W = compEntries bs W' := by
    funext f ν i
    simp only [compEntries]
    refine flatMap_congr_mem fun k _ => ?_
    congr 1
    refine List.filter_congr fun c _ => ?_
    simp only [Bool.not_eq_eq_eq_not, Bool.not_not, decide_eq_decide]
    exact hA _
  simp only [IsFusion, hJ, hL, hC]

theorem eqvGen'_lift {α : Type} {r r' : α → α → Prop} (h : ∀ a b, r a b → EqvGen' r' a b)
    {a b : α} : EqvGen' r a b → EqvGen' r' a b
  | .rel hab => h _ _ hab
  | .refl a => .refl a
  | .symm hab => .symm (eqvGen'_lift h hab)
  | .trans hab hbc => .trans (eqvGen'_lift h hab) (eqvGen'_lift h hbc)

theorem eqvGen'_flip {α : Type} {r r' : α → α → Prop} (h : ∀ a b, r a b ↔ r' b a) :
    EqvGen' r = EqvGen' r' := by
  funext a b
  apply propext
  exact ⟨eqvGen'_lift fun x y hxy => .symm (.rel ((h x y).1 hxy)),
    eqvGen'_lift fun x y hxy => .symm (.rel ((h y x).2 hxy))⟩

/-- **A fusion does not depend on the orientation of its wires.** -/
theorem isFusion_swap {W : List Wire} {bs out : List Block} :
    IsFusion (W.map Prod.swap) bs out ↔ IsFusion W bs out := by
  have hA : ∀ u, AtEnd (W.map Prod.swap) u ↔ AtEnd W u := fun u => by
    simp only [AtEnd, List.mem_map]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
      exact ⟨w, hw, h.symm⟩
    · rintro ⟨w, hw, h⟩
      exact ⟨_, ⟨w, hw, rfl⟩, h.symm⟩
  have hL : ∀ a c, WireLink bs (W.map Prod.swap) a c ↔ WireLink bs W c a := fun a c => by
    simp only [WireLink, List.mem_map]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, b₁, b₂, h₁, h₂, e₁, e₂⟩
      exact ⟨w, hw, b₂, b₁, h₂, h₁, e₂, e₁⟩
    · rintro ⟨w, hw, b₁, b₂, h₁, h₂, e₁, e₂⟩
      exact ⟨_, ⟨w, hw, rfl⟩, b₂, b₁, h₂, h₁, e₂, e₁⟩
  have hE : EqvGen' (WireLink bs (W.map Prod.swap)) = EqvGen' (WireLink bs W) := eqvGen'_flip hL
  have hJ : BlockJoin bs (W.map Prod.swap) = BlockJoin bs W := by
    unfold BlockJoin
    exact eqvGen'_flip fun k k' => ⟨fun ⟨z, z', h⟩ => ⟨z', z, (hL _ _).1 h⟩,
      fun ⟨z, z', h⟩ => ⟨z', z, (hL _ _).2 h⟩⟩
  have hC : compEntries bs (W.map Prod.swap) = compEntries bs W := by
    funext f ν i
    simp only [compEntries]
    refine flatMap_congr_mem fun k _ => ?_
    congr 1
    refine List.filter_congr fun c _ => ?_
    simp only [Bool.not_eq_eq_eq_not, Bool.not_not, decide_eq_decide]
    exact hA _
  simp only [IsFusion, hJ, hE, hC]

theorem atEnd_cutWires {A : Formula} {w v u : SequentVertex} :
    AtEnd (cutWires A w v) u ↔ ∃ π ∈ A.leafRoutes, u = (w.1, w.2 ++ π) ∨ u = (v.1, v.2 ++ π) := by
  simp only [AtEnd, cutWires, List.mem_map]
  constructor
  · rintro ⟨_, ⟨π, hπ, rfl⟩, h⟩
    exact ⟨π, hπ, h.imp Eq.symm Eq.symm⟩
  · rintro ⟨π, hπ, h⟩
    exact ⟨_, ⟨π, hπ, rfl⟩, h.imp Eq.symm Eq.symm⟩

theorem atEnd_cutWires_root {A : Formula} {X Y : Nat} {u : SequentVertex}
    (h : AtEnd (cutWires A (X, []) (Y, [])) u) : u.1 = X ∨ u.1 = Y := by
  obtain ⟨π, -, h | h⟩ := atEnd_cutWires.1 h <;> subst h
  · exact .inl rfl
  · exact .inr rfl

/-- **The wires of a cut, relocated root by root.** -/
theorem cutWires_map {A : Formula} {w v w' v' : SequentVertex} {σ : SequentVertex → SequentVertex}
    (hw : ∀ π, σ (w.1, w.2 ++ π) = (w'.1, w'.2 ++ π))
    (hv : ∀ π, σ (v.1, v.2 ++ π) = (v'.1, v'.2 ++ π)) :
    (cutWires A w v).map (Prod.map σ σ) = cutWires A w' v' := by
  simp only [cutWires, List.map_map]
  refine List.map_congr_left fun π _ => ?_
  simp only [Function.comp_apply, Prod.map_apply, hw, hv]

theorem cutWires_dual (A : Formula) (w v : SequentVertex) :
    cutWires A.dual w v = cutWires A w v := by
  simp only [cutWires, Formula.leafRoutes_dual]

theorem cutWires_swap (A : Formula) (w v : SequentVertex) :
    (cutWires A w v).map Prod.swap = cutWires A v w := by
  simp only [cutWires, List.map_map]
  rfl

theorem nodup_ends {w v : SequentVertex} (h : w.1 ≠ v.1) :
    ∀ {R : List (List Branch)}, R.Nodup →
      (R.flatMap fun π => [((w.1, w.2 ++ π) : SequentVertex), (v.1, v.2 ++ π)]).Nodup
  | [], _ => List.nodup_nil
  | π :: R, hR => by
      rw [List.nodup_cons] at hR
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, nodup_ends h hR.2, ?_⟩
      · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true]
        intro e
        exact h (Prod.mk.inj e).1
      · intro a ha b hb
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha hb
        obtain ⟨π', hπ', hb⟩ := hb
        have hne : π ≠ π' := fun e => hR.1 (e ▸ hπ')
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> intro e <;>
          simp only [Prod.mk.injEq, List.append_cancel_left_eq] at e
        · exact hne e.2
        · exact h e.1
        · exact h e.1.symm
        · exact hne e.2

theorem endsNodup_cutWires (A : Formula) {w v : SequentVertex} (h : w.1 ≠ v.1) :
    EndsNodup (cutWires A w v) := by
  unfold EndsNodup cutWires
  rw [List.flatMap_map]
  exact nodup_ends h (Formula.leafRoutes_nodup A)

/-- **The ends of two cuts at four distinct roots are distinct.** -/
theorem endsNodup_cutWires_append (A B : Formula) {X₀ X₁ Y₀ Y₁ : Nat} (hX : X₀ ≠ X₁)
    (hY : Y₀ ≠ Y₁) (h₀₀ : X₀ ≠ Y₀) (h₀₁ : X₀ ≠ Y₁) (h₁₀ : X₁ ≠ Y₀) (h₁₁ : X₁ ≠ Y₁) :
    EndsNodup (cutWires A (X₀, []) (X₁, []) ++ cutWires B (Y₀, []) (Y₁, [])) := by
  unfold EndsNodup
  rw [List.flatMap_append, List.nodup_append]
  refine ⟨endsNodup_cutWires A hX, endsNodup_cutWires B hY, ?_⟩
  intro a ha b hb e
  subst e
  simp only [cutWires, List.flatMap_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at ha hb
  obtain ⟨π, -, ha⟩ := ha
  obtain ⟨π', -, hb⟩ := hb
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha] at hb <;>
    simp only [Prod.mk.injEq] at hb <;> omega

end FusionTools

/-! ## Root maps in closed form -/

section ClosedForms

theorem permAddr_eq (Q : List (Formula × Nat)) (v : SequentVertex) :
    permAddr Q v = (((Q.map Prod.snd)[v.1]?).getD v.1, v.2) := by
  simp only [permAddr, List.getElem?_map]

/-- **The naming of the left operand of a cut**: root `j` stays before `k`, goes to `c` at `k`,
and to `j - 1` after `k`, below `n`. -/
def cutLeft (k n c : Nat) (v : SequentVertex) : SequentVertex :=
  (if v.1 < k then v.1 else if v.1 = k then c else if v.1 < n then v.1 - 1 else v.1, v.2)

/-- **The naming of the right operand of a cut**: root `j` goes to `o + j` before `l`, to `c + 1`
at `l`, and to `o + j - 1` after `l`, below `n`. -/
def cutRight (o l n c : Nat) (v : SequentVertex) : SequentVertex :=
  (if v.1 < l then o + v.1 else if v.1 = l then c + 1 else if v.1 < n then o + v.1 - 1 else v.1,
    v.2)

theorem permAddr_leftNames (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) (v : SequentVertex) :
    permAddr (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) v =
      cutLeft Δ₁.length (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v := by
  obtain ⟨j, π⟩ := v
  rw [permAddr_eq]
  simp only [leftNames, List.map_append, List.map_cons, map_snd_zipIdx, cutLeft]
  by_cases h₁ : j < Δ₁.length
  · rw [List.getElem?_append_left (by simpa using h₁), List.getElem?_range' h₁]
    ite_omega
    pair_omega
  by_cases h₂ : j = Δ₁.length
  · rw [List.getElem?_append_right (by simp; omega),
      show j - (List.range' 0 Δ₁.length).length = 0 by simp; omega, List.getElem?_cons_zero]
    ite_omega
    pair_omega
  by_cases h₃ : j < Δ₁.length + 1 + Δ₂.length
  · rw [List.getElem?_append_right (by simp; omega)]
    obtain ⟨i, rfl⟩ : ∃ i, j = Δ₁.length + 1 + i := ⟨j - (Δ₁.length + 1), by omega⟩
    rw [show Δ₁.length + 1 + i - (List.range' 0 Δ₁.length).length = i + 1 by simp; omega,
      List.getElem?_cons_succ, List.getElem?_range' (by omega)]
    ite_omega
    pair_omega
  · rw [List.getElem?_eq_none (by simp; omega)]
    ite_omega
    rfl

theorem permAddr_rightNames (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) (v : SequentVertex) :
    permAddr (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) v =
      cutRight (Δ₁.length + Δ₂.length) Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length)
        (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v := by
  obtain ⟨j, π⟩ := v
  rw [permAddr_eq]
  simp only [rightNames, List.map_append, List.map_cons, map_snd_zipIdx, cutRight]
  by_cases h₁ : j < Ψ₁.length
  · rw [List.getElem?_append_left (by simpa using h₁), List.getElem?_range' h₁]
    ite_omega
    pair_omega
  by_cases h₂ : j = Ψ₁.length
  · rw [List.getElem?_append_right (by simp; omega),
      show j - (List.range' (Δ₁.length + Δ₂.length) Ψ₁.length).length = 0 by simp; omega,
      List.getElem?_cons_zero]
    ite_omega
    pair_omega
  by_cases h₃ : j < Ψ₁.length + 1 + Ψ₂.length
  · rw [List.getElem?_append_right (by simp; omega)]
    obtain ⟨i, rfl⟩ : ∃ i, j = Ψ₁.length + 1 + i := ⟨j - (Ψ₁.length + 1), by omega⟩
    rw [show Ψ₁.length + 1 + i - (List.range' (Δ₁.length + Δ₂.length) Ψ₁.length).length = i + 1 by
        simp; omega,
      List.getElem?_cons_succ, List.getElem?_range' (by omega)]
    ite_omega
    pair_omega
  · rw [List.getElem?_eq_none (by simp; omega)]
    ite_omega
    rfl

/-- **A relocation, with a cut's interface `c`, `c + 1` sent to the roots `X₀`, `X₁`.** -/
def fresh (ρ : SequentVertex → SequentVertex) (c X₀ X₁ : Nat) (u : SequentVertex) : SequentVertex :=
  if u.1 < c then ρ u else if u.1 = c then (X₀, u.2) else (X₁, u.2)

variable {j : Nat} {π : List Branch}

theorem cutLeft_lt {k n c : Nat} (h : j < k) : cutLeft k n c (j, π) = (j, π) := by
  simp only [cutLeft]; ite_omega
theorem cutLeft_at {k n c : Nat} (h : j = k) : cutLeft k n c (j, π) = (c, π) := by
  simp only [cutLeft]; ite_omega
theorem cutLeft_gt {k n c : Nat} (h : k < j) (h' : j < n) : cutLeft k n c (j, π) = (j - 1, π) := by
  simp only [cutLeft]; ite_omega
theorem cutRight_lt {o l n c : Nat} (h : j < l) : cutRight o l n c (j, π) = (o + j, π) := by
  simp only [cutRight]; ite_omega
theorem cutRight_at {o l n c : Nat} (h : j = l) : cutRight o l n c (j, π) = (c + 1, π) := by
  simp only [cutRight]; ite_omega
theorem cutRight_gt {o l n c : Nat} (h : l < j) (h' : j < n) :
    cutRight o l n c (j, π) = (o + j - 1, π) := by
  simp only [cutRight]; ite_omega
theorem fresh_lt {ρ : SequentVertex → SequentVertex} {c X₀ X₁ : Nat} (h : j < c) :
    fresh ρ c X₀ X₁ (j, π) = ρ (j, π) := by
  simp only [fresh]; ite_omega
theorem fresh_at₀ {ρ : SequentVertex → SequentVertex} {c X₀ X₁ : Nat} (h : j = c) :
    fresh ρ c X₀ X₁ (j, π) = (X₀, π) := by
  simp only [fresh]; ite_omega
theorem fresh_at₁ {ρ : SequentVertex → SequentVertex} {c X₀ X₁ : Nat} (h : j = c + 1) :
    fresh ρ c X₀ X₁ (j, π) = (X₁, π) := by
  simp only [fresh]; ite_omega

theorem cutLeft_injBelow {k n c : Nat} (hn : n ≤ c + 1) {u v : SequentVertex} (hu : u.1 < n)
    (hv : v.1 < n) (h : cutLeft k n c u = cutLeft k n c v) : u = v := by
  obtain ⟨i, π⟩ := u
  obtain ⟨i', π'⟩ := v
  simp only at hu hv
  rcases (by omega : i < k ∨ i = k ∨ k < i) with hi | hi | hi <;>
    rcases (by omega : i' < k ∨ i' = k ∨ k < i') with hi' | hi' | hi' <;>
    simp (disch := omega) only [cutLeft_lt, cutLeft_at, cutLeft_gt, Prod.mk.injEq] at h <;>
    exact Prod.ext (by simp only; omega) h.2

theorem cutRight_injBelow {o l n c : Nat} (hc : o + n = c + 1) {u v : SequentVertex} (hu : u.1 < n)
    (hv : v.1 < n) (h : cutRight o l n c u = cutRight o l n c v) : u = v := by
  obtain ⟨i, π⟩ := u
  obtain ⟨i', π'⟩ := v
  simp only at hu hv
  rcases (by omega : i < l ∨ i = l ∨ l < i) with hi | hi | hi <;>
    rcases (by omega : i' < l ∨ i' = l ∨ l < i') with hi' | hi' | hi' <;>
    simp (disch := omega) only [cutRight_lt, cutRight_at, cutRight_gt, Prod.mk.injEq] at h <;>
    exact Prod.ext (by simp only; omega) h.2

/-- **`fresh` is injective below the interface**, when the relocation is, and avoids the new
roots. -/
theorem fresh_injBelow {ρ : SequentVertex → SequentVertex} {c X₀ X₁ : Nat}
    (hρ : ∀ u v, u.1 < c → v.1 < c → ρ u = ρ v → u = v) (hX : X₀ ≠ X₁)
    (havoid : ∀ u, u.1 < c → (ρ u).1 ≠ X₀ ∧ (ρ u).1 ≠ X₁) :
    ∀ u v, u.1 < c + 2 → v.1 < c + 2 → fresh ρ c X₀ X₁ u = fresh ρ c X₀ X₁ v → u = v := by
  rintro ⟨i, π⟩ ⟨i', π'⟩ hi hi' h
  simp only at hi hi'
  have a := havoid (i, π)
  have a' := havoid (i', π')
  simp only at a a'
  rcases (by omega : i < c ∨ i = c ∨ i = c + 1) with h₁ | h₁ | h₁ <;>
    rcases (by omega : i' < c ∨ i' = c ∨ i' = c + 1) with h₂ | h₂ | h₂ <;>
    simp (disch := omega) only [fresh_lt, fresh_at₀, fresh_at₁] at h
  · exact hρ _ _ h₁ h₂ h
  · exact absurd (congrArg Prod.fst h) (a h₁).1
  · exact absurd (congrArg Prod.fst h) (a h₁).2
  · exact absurd (congrArg Prod.fst h).symm (a' h₂).1
  · simp only [Prod.mk.injEq] at h
    rw [h₁, h₂, h.2]
  · simp only [Prod.mk.injEq] at h
    exact absurd h.1 hX
  · exact absurd (congrArg Prod.fst h).symm (a' h₂).2
  · simp only [Prod.mk.injEq] at h
    exact absurd h.1.symm hX
  · simp only [Prod.mk.injEq] at h
    rw [h₁, h₂, h.2]

/-- **The root map of a block exchange**: `X ++ P ++ Q ++ Y` to `X ++ Q ++ P ++ Y`, with `|X| = o`,
`|P| = m` and `|Q| = p`. -/
def blockRoot (o m p j : Nat) : Nat :=
  if j < o then j else if j < o + m then j + p else if j < o + m + p then j - m else j

theorem blockRoot_lt {o m p : Nat} (h : j < o) : blockRoot o m p j = j := by
  simp only [blockRoot]; ite_omega
theorem blockRoot_mid₁ {o m p : Nat} (h : o ≤ j) (h' : j < o + m) : blockRoot o m p j = j + p := by
  simp only [blockRoot]; ite_omega
theorem blockRoot_mid₂ {o m p : Nat} (h : o + m ≤ j) (h' : j < o + m + p) :
    blockRoot o m p j = j - m := by
  simp only [blockRoot]; ite_omega
theorem blockRoot_ge {o m p : Nat} (h : o + m + p ≤ j) : blockRoot o m p j = j := by
  simp only [blockRoot]; ite_omega

/-- **The root map of `ListIso.swap`.** -/
theorem permAddr_swap (P X Y R : List Formula) (v : SequentVertex) :
    permAddr (ListIso.swap P X Y R).pos v = (blockRoot P.length X.length Y.length v.1, v.2) := by
  obtain ⟨j, π⟩ := v
  rw [permAddr_eq]
  simp only [ListIso.swap, List.map_append, map_snd_zipIdx]
  congr 1
  simp only [blockRoot]
  by_cases h₁ : j < P.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left (by simp; omega), List.getElem?_range' h₁]
    ite_omega
    simp
  by_cases h₂ : j < P.length + X.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_range' (by simp; omega)]
    ite_omega
    simp only [List.length_range', Option.getD_some]
    omega
  by_cases h₃ : j < P.length + X.length + Y.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_range' (by simp; omega)]
    ite_omega
    simp only [List.length_append, List.length_range', Option.getD_some]
    omega
  by_cases h₄ : j < P.length + X.length + Y.length + R.length
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_range' (by simp; omega)]
    ite_omega
    simp only [List.length_append, List.length_range', Option.getD_some]
    omega
  · rw [List.getElem?_eq_none (by simp; omega)]
    ite_omega
    rfl

end ClosedForms

/-- Evaluate root maps region by region, the regions decided by `omega`, then compare. -/
local macro "addr" : tactic => `(tactic| ((try simp (disch := omega) only [cutLeft_lt, cutLeft_at,
  cutLeft_gt, cutRight_lt, cutRight_at, cutRight_gt, fresh_lt, fresh_at₀, fresh_at₁,
  blockRoot_lt, blockRoot_mid₁, blockRoot_mid₂, blockRoot_ge, ite_eq_left, ite_eq_right,
  ite_true, ite_false,
  Prod.mk.injEq, List.cons_append, List.nil_append, List.cons.injEq, and_true, true_and,
  reduceCtorEq, and_false, false_and, ne_eq, not_false_eq_true, not_true_eq_false,
  false_implies]) <;> (try omega)))

/-! ## Leaves -/

section Leaves

/-- **A leaf of a list of formulas**: a root of the list, at a leaf route of its formula. -/
def IsLeaf (Γ : List Formula) (u : SequentVertex) : Prop :=
  ∃ A, Γ[u.1]? = some A ∧ u.2 ∈ A.leafRoutes

/-- **Every address held by the blocks is a leaf of `Γ`.** -/
def HoldsLeaves (Γ : List Formula) (bs : List Block) : Prop :=
  ∀ u, BlocksHold bs u → IsLeaf Γ u

theorem IsLeaf.lt {Γ : List Formula} {u : SequentVertex} (h : IsLeaf Γ u) : u.1 < Γ.length := by
  obtain ⟨A, hA, -⟩ := h
  exact (List.getElem?_eq_some_iff.1 hA).1

theorem HoldsLeaves.lt {Γ : List Formula} {bs : List Block} (h : HoldsLeaves Γ bs)
    {u : SequentVertex} (hu : BlocksHold bs u) : u.1 < Γ.length :=
  (h u hu).lt

theorem HoldsLeaves.congr {Γ Γ' : List Formula} (e : Γ = Γ') {bs : List Block}
    (h : HoldsLeaves Γ bs) : HoldsLeaves Γ' bs :=
  e ▸ h

theorem mem_leafRoutes_tensor {a b : Formula} {π : List Branch} :
    π ∈ (Formula.tensor a b).leafRoutes ↔
      (∃ ρ ∈ a.leafRoutes, π = .left :: ρ) ∨ ∃ ρ ∈ b.leafRoutes, π = .right :: ρ := by
  simp only [Formula.leafRoutes, List.mem_append, List.mem_map]
  exact or_congr (exists_congr fun _ => and_congr_right' eq_comm)
    (exists_congr fun _ => and_congr_right' eq_comm)

theorem mem_leafRoutes_par {a b : Formula} {π : List Branch} :
    π ∈ (Formula.par a b).leafRoutes ↔
      (∃ ρ ∈ a.leafRoutes, π = .left :: ρ) ∨ ∃ ρ ∈ b.leafRoutes, π = .right :: ρ := by
  simp only [Formula.leafRoutes, List.mem_append, List.mem_map]
  exact or_congr (exists_congr fun _ => and_congr_right' eq_comm)
    (exists_congr fun _ => and_congr_right' eq_comm)

/-- **A literal of a formula is at one of its leaf routes.** -/
theorem literalAt_route : ∀ {C : Formula} {w : SequentVertex} {ℓ : StableSite} {L : Formula}
    {v : SequentVertex}, LiteralAt C w ℓ L v → ∃ π ∈ C.leafRoutes, v = (w.1, w.2 ++ π)
  | .atom _, w, _, _, _, ⟨_, hv, _⟩ => ⟨[], by simp [Formula.leafRoutes], by rw [hv]; simp⟩
  | .negAtom _, w, _, _, _, ⟨_, hv, _⟩ => ⟨[], by simp [Formula.leafRoutes], by rw [hv]; simp⟩
  | .tensor _ _, w, _, _, _, h => by
      rcases h with h | h
      · obtain ⟨π, hπ, e⟩ := literalAt_route h
        exact ⟨.left :: π, mem_leafRoutes_tensor.2 (.inl ⟨π, hπ, rfl⟩), by rw [e]; simp [child]⟩
      · obtain ⟨π, hπ, e⟩ := literalAt_route h
        exact ⟨.right :: π, mem_leafRoutes_tensor.2 (.inr ⟨π, hπ, rfl⟩), by rw [e]; simp [child]⟩
  | .par _ _, w, _, _, _, h => by
      rcases h with h | h
      · obtain ⟨π, hπ, e⟩ := literalAt_route h
        exact ⟨.left :: π, mem_leafRoutes_par.2 (.inl ⟨π, hπ, rfl⟩), by rw [e]; simp [child]⟩
      · obtain ⟨π, hπ, e⟩ := literalAt_route h
        exact ⟨.right :: π, mem_leafRoutes_par.2 (.inr ⟨π, hπ, rfl⟩), by rw [e]; simp [child]⟩

theorem mem_rootPlacement : ∀ {Γ : List Formula} {k : Nat} {C : Formula} {w : SequentVertex},
    (C, w) ∈ rootPlacement Γ k → ∃ j, Γ[j]? = some C ∧ w = (k + j, [])
  | [], _, _, _, h => by cases h
  | A :: Γ, k, C, w, h => by
      rcases List.mem_cons.1 h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨0, rfl, by simp⟩
      · obtain ⟨j, hj, rfl⟩ := mem_rootPlacement h
        exact ⟨j + 1, hj, by simp; omega⟩

/-- **The blocks of the cells of a G-net hold leaves of the roots.** -/
theorem holdsLeaves_cells {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) :
    HoldsLeaves Γ (N.cells.map toBlock) := by
  have hcov : CellNets.Covers (Γ.zip (CellNets.rootAddrs 0 Γ.length)) N.cells :=
    ⟨N.toCNet.length_eq, N.toCNet.cover⟩
  rintro u ⟨b, hb, e, he, rfl⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  obtain ⟨⟨C, w⟩, hCw, v, hlit⟩ := placedLiteral_of_covers hcov hc hx
  obtain ⟨π, hπ, hv⟩ := literalAt_route hlit
  have ha := ProbeFormulaAssociativity.eq_address_of_literalAt hlit
  obtain ⟨j, hj, rfl⟩ := mem_rootPlacement hCw
  cases ha
  show IsLeaf Γ x.2.toVertex
  rw [hv]
  exact ⟨C, by simpa using hj, by simpa using hπ⟩

end Leaves

/-- Resolve indices into appended lists, the cases decided by `omega`. -/
local macro "idx" : tactic => `(tactic| (simp (disch := omega) only [List.getElem?_append,
  List.length_append, List.length_cons, List.length_nil, List.getElem?_cons, ite_eq_left,
  ite_eq_right] <;> (try (congr 1; omega))))

/-! ## The static composite as a fusion, its interface moved -/

section CutFusion

variable (hF : FusionLaws)
include hF

omit hF in
/-- **The inputs of a static composite hold roots below the cut index, or its interface.** -/
theorem fuseCut_inputs {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {F G : List Block}
    (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F) (hGl : HoldsLeaves (Ψ₁ ++ A.dual :: Ψ₂) G)
    {u : SequentVertex}
    (hu : BlocksHold (F.map (Block.move (cutLeft Δ₁.length (Δ₁.length + 1 + Δ₂.length)
        (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂))) ++
      G.map (Block.move (cutRight (Δ₁.length + Δ₂.length) Ψ₁.length
        (Ψ₁.length + 1 + Ψ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂)))) u) :
    u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ ∨
      AtEnd (cutWires A (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, [])) u := by
  rcases blocksHold_append.1 hu with h | h
  · obtain ⟨⟨j, π⟩, hv, rfl⟩ := blocksHold_map_move.1 h
    obtain ⟨X, hX, hπ⟩ := hFl _ hv
    have hj : j < Δ₁.length + 1 + Δ₂.length := by
      have := (List.getElem?_eq_some_iff.1 hX).1
      simp only [List.length_append, List.length_cons] at this
      omega
    simp only at hX hπ
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h₁ | h₁ | h₁
    · rw [cutLeft_lt h₁]
      exact .inl (by simp only [cutIdx]; omega)
    · subst h₁
      have hA : X = A := by
        have e : (Δ₁ ++ A :: Δ₂)[Δ₁.length]? = some A := by idx
        rw [e] at hX
        exact (Option.some.inj hX).symm
      subst hA
      rw [cutLeft_at rfl]
      exact .inr (atEnd_cutWires.2 ⟨π, hπ, .inl (by simp)⟩)
    · rw [cutLeft_gt h₁ hj]
      exact .inl (by simp only [cutIdx]; omega)
  · obtain ⟨⟨j, π⟩, hv, rfl⟩ := blocksHold_map_move.1 h
    obtain ⟨X, hX, hπ⟩ := hGl _ hv
    have hj : j < Ψ₁.length + 1 + Ψ₂.length := by
      have := (List.getElem?_eq_some_iff.1 hX).1
      simp only [List.length_append, List.length_cons] at this
      omega
    simp only at hX hπ
    rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨ Ψ₁.length < j) with h₁ | h₁ | h₁
    · rw [cutRight_lt h₁]
      exact .inl (by simp only [cutIdx]; omega)
    · subst h₁
      have hA : X = A.dual := by
        have e : (Ψ₁ ++ A.dual :: Ψ₂)[Ψ₁.length]? = some A.dual := by idx
        rw [e] at hX
        exact (Option.some.inj hX).symm
      subst hA
      rw [Formula.leafRoutes_dual] at hπ
      rw [cutRight_at rfl]
      exact .inr (atEnd_cutWires.2 ⟨π, hπ, .inr (by simp)⟩)
    · rw [cutRight_gt h₁ hj]
      exact .inl (by simp only [cutIdx]; omega)

/-- **The static composite, with its interface sent to the roots `X₀`, `X₁` and its other roots
moved by `ρ`** (F3, through `fresh`): the inputs, moved, fuse into the composite moved by `ρ`. -/
theorem isFusion_fuseCut {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {F G : List Block}
    (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F) (hGl : HoldsLeaves (Ψ₁ ++ A.dual :: Ψ₂) G)
    {ρ : SequentVertex → SequentVertex} {X₀ X₁ : Nat}
    (hinj : ∀ u v, u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ → v.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ → ρ u = ρ v → u = v)
    (hX : X₀ ≠ X₁) (havoid : ∀ u, u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ → (ρ u).1 ≠ X₀ ∧ (ρ u).1 ≠ X₁) :
    IsFusion (cutWires A (X₀, []) (X₁, []))
      (F.map (Block.move fun u => fresh ρ (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
          (cutLeft Δ₁.length (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) u)) ++
        G.map (Block.move fun u => fresh ρ (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
          (cutRight (Δ₁.length + Δ₂.length) Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length)
            (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) u)))
      ((fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ G F).map (Block.move ρ)) := by
  have hS := fuseBlocks_spec hF (cutWires A (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []))
    (F.map (Block.move (permAddr (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂))) ++
      G.map (Block.move (permAddr (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂))))
  change IsFusion _ _ (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ G F) at hS
  rw [show permAddr (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) = _ from funext (permAddr_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂),
    show permAddr (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) = _ from
      funext (permAddr_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂)] at hS
  have hrel : ∀ u, (BlocksHold (F.map (Block.move (cutLeft Δ₁.length
      (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂))) ++
      G.map (Block.move (cutRight (Δ₁.length + Δ₂.length) Ψ₁.length
        (Ψ₁.length + 1 + Ψ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂)))) u ∨
      AtEnd (cutWires A (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, [])) u) →
        u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 2 := by
    rintro u (hu | hu)
    · rcases fuseCut_inputs hFl hGl hu with h | h
      · omega
      · rcases atEnd_cutWires_root h with h | h <;> omega
    · rcases atEnd_cutWires_root hu with h | h <;> omega
  have hN := hF.natural _ _ _ (fresh ρ (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁)
    (fun u v hu hv e => fresh_injBelow hinj hX havoid u v (hrel u hu) (hrel v hv) e) hS
  rw [cutWires_map (w' := (X₀, [])) (v' := (X₁, []))
      (fun π => by simp only [List.nil_append]; exact fresh_at₀ rfl)
      (fun π => by simp only [List.nil_append]; exact fresh_at₁ rfl),
    List.map_append, map_move_map_move, map_move_map_move] at hN
  rwa [map_move_congr (bs := fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ G F) (g := ρ) fun u hu => by
    obtain ⟨hin, hne⟩ := isFusion_hold hS hu
    obtain ⟨j, π⟩ := u
    exact fresh_lt ((fuseCut_inputs hFl hGl hin).resolve_right hne)] at hN

/-- **The static composite holds leaves of its conclusion**: the interface's leaves are the wire
ends, which a fusion removes. -/
theorem holdsLeaves_fuseCut {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {F G : List Block}
    (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F) (hGl : HoldsLeaves (Ψ₁ ++ A.dual :: Ψ₂) G) :
    HoldsLeaves (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ G F) := by
  intro u hu
  have hS := fuseBlocks_spec hF (cutWires A (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []))
    (F.map (Block.move (permAddr (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂))) ++
      G.map (Block.move (permAddr (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂))))
  change IsFusion _ _ (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ G F) at hS
  rw [show permAddr (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) = _ from funext (permAddr_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂),
    show permAddr (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) = _ from
      funext (permAddr_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂)] at hS
  obtain ⟨hin, hne⟩ := isFusion_hold hS hu
  rcases blocksHold_append.1 hin with h | h
  · obtain ⟨⟨j, π⟩, hv, rfl⟩ := blocksHold_map_move.1 h
    obtain ⟨X, hX, hπ⟩ := hFl _ hv
    have hj : j < Δ₁.length + 1 + Δ₂.length := by
      have := (List.getElem?_eq_some_iff.1 hX).1
      simp only [List.length_append, List.length_cons] at this
      omega
    simp only at hX hπ
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h₁ | h₁ | h₁
    · rw [cutLeft_lt h₁]
      exact ⟨X, by rw [← hX]; idx, hπ⟩
    · subst h₁
      have hA : X = A := by
        have e : (Δ₁ ++ A :: Δ₂)[Δ₁.length]? = some A := by idx
        rw [e] at hX
        exact (Option.some.inj hX).symm
      subst hA
      exact absurd (by rw [cutLeft_at rfl]; exact atEnd_cutWires.2 ⟨π, hπ, .inl (by simp)⟩) hne
    · rw [cutLeft_gt h₁ hj]
      exact ⟨X, by rw [← hX]; idx, hπ⟩
  · obtain ⟨⟨j, π⟩, hv, rfl⟩ := blocksHold_map_move.1 h
    obtain ⟨X, hX, hπ⟩ := hGl _ hv
    have hj : j < Ψ₁.length + 1 + Ψ₂.length := by
      have := (List.getElem?_eq_some_iff.1 hX).1
      simp only [List.length_append, List.length_cons] at this
      omega
    simp only at hX hπ
    rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨ Ψ₁.length < j) with h₁ | h₁ | h₁
    · rw [cutRight_lt h₁]
      exact ⟨X, by rw [← hX]; idx, hπ⟩
    · subst h₁
      have hA : X = A.dual := by
        have e : (Ψ₁ ++ A.dual :: Ψ₂)[Ψ₁.length]? = some A.dual := by idx
        rw [e] at hX
        exact (Option.some.inj hX).symm
      subst hA
      rw [Formula.leafRoutes_dual] at hπ
      exact absurd (by rw [cutRight_at rfl]; exact atEnd_cutWires.2 ⟨π, hπ, .inr (by simp)⟩) hne
    · rw [cutRight_gt h₁ hj]
      exact ⟨X, by rw [← hX]; idx, hπ⟩

/-- **Fusing in two stages** (F4, F1, F2): an inner fusion whose output enters an outer one, with
the outer's other blocks at no inner wire end, is one fusion along both wires. -/
theorem isFusion_nest {W₁ W₂ : List Wire} {bs₁ Z mid out : List Block}
    (h₁ : IsFusion W₁ bs₁ mid) (hZ : ∀ u, BlocksHold Z u → ¬ AtEnd W₁ u)
    (h₂ : IsFusion W₂ (Z ++ mid) out) (hnd : EndsNodup (W₁ ++ W₂)) :
    IsFusion (W₁ ++ W₂) (bs₁ ++ Z) out :=
  hF.append W₁ W₂ (bs₁ ++ Z) (mid ++ Z) out hnd
    (hF.inert W₁ bs₁ mid Z (fun b hb c hc => hZ _ ⟨b, hb, c, hc, rfl⟩) h₁)
    (hF.perm _ _ _ _ List.perm_append_comm h₂)

/-- **Fusing in two stages**, the inner output first in the outer input. -/
theorem isFusion_nest' {W₁ W₂ : List Wire} {bs₁ Z mid out : List Block}
    (h₁ : IsFusion W₁ bs₁ mid) (hZ : ∀ u, BlocksHold Z u → ¬ AtEnd W₁ u)
    (h₂ : IsFusion W₂ (mid ++ Z) out) (hnd : EndsNodup (W₁ ++ W₂)) :
    IsFusion (W₁ ++ W₂) (bs₁ ++ Z) out :=
  hF.append W₁ W₂ (bs₁ ++ Z) (mid ++ Z) out hnd
    (hF.inert W₁ bs₁ mid Z (fun b hb c hc => hZ _ ⟨b, hb, c, hc, rfl⟩) h₁) h₂

/-- **Two fusions of the same blocks along the same wires present each other** (F1, uniqueness). -/
theorem bpe_of_isFusion {W W' : List Wire} {bs bs' out out' : List Block}
    (h : IsFusion W bs out) (h' : IsFusion W' bs' out') (hW : ∀ w, w ∈ W ↔ w ∈ W')
    (hb : bs.Perm bs') : BlocksPresEquiv out out' :=
  hF.unique W' bs' out out' ((isFusion_congr_wires hW bs' out).1 (hF.perm W bs bs' out hb h)) h'

end CutFusion

/-! ## Equivariance (2.7), on blocks -/

section Equivariance

variable {A : Formula} {Δ₁ Δ₂ Δ₁' Δ₂' Ψ₁ Ψ₂ Ψ₁' Ψ₂' : List Formula}

theorem listIso_snd? {Γ Γ' : List Formula} (τ : ListIso Γ Γ') {j : Nat} (hj : j < Γ.length) :
    ∃ s, (τ.pos.map Prod.snd)[j]? = some s ∧ s < Γ'.length := by
  have hj' : j < τ.pos.length := by rw [τ.length_pos]; exact hj
  refine ⟨τ.pos[j].2, by simp [List.getElem?_eq_getElem hj'], τ.lt_of_mem (List.getElem_mem hj')⟩

theorem permAddr_of_snd? {Q : List (Formula × Nat)} {j s : Nat} {π : List Branch}
    (h : (Q.map Prod.snd)[j]? = some s) : permAddr Q (j, π) = (s, π) := by
  rw [permAddr_eq, h]
  rfl

/-- **A list isomorphism moves roots injectively, onto roots.** -/
theorem permAddr_listIso_lt {Γ Γ' : List Formula} (τ : ListIso Γ Γ') {u : SequentVertex}
    (hu : u.1 < Γ.length) : (permAddr τ.pos u).1 < Γ'.length := by
  obtain ⟨j, π⟩ := u
  obtain ⟨s, hs, hlt⟩ := listIso_snd? τ hu
  rw [permAddr_of_snd? hs]
  exact hlt

theorem permAddr_listIso_inj {Γ Γ' : List Formula} (τ : ListIso Γ Γ') {u v : SequentVertex}
    (hu : u.1 < Γ.length) (hv : v.1 < Γ.length) (h : permAddr τ.pos u = permAddr τ.pos v) :
    u = v := by
  obtain ⟨j, π⟩ := u
  obtain ⟨j', π'⟩ := v
  obtain ⟨s, hs, -⟩ := listIso_snd? τ hu
  obtain ⟨s', hs', -⟩ := listIso_snd? τ hv
  rw [permAddr_of_snd? hs, permAddr_of_snd? hs', Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hlen : j < (τ.pos.map Prod.snd).length := by
    rw [List.length_map, τ.length_pos]; exact hu
  rw [τ.nodup.eq_of_getElem?_eq hlen (hs.trans hs'.symm)]

theorem eraseIdx_snd? {l : List (Formula × Nat)} {k i : Nat} :
    ((l.eraseIdx k).map Prod.snd)[i]? = (l.map Prod.snd)[if i < k then i else i + 1]? := by
  rw [ListIso.map_eraseIdx Prod.snd l k, List.getElem?_eraseIdx]
  split <;> rfl

theorem permAddr_cutSum_left (σ : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁' ++ A :: Δ₂'))
    (ρ : ListIso (Ψ₁ ++ A.dual :: Ψ₂) (Ψ₁' ++ A.dual :: Ψ₂'))
    (hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length))
    (hρ : ρ.pos[Ψ₁.length]? = some (A.dual, Ψ₁'.length)) {i s : Nat} {π : List Branch}
    (hi : i < Δ₁.length + Δ₂.length)
    (hs : (σ.pos.map Prod.snd)[if i < Δ₁.length then i else i + 1]? = some s) :
    permAddr (ListIso.cutSum σ ρ hσ hρ).pos (i, π) = (ListIso.skipIdx Δ₁'.length s, π) := by
  have hlen : (σ.pos.eraseIdx Δ₁.length).length = Δ₁.length + Δ₂.length := by
    rw [List.length_eraseIdx, σ.length_pos]
    simp only [List.length_append, List.length_cons]
    split <;> omega
  rw [permAddr_eq]
  simp only [ListIso.cutSum, List.map_append, List.map_map]
  rw [List.getElem?_append_left (by simp only [List.length_map]; rw [hlen]; exact hi),
    List.getElem?_map]
  have e : (σ.pos.eraseIdx Δ₁.length)[i]?.map Prod.snd = some s := by
    rw [← List.getElem?_map, eraseIdx_snd?]
    exact hs
  obtain ⟨c, hc, hcs⟩ := Option.map_eq_some_iff.1 e
  rw [hc]
  simp only [Option.map_some, Option.getD_some, Function.comp_apply, Nat.zero_add, hcs]

theorem permAddr_cutSum_right (σ : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁' ++ A :: Δ₂'))
    (ρ : ListIso (Ψ₁ ++ A.dual :: Ψ₂) (Ψ₁' ++ A.dual :: Ψ₂'))
    (hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length))
    (hρ : ρ.pos[Ψ₁.length]? = some (A.dual, Ψ₁'.length)) {i s : Nat} {π : List Branch}
    (hs : (ρ.pos.map Prod.snd)[if i < Ψ₁.length then i else i + 1]? = some s) :
    permAddr (ListIso.cutSum σ ρ hσ hρ).pos (Δ₁.length + Δ₂.length + i, π) =
      (Δ₁'.length + Δ₂'.length + ListIso.skipIdx Ψ₁'.length s, π) := by
  have hlen : (σ.pos.eraseIdx Δ₁.length).length = Δ₁.length + Δ₂.length := by
    rw [List.length_eraseIdx, σ.length_pos]
    simp only [List.length_append, List.length_cons]
    split <;> omega
  have hlen' : (ρ.pos.eraseIdx Ψ₁.length).length = Ψ₁.length + Ψ₂.length := by
    rw [List.length_eraseIdx, ρ.length_pos]
    simp only [List.length_append, List.length_cons]
    split <;> omega
  rw [permAddr_eq]
  simp only [ListIso.cutSum, List.map_append, List.map_map]
  rw [List.getElem?_append_right (by simp only [List.length_map]; omega), List.getElem?_map]
  simp only [List.length_map, hlen, Nat.add_sub_cancel_left]
  have e : (ρ.pos.eraseIdx Ψ₁.length)[i]?.map Prod.snd = some s := by
    rw [← List.getElem?_map, eraseIdx_snd?]
    exact hs
  obtain ⟨c, hc, hcs⟩ := Option.map_eq_some_iff.1 e
  rw [hc]
  simp only [Option.map_some, Option.getD_some, Function.comp_apply, hcs]

/-- **The roots of `f`, renamed then named, are its roots named then renamed by equivariance's
permutation.** -/
theorem equivariance_left (σ : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁' ++ A :: Δ₂'))
    (ρ : ListIso (Ψ₁ ++ A.dual :: Ψ₂) (Ψ₁' ++ A.dual :: Ψ₂'))
    (hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length))
    (hρ : ρ.pos[Ψ₁.length]? = some (A.dual, Ψ₁'.length)) {u : SequentVertex}
    (hu : u.1 < Δ₁.length + 1 + Δ₂.length) :
    cutLeft Δ₁'.length (Δ₁'.length + 1 + Δ₂'.length) (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂')
        (permAddr σ.pos u) =
      fresh (permAddr (ListIso.cutSum σ ρ hσ hρ).pos) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂)
        (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1)
        (cutLeft Δ₁.length (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) u) := by
  have l₁ := σ.length_eq
  have l₂ := ρ.length_eq
  simp only [List.length_append, List.length_cons] at l₁ l₂
  obtain ⟨j, π⟩ := u
  simp only at hu
  obtain ⟨s, hs, hslt⟩ := listIso_snd? σ (j := j)
    (by simp only [List.length_append, List.length_cons]; omega)
  simp only [List.length_append, List.length_cons] at hslt
  rw [permAddr_of_snd? hs]
  have hσ' : (σ.pos.map Prod.snd)[Δ₁.length]? = some Δ₁'.length := by
    rw [List.getElem?_map, hσ]; rfl
  have hlen : j < (σ.pos.map Prod.snd).length := by
    rw [List.length_map, σ.length_pos]; simp only [List.length_append, List.length_cons]; omega
  by_cases hj : j = Δ₁.length
  · subst hj
    rw [hσ', Option.some.injEq] at hs
    subst hs
    rw [cutLeft_at rfl, cutLeft_at rfl, fresh_at₀ rfl]
    simp only [cutIdx, Prod.mk.injEq, and_true]
    omega
  · have hs' : s ≠ Δ₁'.length := by
      rintro rfl
      exact hj (σ.nodup.eq_of_getElem?_eq hlen (hs.trans hσ'.symm))
    rcases (by omega : j < Δ₁.length ∨ Δ₁.length < j) with h₁ | h₁
    · rw [cutLeft_lt h₁, fresh_lt (by simp only [cutIdx]; omega),
        permAddr_cutSum_left σ ρ hσ hρ (by omega) (by rw [ite_eq_left h₁]; exact hs)]
      simp only [ListIso.skipIdx]
      split
      · rw [cutLeft_lt ‹_›]
      · rw [cutLeft_gt (by omega) (by omega)]
    · rw [cutLeft_gt h₁ hu, fresh_lt (by simp only [cutIdx]; omega),
        permAddr_cutSum_left σ ρ hσ hρ (by omega)
          (by rw [ite_eq_right (by omega), show j - 1 + 1 = j by omega]; exact hs)]
      simp only [ListIso.skipIdx]
      split
      · rw [cutLeft_lt ‹_›]
      · rw [cutLeft_gt (by omega) (by omega)]

/-- **The same for the roots of `g`.** -/
theorem equivariance_right (σ : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁' ++ A :: Δ₂'))
    (ρ : ListIso (Ψ₁ ++ A.dual :: Ψ₂) (Ψ₁' ++ A.dual :: Ψ₂'))
    (hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length))
    (hρ : ρ.pos[Ψ₁.length]? = some (A.dual, Ψ₁'.length)) {u : SequentVertex}
    (hu : u.1 < Ψ₁.length + 1 + Ψ₂.length) :
    cutRight (Δ₁'.length + Δ₂'.length) Ψ₁'.length (Ψ₁'.length + 1 + Ψ₂'.length)
        (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂') (permAddr ρ.pos u) =
      fresh (permAddr (ListIso.cutSum σ ρ hσ hρ).pos) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂)
        (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1)
        (cutRight (Δ₁.length + Δ₂.length) Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length)
          (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) u) := by
  have l₁ := σ.length_eq
  have l₂ := ρ.length_eq
  simp only [List.length_append, List.length_cons] at l₁ l₂
  obtain ⟨j, π⟩ := u
  simp only at hu
  obtain ⟨s, hs, hslt⟩ := listIso_snd? ρ (j := j)
    (by simp only [List.length_append, List.length_cons]; omega)
  simp only [List.length_append, List.length_cons] at hslt
  rw [permAddr_of_snd? hs]
  have hρ' : (ρ.pos.map Prod.snd)[Ψ₁.length]? = some Ψ₁'.length := by
    rw [List.getElem?_map, hρ]; rfl
  have hlen : j < (ρ.pos.map Prod.snd).length := by
    rw [List.length_map, ρ.length_pos]; simp only [List.length_append, List.length_cons]; omega
  by_cases hj : j = Ψ₁.length
  · subst hj
    rw [hρ', Option.some.injEq] at hs
    subst hs
    rw [cutRight_at rfl, cutRight_at rfl, fresh_at₁ rfl]
    simp only [cutIdx, Prod.mk.injEq, and_true]
    omega
  · have hs' : s ≠ Ψ₁'.length := by
      rintro rfl
      exact hj (ρ.nodup.eq_of_getElem?_eq hlen (hs.trans hρ'.symm))
    rcases (by omega : j < Ψ₁.length ∨ Ψ₁.length < j) with h₁ | h₁
    · rw [cutRight_lt h₁, fresh_lt (by simp only [cutIdx]; omega),
        permAddr_cutSum_right σ ρ hσ hρ (by rw [ite_eq_left h₁]; exact hs)]
      simp only [ListIso.skipIdx]
      split
      · rw [cutRight_lt ‹_›]
      · rw [cutRight_gt (by omega) (by omega)]
        simp only [Prod.mk.injEq, and_true]
        omega
    · rw [cutRight_gt h₁ hu, fresh_lt (by simp only [cutIdx]; omega),
        show Δ₁.length + Δ₂.length + j - 1 = Δ₁.length + Δ₂.length + (j - 1) by omega,
        permAddr_cutSum_right σ ρ hσ hρ
          (by rw [ite_eq_right (by omega), show j - 1 + 1 = j by omega]; exact hs)]
      simp only [ListIso.skipIdx]
      split
      · rw [cutRight_lt ‹_›]
      · rw [cutRight_gt (by omega) (by omega)]
        simp only [Prod.mk.injEq, and_true]
        omega

variable (hF : FusionLaws)
include hF

/-- **Equivariance (2.7), on blocks**: composing the relocated operands is relocating the
composite by the induced permutation. Both sides fuse the same moved blocks along the same wires:
the right one by F3 with the permutation (`isFusion_fuseCut`), the left one by the definition. -/
theorem equivariance_blocks (σ : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁' ++ A :: Δ₂'))
    (ρ : ListIso (Ψ₁ ++ A.dual :: Ψ₂) (Ψ₁' ++ A.dual :: Ψ₂'))
    (hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length))
    (hρ : ρ.pos[Ψ₁.length]? = some (A.dual, Ψ₁'.length)) {F G : List Block}
    (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F) (hGl : HoldsLeaves (Ψ₁ ++ A.dual :: Ψ₂) G) :
    BlocksPresEquiv
      (fuseCut A Ψ₁' Ψ₂' Δ₁' Δ₂' (G.map (Block.move (permAddr ρ.pos)))
        (F.map (Block.move (permAddr σ.pos))))
      ((fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ G F).map (Block.move (permAddr (ListIso.cutSum σ ρ hσ hρ).pos))) := by
  have l₁ := σ.length_eq
  have l₂ := ρ.length_eq
  simp only [List.length_append, List.length_cons] at l₁ l₂
  have hc : cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂' = cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ := by simp only [cutIdx]; omega
  have hR := isFusion_fuseCut hF hFl hGl (ρ := permAddr (ListIso.cutSum σ ρ hσ hρ).pos)
    (X₀ := cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) (X₁ := cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1)
    (fun u v hu hv e => permAddr_listIso_inj _
      (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      (by simp only [cutIdx, List.length_append] at hv ⊢; omega) e)
    (by omega)
    (fun u hu => by
      have := permAddr_listIso_lt (ListIso.cutSum σ ρ hσ hρ)
        (u := u) (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      simp only [List.length_append, cutIdx] at this ⊢
      omega)
  have hL := fuseBlocks_spec hF (cutWires A (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂', [])
      (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂' + 1, []))
    ((F.map (Block.move (permAddr σ.pos))).map
        (Block.move (permAddr (leftNames A Ψ₁' Ψ₂' Δ₁' Δ₂'))) ++
      (G.map (Block.move (permAddr ρ.pos))).map
        (Block.move (permAddr (rightNames A Ψ₁' Ψ₂' Δ₁' Δ₂'))))
  change IsFusion _ _ (fuseCut A Ψ₁' Ψ₂' Δ₁' Δ₂' _ _) at hL
  refine bpe_of_isFusion hF hL hR (fun w => by rw [hc]) (List.Perm.of_eq ?_)
  rw [map_move_map_move, map_move_map_move]
  congr 1
  · refine map_move_congr fun u hu => ?_
    rw [permAddr_leftNames]
    exact equivariance_left σ ρ hσ hρ (by
      have := hFl.lt hu; simp only [List.length_append, List.length_cons] at this; omega)
  · refine map_move_congr fun u hu => ?_
    rw [permAddr_rightNames]
    exact equivariance_right σ ρ hσ hρ (by
      have := hGl.lt hu; simp only [List.length_append, List.length_cons] at this; omega)

end Equivariance

/-! ## The clause on composites, on blocks -/

section Composites

theorem permAddr_composites (Δ₁ Δ₂ Ψ₁ Ψ₂ : List Formula) :
    permAddr (ListIso.composites Δ₁ Δ₂ Ψ₁ Ψ₂).pos =
      fun v => (blockRoot 0 (Ψ₁.length + Ψ₂.length) (Δ₁.length + Δ₂.length) v.1, v.2) := by
  funext v
  have := permAddr_swap [] (Ψ₁ ++ Ψ₂) (Δ₁ ++ Δ₂) [] v
  simpa [ListIso.composites, ListIso.cast] using this

variable (hF : FusionLaws)
include hF

/-- **The clause on composites, on blocks**: the composite along `A`, and the composite along
`A^⊥` with the operands exchanged, then the entries of the operands exchanged, fuse the same
moved blocks along the same wires, up to orientation (`isFusion_swap`). -/
theorem composites_blocks {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} {F G : List Block}
    (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F) (hGl : HoldsLeaves (Ψ₁ ++ A.dual :: Ψ₂) G) :
    BlocksPresEquiv (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ G F)
      ((fuseCut A.dual Δ₁ Δ₂ Ψ₁ Ψ₂ F G).map
        (Block.move (permAddr (ListIso.composites Δ₁ Δ₂ Ψ₁ Ψ₂).pos))) := by
  have hL := isFusion_fuseCut hF hFl hGl (ρ := fun v => v)
    (X₀ := cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 2) (X₁ := cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 3) (fun _ _ _ _ e => e) (by omega)
    (fun u hu => ⟨by omega, by omega⟩)
  rw [map_move_id] at hL
  have hFl' : HoldsLeaves (Δ₁ ++ A.dual.dual :: Δ₂) F := by rw [Formula.dual_dual]; exact hFl
  have hR := isFusion_fuseCut hF (A := A.dual) (Ψ₁ := Δ₁) (Ψ₂ := Δ₂) (Δ₁ := Ψ₁) (Δ₂ := Ψ₂) hGl hFl'
    (ρ := permAddr (ListIso.composites Δ₁ Δ₂ Ψ₁ Ψ₂).pos)
    (X₀ := cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 3) (X₁ := cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 2)
    (fun u v hu hv e => permAddr_listIso_inj _
      (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      (by simp only [cutIdx, List.length_append] at hv ⊢; omega) e)
    (by omega)
    (fun u hu => by
      have := permAddr_listIso_lt (ListIso.composites Δ₁ Δ₂ Ψ₁ Ψ₂)
        (u := u) (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      simp only [List.length_append, cutIdx] at this ⊢
      omega)
  rw [cutWires_dual, ← cutWires_swap A (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 2, []), isFusion_swap] at hR
  refine bpe_of_isFusion hF hL hR (fun _ => Iff.rfl)
    ((List.Perm.of_eq ?_).trans List.perm_append_comm)
  rw [permAddr_composites]
  congr 1
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hFl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx]
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hGl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx]
    rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨ Ψ₁.length < j) with h | h | h <;> addr

end Composites

/-! ## Signs and coverage of the blocks of a G-net, and the identity's blocks -/

section Coverage

/-- **The literal of a formula at a route.** -/
def litAt : Formula → List Branch → Formula
  | .tensor a _, .left :: π => litAt a π
  | .tensor _ b, .right :: π => litAt b π
  | .par a _, .left :: π => litAt a π
  | .par _ b, .right :: π => litAt b π
  | C, _ => C

/-- **The literal at a leaf route is there.** -/
theorem literalAt_litAt : ∀ {C : Formula} {π : List Branch} (w : SequentVertex),
    π ∈ C.leafRoutes → LiteralAt C w (.address (w.1, w.2 ++ π)) (litAt C π) (w.1, w.2 ++ π)
  | .atom _, π, w, h => by
      simp only [Formula.leafRoutes, List.mem_singleton] at h
      subst h
      exact ⟨rfl, by simp, by simp⟩
  | .negAtom _, π, w, h => by
      simp only [Formula.leafRoutes, List.mem_singleton] at h
      subst h
      exact ⟨rfl, by simp, by simp⟩
  | .tensor a b, π, w, h => by
      rcases mem_leafRoutes_tensor.1 h with ⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩
      · have := literalAt_litAt (child w .left) hρ
        simp only [child, List.append_assoc, List.singleton_append] at this
        exact .inl this
      · have := literalAt_litAt (child w .right) hρ
        simp only [child, List.append_assoc, List.singleton_append] at this
        exact .inr this
  | .par a b, π, w, h => by
      rcases mem_leafRoutes_par.1 h with ⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩
      · have := literalAt_litAt (child w .left) hρ
        simp only [child, List.append_assoc, List.singleton_append] at this
        exact .inl this
      · have := literalAt_litAt (child w .right) hρ
        simp only [child, List.append_assoc, List.singleton_append] at this
        exact .inr this

/-- **Duality flips the sign of each literal.** -/
theorem literalSign_litAt_dual : ∀ {C : Formula} {π : List Branch}, π ∈ C.leafRoutes →
    literalSign (litAt C.dual π) = !literalSign (litAt C π)
  | .atom _, π, h => by
      simp only [Formula.leafRoutes, List.mem_singleton] at h
      subst h
      rfl
  | .negAtom _, π, h => by
      simp only [Formula.leafRoutes, List.mem_singleton] at h
      subst h
      rfl
  | .tensor a b, π, h => by
      rcases mem_leafRoutes_tensor.1 h with ⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩
      · exact literalSign_litAt_dual (C := a) hρ
      · exact literalSign_litAt_dual (C := b) hρ
  | .par a b, π, h => by
      rcases mem_leafRoutes_par.1 h with ⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩
      · exact literalSign_litAt_dual (C := a) hρ
      · exact literalSign_litAt_dual (C := b) hρ

theorem placedLiteral_root {Γ : List Formula} {k : Nat} (hk : k < Γ.length) {π : List Branch}
    (hπ : π ∈ Γ[k].leafRoutes) :
    PlacedLiteral (rootPlacement Γ 0) (.address (k, π)) (litAt Γ[k] π) := by
  have hm := mem_rootPlacement_getElem Γ 0 k hk
  rw [Nat.zero_add] at hm
  have := literalAt_litAt (k, []) hπ
  simp only [List.nil_append] at this
  exact ⟨_, hm, _, this⟩

/-- **The addresses of the blocks of the cells of a G-net**: the addresses of the cells' leaves. -/
theorem cells_addrs {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) :
    ((N.cells.map toBlock).flatten.map fun e => e.2.1) =
      (N.cells.flatMap CellNets.PCell.leaves).map fun x => x.2.toVertex := by
  have hlen := N.toCNet.length_eq
  show ((N.cells.map toBlock).flatten.map _) = _
  rw [← List.flatMap_def, List.map_flatMap, List.map_flatMap]
  refine flatMap_congr_mem fun c hc => ?_
  have h₁ : c.addrs.length ≤ c.cell.1.length := by
    have := hlen c hc
    simp only [GSig, GAxiom.sequent, List.length_map] at this
    omega
  have h₂ : c.addrs.length ≤ (GSig.concl c.cell).length := by
    have := hlen c hc
    omega
  simp only [toBlock, List.map_map]
  rw [show ((fun e : Bool × SequentVertex × Nat => e.2.1) ∘
      fun x : GEntry × CellNets.Addr => (x.1.1, x.2.toVertex, x.1.2.2)) =
      (CellNets.Addr.toVertex ∘ Prod.snd) from rfl,
    ← List.map_map, List.map_snd_zip h₁, CellNets.PCell.leaves,
    show (fun x : Formula × CellNets.Addr => x.2.toVertex) = (CellNets.Addr.toVertex ∘ Prod.snd)
      from rfl, ← List.map_map, List.map_snd_zip h₂]

theorem cells_addrs_perm {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) :
    ((N.cells.map toBlock).flatten.map fun e => e.2.1).Perm
      ((CellNets.Plc.leaves (Γ.zip (CellNets.rootAddrs 0 Γ.length))).map
        fun x => x.2.toVertex) := by
  rw [cells_addrs]
  exact N.toCNet.cover.map _

theorem cells_addrs_nodup {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) :
    ((N.cells.map toBlock).flatten.map fun e => e.2.1).Nodup := by
  refine (cells_addrs_perm N).nodup_iff.2 ?_
  have h := leaves_nodup Γ 0
  rw [show (fun x : Formula × CellNets.Addr => x.2.toVertex) =
    (CellNets.Addr.toVertex ∘ Prod.snd) from rfl, ← List.map_map]
  exact List.pairwise_map.2 (h.imp fun hne e => hne (by
    have := congrArg vertexToAddr e
    rwa [vertexToAddr_toVertex, vertexToAddr_toVertex] at this))

theorem cells_addrs_mem {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) {k : Nat}
    (hk : k < Γ.length) {π : List Branch} (hπ : π ∈ Γ[k].leafRoutes) :
    ((k, π) : SequentVertex) ∈ (N.cells.map toBlock).flatten.map fun e => e.2.1 := by
  refine (cells_addrs_perm N).mem_iff.2 (List.mem_map.2 ⟨(litAt Γ[k] π, vertexToAddr (k, π)), ?_,
    toVertex_vertexToAddr _⟩)
  rw [mem_leaves_iff, toVertex_vertexToAddr]
  exact placedLiteral_root hk hπ

/-- **A G-net holds each leaf of its roots exactly once.** -/
theorem cells_count {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) {k : Nat}
    (hk : k < Γ.length) {π : List Branch} (hπ : π ∈ Γ[k].leafRoutes) :
    (N.cells.map toBlock).flatten.countP (fun e => e.2.1 = ((k, π) : SequentVertex)) = 1 := by
  have h := (cells_addrs_nodup N).count_of_mem (cells_addrs_mem N hk hπ)
  rw [List.count_eq_countP, List.countP_map] at h
  rw [← h]
  exact List.countP_congr fun e _ => by simp

/-- **The sign of an entry of a G-net at a leaf is its literal's.** -/
theorem cells_sign {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) {k : Nat}
    (hk : k < Γ.length) {π : List Branch} (hπ : π ∈ Γ[k].leafRoutes)
    {e : Bool × SequentVertex × Nat} (he : e ∈ (N.cells.map toBlock).flatten)
    (hea : e.2.1 = (k, π)) : e.1 = literalSign (litAt Γ[k] π) := by
  have hcov : CellNets.Covers (Γ.zip (CellNets.rootAddrs 0 Γ.length)) N.cells :=
    ⟨N.toCNet.length_eq, N.toCNet.cover⟩
  obtain ⟨b, hb, he⟩ := List.mem_flatten.1 he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  have h₁ := placedLiteral_of_covers hcov hc hx
  simp only at hea
  rw [hea] at h₁
  have := placedLiteral_unique (rootPlacement_apart Γ 0) h₁ (placedLiteral_root hk hπ)
  rw [← this, literalSign_lit]

/-- **The sign of the literal of `A` at a route.** -/
def litSign (A : Formula) (π : List Branch) : Bool := literalSign (litAt A π)

theorem etaBlocks_tensor (a b : Formula) (u u' : SequentVertex) (σ τ : List Branch → Bool) :
    etaBlocks (.tensor a b) u u' σ τ =
      etaBlocks a (child u .left) (child u' .left) (fun π => σ (.left :: π))
          (fun π => τ (.left :: π)) ++
        etaBlocks b (child u .right) (child u' .right) (fun π => σ (.right :: π))
          (fun π => τ (.right :: π)) := by
  simp [etaBlocks, Formula.leafRoutes, List.map_map, Function.comp_def, child]

theorem etaBlocks_par (a b : Formula) (u u' : SequentVertex) (σ τ : List Branch → Bool) :
    etaBlocks (.par a b) u u' σ τ =
      etaBlocks a (child u .left) (child u' .left) (fun π => σ (.left :: π))
          (fun π => τ (.left :: π)) ++
        etaBlocks b (child u .right) (child u' .right) (fun π => σ (.right :: π))
          (fun π => τ (.right :: π)) := by
  simp [etaBlocks, Formula.leafRoutes, List.map_map, Function.comp_def, child]

/-- **The identity's wires, as blocks, are its η-blocks**: one block per leaf, the leaf of `A` at
`v` with its literal's sign, the leaf of `A^⊥` at `v'` with the other. -/
theorem wires_blocksVariant : ∀ (A : Formula) (v v' : SequentVertex),
    BlocksVariant ((CutWiring.wires A v v').map linkBlock)
      (etaBlocks A v' v (fun π => !litSign A π) (litSign A))
  | .atom _, v, v' => by
      simp only [CutWiring.wires, etaBlocks, Formula.leafRoutes, List.map_cons, List.map_nil,
        linkBlock, List.append_nil, litSign, litAt, literalSign, Bool.not_true]
      refine .cons ⟨VariablePermutation.identity, ?_⟩ .nil
      simp only [List.map_cons, List.map_nil]
      exact List.Perm.swap _ _ _
  | .negAtom _, v, v' => by
      simp only [CutWiring.wires, etaBlocks, Formula.leafRoutes, List.map_cons, List.map_nil,
        linkBlock, List.append_nil, litSign, litAt, literalSign, Bool.not_false]
      exact .cons (blockVariant_refl _) .nil
  | .tensor a b, v, v' => by
      rw [etaBlocks_tensor]
      simp only [CutWiring.wires, List.map_append]
      exact blocksVariant_append (wires_blocksVariant a _ _) (wires_blocksVariant b _ _)
  | .par a b, v, v' => by
      rw [etaBlocks_par]
      simp only [CutWiring.wires, List.map_append]
      exact blocksVariant_append (wires_blocksVariant a _ _) (wires_blocksVariant b _ _)

/-- **The identity derivation's blocks are its η-blocks**, up to presentation. -/
theorem identDeriv_blocks (A : Formula) :
    BlocksPresEquiv (identDeriv A).blocks
      (etaBlocks A (1, []) (0, []) (fun π => !litSign A π) (litSign A)) := by
  rw [identDeriv, GDeriv.blocks_ofDerivation,
    show rootPlacement [A, A.dual] 0 = [(A, (0, [])), (A.dual, (1, []))] from rfl,
    CutWiring.links_etaExpansion]
  exact ⟨_, List.Perm.refl _, wires_blocksVariant A _ _⟩

theorem etaBlocks_swap (A : Formula) (u u' : SequentVertex) (σ τ : List Branch → Bool) :
    BlocksVariant (etaBlocks A u u' σ τ) (etaBlocks A u' u τ σ) := by
  unfold etaBlocks
  induction A.leafRoutes with
  | nil => exact .nil
  | cons π R ih => exact .cons ⟨VariablePermutation.identity, by
      simp only [List.map_cons, List.map_nil]
      exact List.Perm.swap _ _ _⟩ ih

theorem etaBlocks_move (A : Formula) (u u' : SequentVertex) (σ τ : List Branch → Bool)
    {g : SequentVertex → SequentVertex} {w w' : SequentVertex}
    (hu : ∀ π, g (u.1, u.2 ++ π) = (w.1, w.2 ++ π))
    (hu' : ∀ π, g (u'.1, u'.2 ++ π) = (w'.1, w'.2 ++ π)) :
    (etaBlocks A u u' σ τ).map (Block.move g) = etaBlocks A w w' σ τ := by
  simp only [etaBlocks, List.map_map]
  refine List.map_congr_left fun π _ => ?_
  simp only [Function.comp_apply, Block.move, List.map_cons, List.map_nil, hu, hu']

end Coverage

/-! ## The unit laws, on blocks (F6) -/

section Units

theorem flatten_map_move (f : SequentVertex → SequentVertex) (bs : List Block) :
    (bs.map (Block.move f)).flatten = bs.flatten.map fun e => (e.1, f e.2.1, e.2.2) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
      rfl

theorem permAddr_unitLeft (Δ₁ Δ₂ : List Formula) (A : Formula) :
    permAddr (ListIso.unitLeft Δ₁ Δ₂ A).pos =
      fun v => (blockRoot Δ₁.length 1 Δ₂.length v.1, v.2) := by
  funext v
  exact permAddr_swap Δ₁ [A] Δ₂ [] v

theorem permAddr_unitRight (Ψ₁ Ψ₂ : List Formula) (B : Formula) :
    permAddr (ListIso.unitRight Ψ₁ Ψ₂ B).pos = fun v => (blockRoot 0 Ψ₁.length 1 v.1, v.2) := by
  funext v
  exact permAddr_swap [] Ψ₁ [B] Ψ₂ v

variable (hF : FusionLaws)
include hF

/-- **The left unit law, on blocks** (F6): the static composite of the identity's blocks with a
G-net along the identity's `A^⊥` moves the G-net's leaves of `A` to the identity's other root,
which is the permutation of the left unit law. -/
theorem unit_left_blocks {A : Formula} {Δ₁ Δ₂ : List Formula}
    (N : GNet (rootPlacement (Δ₁ ++ A :: Δ₂) 0)) {E : List Block}
    (hE : BlocksPresEquiv E (identDeriv A).blocks) :
    BlocksPresEquiv (fuseCut A [A] [] Δ₁ Δ₂ E (N.cells.map toBlock))
      ((N.cells.map toBlock).map (Block.move (permAddr (ListIso.unitLeft Δ₁ Δ₂ A).pos))) := by
  have hFl := holdsLeaves_cells N
  have hk : Δ₁.length < (Δ₁ ++ A :: Δ₂).length := by simp
  have hAk : (Δ₁ ++ A :: Δ₂)[Δ₁.length] = A := by simp
  have hR : ∀ v, permAddr (rightNames A [A] [] Δ₁ Δ₂) v =
      cutRight (Δ₁.length + Δ₂.length) 1 2 (Δ₁.length + Δ₂.length + 1) v := fun v => by
    rw [permAddr_rightNames]
    simp [cutIdx]
  have hL : ∀ v, permAddr (leftNames A [A] [] Δ₁ Δ₂) v =
      cutLeft Δ₁.length (Δ₁.length + 1 + Δ₂.length) (Δ₁.length + Δ₂.length + 1) v := fun v => by
    rw [permAddr_leftNames]
    simp [cutIdx]
  -- the identity's blocks, named, are η-blocks
  have hη : BlocksPresEquiv (E.map (Block.move (permAddr (rightNames A [A] [] Δ₁ Δ₂))))
      (etaBlocks A (Δ₁.length + Δ₂.length + 1 + 1, []) (Δ₁.length + Δ₂.length, [])
        (fun π => !litSign A π) (litSign A)) := by
    have h := bpe_map_move (permAddr (rightNames A [A] [] Δ₁ Δ₂))
      (hF.presEquiv_trans _ _ _ hE (identDeriv_blocks A))
    rwa [etaBlocks_move A _ _ _ _ (w := (Δ₁.length + Δ₂.length + 1 + 1, []))
      (w' := (Δ₁.length + Δ₂.length, []))
      (fun π => by rw [hR]; simp only [List.nil_append]; exact cutRight_at rfl)
      (fun π => by rw [hR]; simp only [List.nil_append, cutRight_lt (by omega : 0 < 1)]
                   simp)] at h
  have hc : cutIdx Δ₁ Δ₂ [A] [] = Δ₁.length + Δ₂.length + 1 := by simp [cutIdx]
  -- the composite, with the identity replaced by its η-blocks
  have h₁ : BlocksPresEquiv (fuseCut A [A] [] Δ₁ Δ₂ E (N.cells.map toBlock))
      (fuseBlocks (cutWires A (Δ₁.length + Δ₂.length + 1, []) (Δ₁.length + Δ₂.length + 1 + 1, []))
        ((N.cells.map toBlock).map (Block.move (permAddr (leftNames A [A] [] Δ₁ Δ₂))) ++
          etaBlocks A (Δ₁.length + Δ₂.length + 1 + 1, []) (Δ₁.length + Δ₂.length, [])
            (fun π => !litSign A π) (litSign A))) := by
    unfold fuseCut
    rw [hc]
    exact fuseBlocks_congr hF (bpe_append (bpe_of_eq rfl) hη)
  -- the root map that moves the leaves of `A` to the identity's other root
  let g : SequentVertex → SequentVertex := fun u =>
    if u.1 = Δ₁.length + Δ₂.length + 1 then (Δ₁.length + Δ₂.length, u.2) else u
  have hmem : ∀ {e : Bool × SequentVertex × Nat}, e ∈ (N.cells.map toBlock).flatten →
      BlocksHold (N.cells.map toBlock) e.2.1 := fun he =>
    ⟨_, (List.mem_flatten.1 he).choose_spec.1, _, (List.mem_flatten.1 he).choose_spec.2, rfl⟩
  have hcutL : ∀ {j : Nat} {ρ π : List Branch}, j < Δ₁.length + 1 + Δ₂.length →
      (cutLeft Δ₁.length (Δ₁.length + 1 + Δ₂.length) (Δ₁.length + Δ₂.length + 1) (j, ρ) =
        (Δ₁.length + Δ₂.length + 1, π) ↔ (j, ρ) = ((Δ₁.length, π) : SequentVertex)) := by
    intro j ρ π hj
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h | h | h
    · rw [cutLeft_lt h, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨fun e => absurd e.1 (by omega), fun e => absurd e.1 (by omega)⟩
    · subst h
      rw [cutLeft_at rfl]
      simp
    · rw [cutLeft_gt h hj, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨fun e => absurd e.1 (by omega), fun e => absurd e.1 (by omega)⟩
  have h₂ := hF.units A (Δ₁.length + Δ₂.length + 1, []) (Δ₁.length + Δ₂.length + 1 + 1, [])
    (Δ₁.length + Δ₂.length, []) (fun π => !litSign A π) (litSign A)
    ((N.cells.map toBlock).map (Block.move (permAddr (leftNames A [A] [] Δ₁ Δ₂)))) g _
    (by simp only [ne_eq]; omega) (by simp only [ne_eq]; omega) (by simp only [ne_eq]; omega)
    (fun π hπ => by
      rw [flatten_map_move, List.countP_map]
      refine (List.countP_congr fun e he => ?_).trans (cells_count N hk (by rw [hAk]; exact hπ))
      obtain ⟨s, ⟨j, ρ⟩, z⟩ := e
      have hlt := hFl.lt (hmem he)
      simp only [List.length_append, List.length_cons] at hlt
      simp only [Function.comp_apply, decide_eq_true_eq, List.nil_append, hL]
      exact hcutL (by omega))
    (fun π hπ e he hea => by
      rw [flatten_map_move] at he
      obtain ⟨⟨s, ⟨j, ρ⟩, z⟩, he₀, rfl⟩ := List.mem_map.1 he
      have hlt := hFl.lt (hmem he₀)
      simp only [List.length_append, List.length_cons] at hlt
      simp only [List.nil_append, hL] at hea
      have h₀ := (hcutL (π := π) (by omega)).1 hea
      have := cells_sign N hk (by rw [hAk]; exact hπ) he₀ h₀
      rw [hAk] at this
      exact this)
    (fun π _ hh => by
      obtain ⟨⟨j, ρ⟩, hu, hve⟩ := blocksHold_map_move.1 hh
      have hlt := hFl.lt hu
      simp only [List.length_append, List.length_cons] at hlt
      simp only [hL, List.nil_append] at hve
      rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h | h | h
      · rw [cutLeft_lt h, Prod.mk.injEq] at hve; omega
      · rw [cutLeft_at h, Prod.mk.injEq] at hve; omega
      · rw [cutLeft_gt h (by omega), Prod.mk.injEq] at hve; omega)
    (fun π _ => by simp [g])
    (fun e he hne => by
      rw [flatten_map_move] at he
      obtain ⟨⟨s, ⟨j, ρ⟩, z⟩, he₀, rfl⟩ := List.mem_map.1 he
      obtain ⟨X, hX, hρ⟩ := hFl _ (hmem he₀)
      have hlt : j < Δ₁.length + 1 + Δ₂.length := by
        have := (List.getElem?_eq_some_iff.1 hX).1
        simp only [List.length_append, List.length_cons] at this; omega
      simp only at hX hρ hne ⊢
      rw [hL] at hne ⊢
      rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h | h | h
      · rw [cutLeft_lt h]; simp only [g]; ite_omega
      · subst h
        have hXA : X = A := by
          rw [List.getElem?_eq_getElem hk, hAk, Option.some.injEq] at hX; exact hX.symm
        subst hXA
        exact absurd (by rw [cutLeft_at rfl]; simp) (hne ρ hρ)
      · rw [cutLeft_gt h hlt]; simp only [g]; ite_omega)
    (fuseBlocks_spec hF _ _)
  refine hF.presEquiv_trans _ _ _ h₁ (hF.presEquiv_trans _ _ _ h₂ (bpe_of_eq ?_))
  rw [map_move_map_move, permAddr_unitLeft]
  refine map_move_congr fun ⟨j, π⟩ hu => ?_
  have hlt := hFl.lt hu
  simp only [List.length_append, List.length_cons] at hlt
  simp only [hL, g]
  rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h | h | h <;> addr

/-- **The right unit law, on blocks** (F6): the static composite of a G-net with the identity's
blocks along the identity's `A` moves the G-net's leaves of `A^⊥` to the identity's other root,
which is the permutation of the right unit law. The wires are read the other way round
(`isFusion_swap`). -/
theorem unit_right_blocks {A : Formula} {Ψ₁ Ψ₂ : List Formula}
    (N : GNet (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0)) {E : List Block}
    (hE : BlocksPresEquiv E (identDeriv A).blocks) :
    BlocksPresEquiv (fuseCut A Ψ₁ Ψ₂ [] [A.dual] (N.cells.map toBlock) E)
      ((N.cells.map toBlock).map (Block.move (permAddr (ListIso.unitRight Ψ₁ Ψ₂ A.dual).pos))) := by
  have hGl := holdsLeaves_cells N
  have hk : Ψ₁.length < (Ψ₁ ++ A.dual :: Ψ₂).length := by simp
  have hAk : (Ψ₁ ++ A.dual :: Ψ₂)[Ψ₁.length] = A.dual := by simp
  have hc : cutIdx [] [A.dual] Ψ₁ Ψ₂ = Ψ₁.length + Ψ₂.length + 1 := by simp [cutIdx]; omega
  have hL : ∀ v, permAddr (leftNames A Ψ₁ Ψ₂ [] [A.dual]) v =
      cutLeft 0 2 (Ψ₁.length + Ψ₂.length + 1) v := fun v => by
    rw [permAddr_leftNames, hc]
    simp
  have hR : ∀ v, permAddr (rightNames A Ψ₁ Ψ₂ [] [A.dual]) v =
      cutRight 1 Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length) (Ψ₁.length + Ψ₂.length + 1) v := fun v => by
    rw [permAddr_rightNames, hc]
    simp
  -- the identity's blocks, named, are η-blocks, the side cut first
  have hη : BlocksPresEquiv (E.map (Block.move (permAddr (leftNames A Ψ₁ Ψ₂ [] [A.dual]))))
      (etaBlocks A (Ψ₁.length + Ψ₂.length + 1, []) (0, []) (litSign A)
        (fun π => !litSign A π)) := by
    have h := bpe_map_move (permAddr (leftNames A Ψ₁ Ψ₂ [] [A.dual]))
      (hF.presEquiv_trans _ _ _ hE (identDeriv_blocks A))
    rw [etaBlocks_move A _ _ _ _ (w := (0, [])) (w' := (Ψ₁.length + Ψ₂.length + 1, []))
      (fun π => by rw [hL]; simp only [List.nil_append]; rw [cutLeft_gt (by omega) (by omega)])
      (fun π => by rw [hL]; simp only [List.nil_append]; exact cutLeft_at rfl)] at h
    exact hF.presEquiv_trans _ _ _ h ⟨_, List.Perm.refl _, etaBlocks_swap A _ _ _ _⟩
  -- the composite, with the identity replaced by its η-blocks
  have h₁ : BlocksPresEquiv (fuseCut A Ψ₁ Ψ₂ [] [A.dual] (N.cells.map toBlock) E)
      (fuseBlocks (cutWires A (Ψ₁.length + Ψ₂.length + 1, []) (Ψ₁.length + Ψ₂.length + 1 + 1, []))
        (etaBlocks A (Ψ₁.length + Ψ₂.length + 1, []) (0, []) (litSign A) (fun π => !litSign A π) ++
          (N.cells.map toBlock).map (Block.move (permAddr (rightNames A Ψ₁ Ψ₂ [] [A.dual]))))) := by
    unfold fuseCut
    rw [hc]
    exact fuseBlocks_congr hF (bpe_append hη (bpe_of_eq rfl))
  have hmem : ∀ {e : Bool × SequentVertex × Nat}, e ∈ (N.cells.map toBlock).flatten →
      BlocksHold (N.cells.map toBlock) e.2.1 := fun he =>
    ⟨_, (List.mem_flatten.1 he).choose_spec.1, _, (List.mem_flatten.1 he).choose_spec.2, rfl⟩
  have hcutR : ∀ {j : Nat} {ρ π : List Branch}, j < Ψ₁.length + 1 + Ψ₂.length →
      (cutRight 1 Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length) (Ψ₁.length + Ψ₂.length + 1) (j, ρ) =
        (Ψ₁.length + Ψ₂.length + 1 + 1, π) ↔ (j, ρ) = ((Ψ₁.length, π) : SequentVertex)) := by
    intro j ρ π hj
    rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨ Ψ₁.length < j) with h | h | h
    · rw [cutRight_lt h, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨fun e => absurd e.1 (by omega), fun e => absurd e.1 (by omega)⟩
    · subst h
      rw [cutRight_at rfl]
      simp
    · rw [cutRight_gt h hj, Prod.mk.injEq, Prod.mk.injEq]
      exact ⟨fun e => absurd e.1 (by omega), fun e => absurd e.1 (by omega)⟩
  let g : SequentVertex → SequentVertex := fun u =>
    if u.1 = Ψ₁.length + Ψ₂.length + 1 + 1 then (0, u.2) else u
  -- the fusion of the η-blocks with the G-net, its wires read the other way round
  have hS := fuseBlocks_spec hF (cutWires A (Ψ₁.length + Ψ₂.length + 1, [])
      (Ψ₁.length + Ψ₂.length + 1 + 1, []))
    (etaBlocks A (Ψ₁.length + Ψ₂.length + 1, []) (0, []) (litSign A) (fun π => !litSign A π) ++
      (N.cells.map toBlock).map (Block.move (permAddr (rightNames A Ψ₁ Ψ₂ [] [A.dual]))))
  have hS' := isFusion_swap.1
    (by rw [cutWires_swap]; exact hF.perm _ _ _ _ List.perm_append_comm hS)
  have h₂ := hF.units A (Ψ₁.length + Ψ₂.length + 1 + 1, []) (Ψ₁.length + Ψ₂.length + 1, [])
    (0, []) (litSign A) (fun π => !litSign A π)
    ((N.cells.map toBlock).map (Block.move (permAddr (rightNames A Ψ₁ Ψ₂ [] [A.dual])))) g _
    (by simp only [ne_eq]; omega) (by simp only [ne_eq]; omega) (by simp only [ne_eq]; omega)
    (fun π hπ => by
      rw [flatten_map_move, List.countP_map]
      refine (List.countP_congr fun e he => ?_).trans (cells_count N hk
        (by rw [hAk, Formula.leafRoutes_dual]; exact hπ))
      obtain ⟨s, ⟨j, ρ⟩, z⟩ := e
      have hlt := hGl.lt (hmem he)
      simp only [List.length_append, List.length_cons] at hlt
      simp only [Function.comp_apply, decide_eq_true_eq, List.nil_append, hR]
      exact hcutR (by omega))
    (fun π hπ e he hea => by
      rw [flatten_map_move] at he
      obtain ⟨⟨s, ⟨j, ρ⟩, z⟩, he₀, rfl⟩ := List.mem_map.1 he
      have hlt := hGl.lt (hmem he₀)
      simp only [List.length_append, List.length_cons] at hlt
      simp only [List.nil_append, hR] at hea
      have h₀ := (hcutR (π := π) (by omega)).1 hea
      have := cells_sign N hk (by rw [hAk, Formula.leafRoutes_dual]; exact hπ) he₀ h₀
      rw [hAk, literalSign_litAt_dual hπ] at this
      exact this)
    (fun π _ hh => by
      obtain ⟨⟨j, ρ⟩, hu, hve⟩ := blocksHold_map_move.1 hh
      have hlt := hGl.lt hu
      simp only [List.length_append, List.length_cons] at hlt
      simp only [hR, List.nil_append] at hve
      rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨ Ψ₁.length < j) with h | h | h
      · rw [cutRight_lt h, Prod.mk.injEq] at hve; omega
      · rw [cutRight_at h, Prod.mk.injEq] at hve; omega
      · rw [cutRight_gt h (by omega), Prod.mk.injEq] at hve; omega)
    (fun π _ => by simp [g])
    (fun e he hne => by
      rw [flatten_map_move] at he
      obtain ⟨⟨s, ⟨j, ρ⟩, z⟩, he₀, rfl⟩ := List.mem_map.1 he
      obtain ⟨X, hX, hρ⟩ := hGl _ (hmem he₀)
      have hlt : j < Ψ₁.length + 1 + Ψ₂.length := by
        have := (List.getElem?_eq_some_iff.1 hX).1
        simp only [List.length_append, List.length_cons] at this; omega
      simp only at hX hρ hne ⊢
      rw [hR] at hne ⊢
      rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨ Ψ₁.length < j) with h | h | h
      · rw [cutRight_lt h]; simp only [g]; ite_omega
      · subst h
        have hXA : X = A.dual := by
          rw [List.getElem?_eq_getElem hk, hAk, Option.some.injEq] at hX; exact hX.symm
        subst hXA
        rw [Formula.leafRoutes_dual] at hρ
        exact absurd (by rw [cutRight_at rfl]; simp) (hne ρ hρ)
      · rw [cutRight_gt h hlt]; simp only [g]; ite_omega)
    hS'
  refine hF.presEquiv_trans _ _ _ h₁ (hF.presEquiv_trans _ _ _ h₂ (bpe_of_eq ?_))
  rw [map_move_map_move, permAddr_unitRight]
  refine map_move_congr fun ⟨j, π⟩ hu => ?_
  have hlt := hGl.lt hu
  simp only [List.length_append, List.length_cons] at hlt
  simp only [hR, g]
  rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨ Ψ₁.length < j) with h | h | h <;> addr

end Units

/-! ## Two cuts as one fusion -/

section Nest

theorem cutLeft_bound {k n c : Nat} (hk : k ≤ c) (hn : n ≤ c + 1) {u : SequentVertex}
    (hu : u.1 < n) :
    (cutLeft k n c u).1 < c ∨ (cutLeft k n c u).1 = c := by
  obtain ⟨j, π⟩ := u
  simp only at hu
  rcases (by omega : j < k ∨ j = k ∨ k < j) with h | h | h
  · rw [cutLeft_lt h]; left; simp only; omega
  · rw [cutLeft_at h]; right; rfl
  · rw [cutLeft_gt h hu]; left; simp only; omega

theorem cutRight_bound {o l n c : Nat} (hc : o + n = c + 1) (hl : o + l ≤ c) {u : SequentVertex}
    (hu : u.1 < n) : (cutRight o l n c u).1 < c ∨ (cutRight o l n c u).1 = c + 1 := by
  obtain ⟨j, π⟩ := u
  simp only at hu
  rcases (by omega : j < l ∨ j = l ∨ l < j) with h | h | h
  · rw [cutRight_lt h]; left; simp only; omega
  · rw [cutRight_at h]; right; rfl
  · rw [cutRight_gt h hu]; left; simp only; omega

variable (hF : FusionLaws)
include hF

/-- **A composite whose right operand is a composite, as one fusion along both cuts**, the outer
interface sent to `X₀`, `X₁`, the inner one to `Y₀`, `Y₁`, and the rest moved by `T`. The inner
interface is freshened before it is moved under the outer naming, so the two interfaces never meet
(the trap of design §4.5). -/
theorem isFusion_nestRight {A B : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ Ψ₁' Ψ₂' Δ₁' Δ₂' : List Formula}
    {F J K : List Block} (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F)
    (hJl : HoldsLeaves (Δ₁' ++ B :: Δ₂') J) (hKl : HoldsLeaves (Ψ₁' ++ B.dual :: Ψ₂') K)
    (hlist : Δ₁' ++ Δ₂' ++ Ψ₁' ++ Ψ₂' = Ψ₁ ++ A.dual :: Ψ₂)
    {T : SequentVertex → SequentVertex} {X₀ X₁ Y₀ Y₁ : Nat}
    (hT : ∀ u v, u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ → v.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ → T u = T v → u = v)
    (hTX : ∀ u, u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ →
      (T u).1 ≠ X₀ ∧ (T u).1 ≠ X₁ ∧ (T u).1 ≠ Y₀ ∧ (T u).1 ≠ Y₁)
    (hX : X₀ ≠ X₁) (hY : Y₀ ≠ Y₁) (h₀₀ : X₀ ≠ Y₀) (h₀₁ : X₀ ≠ Y₁) (h₁₀ : X₁ ≠ Y₀)
    (h₁₁ : X₁ ≠ Y₁) :
    IsFusion (cutWires B (Y₀, []) (Y₁, []) ++ cutWires A (X₀, []) (X₁, []))
      ((J.map (Block.move fun u => fresh (fun v => fresh T (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
          (cutRight (Δ₁.length + Δ₂.length) Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length)
            (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v)) (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂') Y₀ Y₁
          (cutLeft Δ₁'.length (Δ₁'.length + 1 + Δ₂'.length) (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂') u)) ++
        K.map (Block.move fun u => fresh (fun v => fresh T (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
          (cutRight (Δ₁.length + Δ₂.length) Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length)
            (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v)) (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂') Y₀ Y₁
          (cutRight (Δ₁'.length + Δ₂'.length) Ψ₁'.length (Ψ₁'.length + 1 + Ψ₂'.length)
            (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂') u))) ++
        F.map (Block.move fun u => fresh T (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
          (cutLeft Δ₁.length (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) u)))
      ((fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ (fuseCut B Ψ₁' Ψ₂' Δ₁' Δ₂' K J) F).map (Block.move T)) := by
  have hlen := congrArg List.length hlist
  simp only [List.length_append, List.length_cons] at hlen
  have hIl := (holdsLeaves_fuseCut hF hJl hKl).congr hlist
  have hTX' : ∀ u, u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ → (T u).1 ≠ X₀ ∧ (T u).1 ≠ X₁ :=
    fun u hu => ⟨(hTX u hu).1, (hTX u hu).2.1⟩
  have hOut := isFusion_fuseCut hF hFl hIl hT hX hTX'
  have hfr := fresh_injBelow hT hX hTX'
  have hc₁ : Δ₁.length + Δ₂.length + (Ψ₁.length + 1 + Ψ₂.length) = cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1 := by
    simp only [cutIdx]; omega
  have hc₂ : Δ₁.length + Δ₂.length + Ψ₁.length ≤ cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ := by simp only [cutIdx]; omega
  have hn : ∀ u : SequentVertex, u.1 < cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂' → u.1 < Ψ₁.length + 1 + Ψ₂.length :=
    fun u hu => by simp only [cutIdx] at hu; omega
  have hIn := isFusion_fuseCut hF hJl hKl
    (ρ := fun v => fresh T (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
      (cutRight (Δ₁.length + Δ₂.length) Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length)
        (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v)) (X₀ := Y₀) (X₁ := Y₁)
    (fun u v hu hv e => cutRight_injBelow hc₁ (hn u hu) (hn v hv) (hfr _ _
      (by rcases cutRight_bound hc₁ hc₂ (hn u hu) with h | h <;> omega)
      (by rcases cutRight_bound hc₁ hc₂ (hn v hv) with h | h <;> omega) e))
    hY
    (fun u hu => by
      have hb := cutRight_bound hc₁ hc₂ (hn u hu)
      generalize cutRight (Δ₁.length + Δ₂.length) Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length)
        (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) u = x at hb ⊢
      obtain ⟨r, π⟩ := x
      simp only at hb
      rcases hb with h | h
      · rw [fresh_lt h]
        exact ⟨(hTX _ h).2.2.1, (hTX _ h).2.2.2⟩
      · rw [fresh_at₁ h]
        exact ⟨h₁₀, h₁₁⟩)
  refine isFusion_nest hF hIn ?_ hOut (endsNodup_cutWires_append B A hY hX
    (Ne.symm h₀₀) (Ne.symm h₁₀) (Ne.symm h₀₁) (Ne.symm h₁₁))
  intro u hu hend
  obtain ⟨v, hv, rfl⟩ := blocksHold_map_move.1 hu
  have hb := cutLeft_bound (k := Δ₁.length) (n := Δ₁.length + 1 + Δ₂.length)
    (c := cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) (u := v)
    (by simp only [cutIdx]; omega) (by simp only [cutIdx]; omega)
    (by have := hFl.lt hv; simp only [List.length_append, List.length_cons] at this; omega)
  generalize cutLeft Δ₁.length (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v = x at hb hend
  obtain ⟨r, π⟩ := x
  simp only at hb
  rcases hb with h | h
  · rw [fresh_lt h] at hend
    rcases atEnd_cutWires_root hend with e | e
    · exact (hTX _ h).2.2.1 e
    · exact (hTX _ h).2.2.2 e
  · rw [fresh_at₀ h] at hend
    rcases atEnd_cutWires_root hend with e | e
    · exact h₀₀ e
    · exact h₀₁ e

/-- **A composite whose left operand is a composite, as one fusion along both cuts.** -/
theorem isFusion_nestLeft {A B : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ Ψ₁' Ψ₂' Δ₁' Δ₂' : List Formula}
    {G J K : List Block} (hGl : HoldsLeaves (Ψ₁ ++ A.dual :: Ψ₂) G)
    (hJl : HoldsLeaves (Δ₁' ++ B :: Δ₂') J) (hKl : HoldsLeaves (Ψ₁' ++ B.dual :: Ψ₂') K)
    (hlist : Δ₁' ++ Δ₂' ++ Ψ₁' ++ Ψ₂' = Δ₁ ++ A :: Δ₂)
    {T : SequentVertex → SequentVertex} {X₀ X₁ Y₀ Y₁ : Nat}
    (hT : ∀ u v, u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ → v.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ → T u = T v → u = v)
    (hTX : ∀ u, u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ →
      (T u).1 ≠ X₀ ∧ (T u).1 ≠ X₁ ∧ (T u).1 ≠ Y₀ ∧ (T u).1 ≠ Y₁)
    (hX : X₀ ≠ X₁) (hY : Y₀ ≠ Y₁) (h₀₀ : X₀ ≠ Y₀) (h₀₁ : X₀ ≠ Y₁) (h₁₀ : X₁ ≠ Y₀)
    (h₁₁ : X₁ ≠ Y₁) :
    IsFusion (cutWires B (Y₀, []) (Y₁, []) ++ cutWires A (X₀, []) (X₁, []))
      ((J.map (Block.move fun u => fresh (fun v => fresh T (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
          (cutLeft Δ₁.length (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v))
          (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂') Y₀ Y₁
          (cutLeft Δ₁'.length (Δ₁'.length + 1 + Δ₂'.length) (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂') u)) ++
        K.map (Block.move fun u => fresh (fun v => fresh T (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
          (cutLeft Δ₁.length (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v))
          (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂') Y₀ Y₁
          (cutRight (Δ₁'.length + Δ₂'.length) Ψ₁'.length (Ψ₁'.length + 1 + Ψ₂'.length)
            (cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂') u))) ++
        G.map (Block.move fun u => fresh T (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
          (cutRight (Δ₁.length + Δ₂.length) Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length)
            (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) u)))
      ((fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ G (fuseCut B Ψ₁' Ψ₂' Δ₁' Δ₂' K J)).map (Block.move T)) := by
  have hlen := congrArg List.length hlist
  simp only [List.length_append, List.length_cons] at hlen
  have hIl := (holdsLeaves_fuseCut hF hJl hKl).congr hlist
  have hTX' : ∀ u, u.1 < cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ → (T u).1 ≠ X₀ ∧ (T u).1 ≠ X₁ :=
    fun u hu => ⟨(hTX u hu).1, (hTX u hu).2.1⟩
  have hOut := isFusion_fuseCut hF hIl hGl hT hX hTX'
  have hfr := fresh_injBelow hT hX hTX'
  have hc₁ : Δ₁.length + 1 + Δ₂.length ≤ cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1 := by simp only [cutIdx]; omega
  have hk₁ : Δ₁.length ≤ cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ := by simp only [cutIdx]; omega
  have hn : ∀ u : SequentVertex, u.1 < cutIdx Δ₁' Δ₂' Ψ₁' Ψ₂' → u.1 < Δ₁.length + 1 + Δ₂.length :=
    fun u hu => by simp only [cutIdx] at hu; omega
  have hIn := isFusion_fuseCut hF hJl hKl
    (ρ := fun v => fresh T (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) X₀ X₁
      (cutLeft Δ₁.length (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v))
    (X₀ := Y₀) (X₁ := Y₁)
    (fun u v hu hv e => cutLeft_injBelow hc₁ (hn u hu) (hn v hv) (hfr _ _
      (by rcases cutLeft_bound (k := Δ₁.length) hk₁ hc₁ (hn u hu) with h | h <;> omega)
      (by rcases cutLeft_bound (k := Δ₁.length) hk₁ hc₁ (hn v hv) with h | h <;> omega) e))
    hY
    (fun u hu => by
      have hb := cutLeft_bound (k := Δ₁.length) hk₁ hc₁ (hn u hu)
      generalize cutLeft Δ₁.length (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) u = x at hb ⊢
      obtain ⟨r, π⟩ := x
      simp only at hb
      rcases hb with h | h
      · rw [fresh_lt h]
        exact ⟨(hTX _ h).2.2.1, (hTX _ h).2.2.2⟩
      · rw [fresh_at₀ h]
        exact ⟨h₀₀, h₀₁⟩)
  refine isFusion_nest' hF hIn ?_ hOut (endsNodup_cutWires_append B A hY hX
    (Ne.symm h₀₀) (Ne.symm h₁₀) (Ne.symm h₀₁) (Ne.symm h₁₁))
  intro u hu hend
  obtain ⟨v, hv, rfl⟩ := blocksHold_map_move.1 hu
  have hb := cutRight_bound (o := Δ₁.length + Δ₂.length) (l := Ψ₁.length)
    (n := Ψ₁.length + 1 + Ψ₂.length) (c := cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) (u := v)
    (by simp only [cutIdx]; omega) (by simp only [cutIdx]; omega)
    (by have := hGl.lt hv; simp only [List.length_append, List.length_cons] at this; omega)
  generalize cutRight (Δ₁.length + Δ₂.length) Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length)
    (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v = x at hb hend
  obtain ⟨r, π⟩ := x
  simp only at hb
  rcases hb with h | h
  · rw [fresh_lt h] at hend
    rcases atEnd_cutWires_root hend with e | e
    · exact (hTX _ h).2.2.1 e
    · exact (hTX _ h).2.2.2 e
  · rw [fresh_at₁ h] at hend
    rcases atEnd_cutWires_root hend with e | e
    · exact h₁₀ e
    · exact h₁₁ e

end Nest

/-! ## Sequential associativity (2.4), on blocks -/

section Associativity

/-- **Three lists, rotated**, given equal parts. -/
theorem perm_rot {α : Type} {a b c a' b' c' : List α} (ha : a = a') (hb : b = b') (hc : c = c') :
    ((a ++ b) ++ c).Perm ((c' ++ a') ++ b') := by
  subst ha hb hc
  rw [List.append_assoc c a b]
  exact List.perm_append_comm

/-- **Three lists, in the same order**, given equal parts. -/
theorem perm_same {α : Type} {a b c a' b' c' : List α} (ha : a = a') (hb : b = b') (hc : c = c') :
    ((a ++ b) ++ c).Perm ((a' ++ b') ++ c') := by
  subst ha hb hc
  exact List.Perm.refl _

/-- **Three lists, the last two exchanged**, given equal parts. -/
theorem perm_swap23 {α : Type} {a b c a' b' c' : List α} (ha : a = a') (hb : b = b') (hc : c = c') :
    ((a ++ b) ++ c).Perm ((a' ++ c') ++ b') := by
  subst ha hb hc
  rw [List.append_assoc, List.append_assoc]
  exact List.Perm.append_left a List.perm_append_comm

/-- **Three lists, the first two exchanged**, given equal parts. -/
theorem perm_swap12 {α : Type} {a b c a' b' c' : List α} (ha : a = a') (hb : b = b') (hc : c = c') :
    ((a ++ b) ++ c).Perm ((b' ++ a') ++ c') := by
  subst ha hb hc
  exact List.Perm.append_right c List.perm_append_comm

variable (hF : FusionLaws)
include hF

/-- **(2.4), `B` after `A•` in `g`, on blocks**: both sides are one fusion of the three operands'
blocks, moved to the same places, along the two cuts' wires at the same fresh roots
(`isFusion_nestRight`, `isFusion_nestLeft`, uniqueness). -/
theorem assoc_after_blocks {A B : Formula} {Δ₁ Δ₂ Ψ₁ Ψ₂ Ψ₃ Ω₁ Ω₂ : List Formula}
    {F G H : List Block} (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F)
    (hGl : HoldsLeaves (Ψ₁ ++ A.dual :: (Ψ₂ ++ B :: Ψ₃)) G)
    (hHl : HoldsLeaves (Ω₁ ++ B.dual :: Ω₂) H) :
    BlocksPresEquiv
      (fuseCut A Ψ₁ (Ψ₂ ++ Ψ₃ ++ Ω₁ ++ Ω₂) Δ₁ Δ₂ (fuseCut B Ω₁ Ω₂ (Ψ₁ ++ A.dual :: Ψ₂) Ψ₃ H G) F)
      (fuseCut B Ω₁ Ω₂ (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) Ψ₃ H (fuseCut A Ψ₁ (Ψ₂ ++ B :: Ψ₃) Δ₁ Δ₂ G F)) := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = Δ₁.length + Δ₂.length + Ψ₁.length + Ψ₂.length + Ψ₃.length +
      Ω₁.length + Ω₂.length := ⟨_, rfl⟩
  have hL := isFusion_nestRight hF (A := A) (B := B) (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂ ++ Ψ₃ ++ Ω₁ ++ Ω₂)
    (Δ₁ := Δ₁) (Δ₂ := Δ₂) (Ψ₁' := Ω₁) (Ψ₂' := Ω₂) (Δ₁' := Ψ₁ ++ A.dual :: Ψ₂) (Δ₂' := Ψ₃)
    hFl (hGl.congr (by simp)) hHl (by simp) (T := fun v => v)
    (X₀ := L + 2) (X₁ := L + 3) (Y₀ := L + 4) (Y₁ := L + 5) (fun _ _ _ _ e => e)
    (fun u hu => by
      simp only [cutIdx, List.length_append] at hu
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [map_move_id] at hL
  have hR := isFusion_nestLeft hF (A := B) (B := A) (Ψ₁ := Ω₁) (Ψ₂ := Ω₂)
    (Δ₁ := Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) (Δ₂ := Ψ₃) (Ψ₁' := Ψ₁) (Ψ₂' := Ψ₂ ++ B :: Ψ₃) (Δ₁' := Δ₁)
    (Δ₂' := Δ₂) hHl hFl hGl (by simp) (T := fun v => v)
    (X₀ := L + 4) (X₁ := L + 5) (Y₀ := L + 2) (Y₁ := L + 3) (fun _ _ _ _ e => e)
    (fun u hu => by
      simp only [cutIdx, List.length_append] at hu
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [map_move_id] at hR
  refine bpe_of_isFusion hF hL hR (fun w => by simp only [List.mem_append]; exact or_comm)
    (perm_rot ?_ ?_ ?_)
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hGl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨
      (Ψ₁.length < j ∧ j < Ψ₁.length + 1 + Ψ₂.length) ∨ j = Ψ₁.length + 1 + Ψ₂.length ∨
      Ψ₁.length + 1 + Ψ₂.length < j) with h | h | h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hHl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ω₁.length ∨ j = Ω₁.length ∨ Ω₁.length < j) with h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hFl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h | h | h <;> addr

/-- **(2.4), `B` before `A•` in `g`, on blocks.** -/
theorem assoc_before_blocks {A B : Formula} {Δ₁ Δ₂ Ψ₁ Ψ₂ Ψ₃ Ω₁ Ω₂ : List Formula}
    {F G H : List Block} (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F)
    (hGl : HoldsLeaves ((Ψ₁ ++ B :: Ψ₂) ++ A.dual :: Ψ₃) G)
    (hHl : HoldsLeaves (Ω₁ ++ B.dual :: Ω₂) H) :
    BlocksPresEquiv
      (fuseCut A (Ψ₁ ++ Ψ₂) (Ψ₃ ++ Ω₁ ++ Ω₂) Δ₁ Δ₂ (fuseCut B Ω₁ Ω₂ Ψ₁ (Ψ₂ ++ A.dual :: Ψ₃) H G) F)
      (fuseCut B Ω₁ Ω₂ (Δ₁ ++ Δ₂ ++ Ψ₁) (Ψ₂ ++ Ψ₃) H
        (fuseCut A (Ψ₁ ++ B :: Ψ₂) Ψ₃ Δ₁ Δ₂ G F)) := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = Δ₁.length + Δ₂.length + Ψ₁.length + Ψ₂.length + Ψ₃.length +
      Ω₁.length + Ω₂.length := ⟨_, rfl⟩
  have hL := isFusion_nestRight hF (A := A) (B := B) (Ψ₁ := Ψ₁ ++ Ψ₂) (Ψ₂ := Ψ₃ ++ Ω₁ ++ Ω₂)
    (Δ₁ := Δ₁) (Δ₂ := Δ₂) (Ψ₁' := Ω₁) (Ψ₂' := Ω₂) (Δ₁' := Ψ₁) (Δ₂' := Ψ₂ ++ A.dual :: Ψ₃)
    hFl (hGl.congr (by simp)) hHl (by simp) (T := fun v => v)
    (X₀ := L + 2) (X₁ := L + 3) (Y₀ := L + 4) (Y₁ := L + 5) (fun _ _ _ _ e => e)
    (fun u hu => by
      simp only [cutIdx, List.length_append] at hu
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [map_move_id] at hL
  have hR := isFusion_nestLeft hF (A := B) (B := A) (Ψ₁ := Ω₁) (Ψ₂ := Ω₂)
    (Δ₁ := Δ₁ ++ Δ₂ ++ Ψ₁) (Δ₂ := Ψ₂ ++ Ψ₃) (Ψ₁' := Ψ₁ ++ B :: Ψ₂) (Ψ₂' := Ψ₃) (Δ₁' := Δ₁)
    (Δ₂' := Δ₂) hHl hFl hGl (by simp) (T := fun v => v)
    (X₀ := L + 4) (X₁ := L + 5) (Y₀ := L + 2) (Y₁ := L + 3) (fun _ _ _ _ e => e)
    (fun u hu => by
      simp only [cutIdx, List.length_append] at hu
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [map_move_id] at hR
  refine bpe_of_isFusion hF hL hR (fun w => by simp only [List.mem_append]; exact or_comm)
    (perm_rot ?_ ?_ ?_)
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hGl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨
      (Ψ₁.length < j ∧ j < Ψ₁.length + 1 + Ψ₂.length) ∨ j = Ψ₁.length + 1 + Ψ₂.length ∨
      Ψ₁.length + 1 + Ψ₂.length < j) with h | h | h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hHl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ω₁.length ∨ j = Ω₁.length ∨ Ω₁.length < j) with h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hFl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h | h | h <;> addr

omit hF in
/-- **Three lists, the first and the last exchanged**, given equal parts. -/
theorem perm_swap13 {α : Type} {a b c a' b' c' : List α} (ha : a = a') (hb : b = b')
    (hc : c = c') : ((a ++ b) ++ c).Perm ((c' ++ b') ++ a') := by
  subst ha hb hc
  exact List.perm_append_comm.trans ((List.perm_append_comm.append_left c).trans
    (List.Perm.of_eq (List.append_assoc c b a).symm))

omit hF in
theorem permAddr_parallelOutBA (Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃ : List Formula) :
    permAddr (ListIso.parallelOutBA Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos =
      fun v => (blockRoot 0 (Λ₁.length + Λ₂.length) (Δ₁.length + Δ₂.length) v.1, v.2) := by
  funext v
  rw [show (ListIso.parallelOutBA Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos =
      (ListIso.swap [] (Λ₁ ++ Λ₂) (Δ₁ ++ Δ₂) (Ω₁ ++ Ω₂ ++ Ω₃)).pos from rfl, permAddr_swap]
  simp only [List.length_append, List.length_nil]

omit hF in
theorem permAddr_parallelOutAB (Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃ : List Formula) :
    permAddr (ListIso.parallelOutAB Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos =
      fun v => (blockRoot 0 (Λ₁.length + Λ₂.length) (Δ₁.length + Δ₂.length) v.1, v.2) := by
  funext v
  rw [show (ListIso.parallelOutAB Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos =
      (ListIso.swap [] (Λ₁ ++ Λ₂) (Δ₁ ++ Δ₂) (Ω₁ ++ Ω₂ ++ Ω₃)).pos from rfl, permAddr_swap]
  simp only [List.length_append, List.length_nil]

omit hF in
theorem permAddr_parallelInAB (Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂ : List Formula) :
    permAddr (ListIso.parallelInAB Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos =
      fun v => (blockRoot (Δ₁.length + Δ₂.length + Δ₃.length) (Ω₁.length + Ω₂.length)
        (Ψ₁.length + Ψ₂.length) v.1, v.2) := by
  funext v
  rw [show (ListIso.parallelInAB Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos =
      (ListIso.swap (Δ₁ ++ Δ₂ ++ Δ₃) (Ω₁ ++ Ω₂) (Ψ₁ ++ Ψ₂) []).pos from rfl, permAddr_swap]
  simp only [List.length_append]

omit hF in
theorem permAddr_parallelInBA (Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂ : List Formula) :
    permAddr (ListIso.parallelInBA Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos =
      fun v => (blockRoot (Δ₁.length + Δ₂.length + Δ₃.length) (Ω₁.length + Ω₂.length)
        (Ψ₁.length + Ψ₂.length) v.1, v.2) := by
  funext v
  rw [show (ListIso.parallelInBA Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos =
      (ListIso.swap (Δ₁ ++ Δ₂ ++ Δ₃) (Ω₁ ++ Ω₂) (Ψ₁ ++ Ψ₂) []).pos from rfl, permAddr_swap]
  simp only [List.length_append]

/-- **(2.5), `B•` before `A•` in `h`, on blocks.** -/
theorem parallel_out_ba_blocks {A B : Formula} {Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃ : List Formula}
    {F G H : List Block} (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F)
    (hGl : HoldsLeaves (Λ₁ ++ B :: Λ₂) G)
    (hHl : HoldsLeaves (Ω₁ ++ B.dual :: (Ω₂ ++ A.dual :: Ω₃)) H) :
    BlocksPresEquiv
      (fuseCut A (Λ₁ ++ Λ₂ ++ Ω₁ ++ Ω₂) Ω₃ Δ₁ Δ₂ (fuseCut B Ω₁ (Ω₂ ++ A.dual :: Ω₃) Λ₁ Λ₂ H G) F)
      ((fuseCut B (Δ₁ ++ Δ₂ ++ Ω₁) (Ω₂ ++ Ω₃) Λ₁ Λ₂ (fuseCut A (Ω₁ ++ B.dual :: Ω₂) Ω₃ Δ₁ Δ₂ H F)
        G).map (Block.move (permAddr (ListIso.parallelOutBA Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos))) := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = Δ₁.length + Δ₂.length + Λ₁.length + Λ₂.length + Ω₁.length +
      Ω₂.length + Ω₃.length := ⟨_, rfl⟩
  have hL := isFusion_nestRight hF (A := A) (B := B) (Ψ₁ := Λ₁ ++ Λ₂ ++ Ω₁ ++ Ω₂) (Ψ₂ := Ω₃)
    (Δ₁ := Δ₁) (Δ₂ := Δ₂) (Ψ₁' := Ω₁) (Ψ₂' := Ω₂ ++ A.dual :: Ω₃) (Δ₁' := Λ₁) (Δ₂' := Λ₂)
    hFl hGl hHl (by simp) (T := fun v => v)
    (X₀ := L + 2) (X₁ := L + 3) (Y₀ := L + 4) (Y₁ := L + 5) (fun _ _ _ _ e => e)
    (fun u hu => by
      simp only [cutIdx, List.length_append] at hu
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [map_move_id] at hL
  have hR := isFusion_nestRight hF (A := B) (B := A) (Ψ₁ := Δ₁ ++ Δ₂ ++ Ω₁) (Ψ₂ := Ω₂ ++ Ω₃)
    (Δ₁ := Λ₁) (Δ₂ := Λ₂) (Ψ₁' := Ω₁ ++ B.dual :: Ω₂) (Ψ₂' := Ω₃) (Δ₁' := Δ₁) (Δ₂' := Δ₂)
    hGl hFl (hHl.congr (by simp)) (by simp)
    (T := permAddr (ListIso.parallelOutBA Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos)
    (X₀ := L + 4) (X₁ := L + 5) (Y₀ := L + 2) (Y₁ := L + 3)
    (fun u v hu hv e => permAddr_listIso_inj _
      (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      (by simp only [cutIdx, List.length_append] at hv ⊢; omega) e)
    (fun u hu => by
      have := permAddr_listIso_lt (ListIso.parallelOutBA Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃) (u := u)
        (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      simp only [List.length_append] at this
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [permAddr_parallelOutBA] at hR ⊢
  refine bpe_of_isFusion hF hL hR (fun w => by simp only [List.mem_append]; exact or_comm)
    (perm_swap13 ?_ ?_ ?_)
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hGl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Λ₁.length ∨ j = Λ₁.length ∨ Λ₁.length < j) with h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hHl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ω₁.length ∨ j = Ω₁.length ∨
      (Ω₁.length < j ∧ j < Ω₁.length + 1 + Ω₂.length) ∨ j = Ω₁.length + 1 + Ω₂.length ∨
      Ω₁.length + 1 + Ω₂.length < j) with h | h | h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hFl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h | h | h <;> addr

/-- **(2.5), `A•` before `B•` in `h`, on blocks.** -/
theorem parallel_out_ab_blocks {A B : Formula} {Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃ : List Formula}
    {F G H : List Block} (hFl : HoldsLeaves (Δ₁ ++ A :: Δ₂) F)
    (hGl : HoldsLeaves (Λ₁ ++ B :: Λ₂) G)
    (hHl : HoldsLeaves (Ω₁ ++ A.dual :: (Ω₂ ++ B.dual :: Ω₃)) H) :
    BlocksPresEquiv
      (fuseCut A (Λ₁ ++ Λ₂ ++ Ω₁) (Ω₂ ++ Ω₃) Δ₁ Δ₂ (fuseCut B (Ω₁ ++ A.dual :: Ω₂) Ω₃ Λ₁ Λ₂ H G) F)
      ((fuseCut B (Δ₁ ++ Δ₂ ++ Ω₁ ++ Ω₂) Ω₃ Λ₁ Λ₂ (fuseCut A Ω₁ (Ω₂ ++ B.dual :: Ω₃) Δ₁ Δ₂ H F)
        G).map (Block.move (permAddr (ListIso.parallelOutAB Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos))) := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = Δ₁.length + Δ₂.length + Λ₁.length + Λ₂.length + Ω₁.length +
      Ω₂.length + Ω₃.length := ⟨_, rfl⟩
  have hL := isFusion_nestRight hF (A := A) (B := B) (Ψ₁ := Λ₁ ++ Λ₂ ++ Ω₁) (Ψ₂ := Ω₂ ++ Ω₃)
    (Δ₁ := Δ₁) (Δ₂ := Δ₂) (Ψ₁' := Ω₁ ++ A.dual :: Ω₂) (Ψ₂' := Ω₃) (Δ₁' := Λ₁) (Δ₂' := Λ₂)
    hFl hGl (hHl.congr (by simp)) (by simp) (T := fun v => v)
    (X₀ := L + 2) (X₁ := L + 3) (Y₀ := L + 4) (Y₁ := L + 5) (fun _ _ _ _ e => e)
    (fun u hu => by
      simp only [cutIdx, List.length_append] at hu
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [map_move_id] at hL
  have hR := isFusion_nestRight hF (A := B) (B := A) (Ψ₁ := Δ₁ ++ Δ₂ ++ Ω₁ ++ Ω₂) (Ψ₂ := Ω₃)
    (Δ₁ := Λ₁) (Δ₂ := Λ₂) (Ψ₁' := Ω₁) (Ψ₂' := Ω₂ ++ B.dual :: Ω₃) (Δ₁' := Δ₁) (Δ₂' := Δ₂)
    hGl hFl hHl (by simp)
    (T := permAddr (ListIso.parallelOutAB Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃).pos)
    (X₀ := L + 4) (X₁ := L + 5) (Y₀ := L + 2) (Y₁ := L + 3)
    (fun u v hu hv e => permAddr_listIso_inj _
      (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      (by simp only [cutIdx, List.length_append] at hv ⊢; omega) e)
    (fun u hu => by
      have := permAddr_listIso_lt (ListIso.parallelOutAB Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃) (u := u)
        (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      simp only [List.length_append] at this
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [permAddr_parallelOutAB] at hR ⊢
  refine bpe_of_isFusion hF hL hR (fun w => by simp only [List.mem_append]; exact or_comm)
    (perm_swap13 ?_ ?_ ?_)
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hGl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Λ₁.length ∨ j = Λ₁.length ∨ Λ₁.length < j) with h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hHl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ω₁.length ∨ j = Ω₁.length ∨
      (Ω₁.length < j ∧ j < Ω₁.length + 1 + Ω₂.length) ∨ j = Ω₁.length + 1 + Ω₂.length ∨
      Ω₁.length + 1 + Ω₂.length < j) with h | h | h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hFl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨ Δ₁.length < j) with h | h | h <;> addr

/-- **(2.6), `A` before `B` in `f`, on blocks.** -/
theorem parallel_in_ab_blocks {A B : Formula} {Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂ : List Formula}
    {F G H : List Block} (hFl : HoldsLeaves (Δ₁ ++ A :: (Δ₂ ++ B :: Δ₃)) F)
    (hGl : HoldsLeaves (Ψ₁ ++ A.dual :: Ψ₂) G)
    (hHl : HoldsLeaves (Ω₁ ++ B.dual :: Ω₂) H) :
    BlocksPresEquiv
      (fuseCut B Ω₁ Ω₂ (Δ₁ ++ Δ₂) (Δ₃ ++ Ψ₁ ++ Ψ₂) H (fuseCut A Ψ₁ Ψ₂ Δ₁ (Δ₂ ++ B :: Δ₃) G F))
      ((fuseCut A Ψ₁ Ψ₂ Δ₁ (Δ₂ ++ Δ₃ ++ Ω₁ ++ Ω₂) G (fuseCut B Ω₁ Ω₂ (Δ₁ ++ A :: Δ₂) Δ₃ H F)).map
        (Block.move (permAddr (ListIso.parallelInAB Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos))) := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = Δ₁.length + Δ₂.length + Δ₃.length + Ψ₁.length + Ψ₂.length +
      Ω₁.length + Ω₂.length := ⟨_, rfl⟩
  have hL := isFusion_nestLeft hF (A := B) (B := A) (Ψ₁ := Ω₁) (Ψ₂ := Ω₂)
    (Δ₁ := Δ₁ ++ Δ₂) (Δ₂ := Δ₃ ++ Ψ₁ ++ Ψ₂) (Ψ₁' := Ψ₁) (Ψ₂' := Ψ₂) (Δ₁' := Δ₁)
    (Δ₂' := Δ₂ ++ B :: Δ₃) hHl hFl hGl (by simp) (T := fun v => v)
    (X₀ := L + 4) (X₁ := L + 5) (Y₀ := L + 2) (Y₁ := L + 3) (fun _ _ _ _ e => e)
    (fun u hu => by
      simp only [cutIdx, List.length_append] at hu
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [map_move_id] at hL
  have hR := isFusion_nestLeft hF (A := A) (B := B) (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂)
    (Δ₁ := Δ₁) (Δ₂ := Δ₂ ++ Δ₃ ++ Ω₁ ++ Ω₂) (Ψ₁' := Ω₁) (Ψ₂' := Ω₂) (Δ₁' := Δ₁ ++ A :: Δ₂)
    (Δ₂' := Δ₃) hGl (hFl.congr (by simp)) hHl (by simp)
    (T := permAddr (ListIso.parallelInAB Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos)
    (X₀ := L + 2) (X₁ := L + 3) (Y₀ := L + 4) (Y₁ := L + 5)
    (fun u v hu hv e => permAddr_listIso_inj _
      (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      (by simp only [cutIdx, List.length_append] at hv ⊢; omega) e)
    (fun u hu => by
      have := permAddr_listIso_lt (ListIso.parallelInAB Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂) (u := u)
        (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      simp only [List.length_append] at this
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [permAddr_parallelInAB] at hR ⊢
  refine bpe_of_isFusion hF hL hR (fun w => by simp only [List.mem_append]; exact or_comm)
    (perm_swap23 ?_ ?_ ?_)
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hFl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨
      (Δ₁.length < j ∧ j < Δ₁.length + 1 + Δ₂.length) ∨ j = Δ₁.length + 1 + Δ₂.length ∨
      Δ₁.length + 1 + Δ₂.length < j) with h | h | h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hGl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨ Ψ₁.length < j) with h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hHl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ω₁.length ∨ j = Ω₁.length ∨ Ω₁.length < j) with h | h | h <;> addr

/-- **(2.6), `B` before `A` in `f`, on blocks.** -/
theorem parallel_in_ba_blocks {A B : Formula} {Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂ : List Formula}
    {F G H : List Block} (hFl : HoldsLeaves (Δ₁ ++ B :: (Δ₂ ++ A :: Δ₃)) F)
    (hGl : HoldsLeaves (Ψ₁ ++ A.dual :: Ψ₂) G)
    (hHl : HoldsLeaves (Ω₁ ++ B.dual :: Ω₂) H) :
    BlocksPresEquiv
      (fuseCut B Ω₁ Ω₂ Δ₁ (Δ₂ ++ Δ₃ ++ Ψ₁ ++ Ψ₂) H (fuseCut A Ψ₁ Ψ₂ (Δ₁ ++ B :: Δ₂) Δ₃ G F))
      ((fuseCut A Ψ₁ Ψ₂ (Δ₁ ++ Δ₂) (Δ₃ ++ Ω₁ ++ Ω₂) G (fuseCut B Ω₁ Ω₂ Δ₁ (Δ₂ ++ A :: Δ₃) H F)).map
        (Block.move (permAddr (ListIso.parallelInBA Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos))) := by
  obtain ⟨L, hLdef⟩ : ∃ L, L = Δ₁.length + Δ₂.length + Δ₃.length + Ψ₁.length + Ψ₂.length +
      Ω₁.length + Ω₂.length := ⟨_, rfl⟩
  have hL := isFusion_nestLeft hF (A := B) (B := A) (Ψ₁ := Ω₁) (Ψ₂ := Ω₂)
    (Δ₁ := Δ₁) (Δ₂ := Δ₂ ++ Δ₃ ++ Ψ₁ ++ Ψ₂) (Ψ₁' := Ψ₁) (Ψ₂' := Ψ₂) (Δ₁' := Δ₁ ++ B :: Δ₂)
    (Δ₂' := Δ₃) hHl (hFl.congr (by simp)) hGl (by simp) (T := fun v => v)
    (X₀ := L + 4) (X₁ := L + 5) (Y₀ := L + 2) (Y₁ := L + 3) (fun _ _ _ _ e => e)
    (fun u hu => by
      simp only [cutIdx, List.length_append] at hu
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [map_move_id] at hL
  have hR := isFusion_nestLeft hF (A := A) (B := B) (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂)
    (Δ₁ := Δ₁ ++ Δ₂) (Δ₂ := Δ₃ ++ Ω₁ ++ Ω₂) (Ψ₁' := Ω₁) (Ψ₂' := Ω₂) (Δ₁' := Δ₁)
    (Δ₂' := Δ₂ ++ A :: Δ₃) hGl hFl hHl (by simp)
    (T := permAddr (ListIso.parallelInBA Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂).pos)
    (X₀ := L + 2) (X₁ := L + 3) (Y₀ := L + 4) (Y₁ := L + 5)
    (fun u v hu hv e => permAddr_listIso_inj _
      (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      (by simp only [cutIdx, List.length_append] at hv ⊢; omega) e)
    (fun u hu => by
      have := permAddr_listIso_lt (ListIso.parallelInBA Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂) (u := u)
        (by simp only [cutIdx, List.length_append] at hu ⊢; omega)
      simp only [List.length_append] at this
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [permAddr_parallelInBA] at hR ⊢
  refine bpe_of_isFusion hF hL hR (fun w => by simp only [List.mem_append]; exact or_comm)
    (perm_swap23 ?_ ?_ ?_)
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hFl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨
      (Δ₁.length < j ∧ j < Δ₁.length + 1 + Δ₂.length) ∨ j = Δ₁.length + 1 + Δ₂.length ∨
      Δ₁.length + 1 + Δ₂.length < j) with h | h | h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hGl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨ Ψ₁.length < j) with h | h | h <;> addr
  · refine map_move_congr fun ⟨j, π⟩ hu => ?_
    have hj := hHl.lt hu
    simp only [List.length_append, List.length_cons] at hj
    simp only [cutIdx, List.length_append, List.length_cons]
    rcases (by omega : j < Ω₁.length ∨ j = Ω₁.length ∨ Ω₁.length < j) with h | h | h <;> addr

end Associativity

end FusionClosure

/-! ## The laws of `NetP`: equivariance, composites, units -/


section NetPLaws

variable (hW : CellNets.WitnessOrthogonal) (hC : FuseClosed) (hA : ActClosed) (hF : FusionLaws)

/-- **Equivariance (2.7) in `NetP`.** -/
theorem compP_equivariance (A : Formula) {Δ₁ Δ₂ Δ₁' Δ₂' Ψ₁ Ψ₂ Ψ₁' Ψ₂' : List Formula}
    (σ : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁' ++ A :: Δ₂'))
    (ρ : ListIso (Ψ₁ ++ A.dual :: Ψ₂) (Ψ₁' ++ A.dual :: Ψ₂'))
    (hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length))
    (hρ : ρ.pos[Ψ₁.length]? = some (A.dual, Ψ₁'.length))
    (f : NetP (Δ₁ ++ A :: Δ₂)) (g : NetP (Ψ₁ ++ A.dual :: Ψ₂)) :
    compP hC hF A (actP hA hF ρ g) (actP hA hF σ f) =
      actP hA hF (ListIso.cutSum σ ρ hσ hρ) (compP hC hF A g f) := by
  induction f using NetP.ind with | h f => ?_
  induction g using NetP.ind with | h g => ?_
  refine NetP.mk_eq_iff.2 (stars_of_blk hF ?_)
  refine hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _) ?_
  refine hF.presEquiv_trans _ _ _ (fuseCut_congr hF (blk_act hA hF ρ g) (blk_act hA hF σ f)) ?_
  refine hF.presEquiv_trans _ _ _ (equivariance_blocks hF σ ρ hσ hρ (holdsLeaves_cells f)
    (holdsLeaves_cells g)) ?_
  refine hF.presEquiv_symm _ _ (hF.presEquiv_trans _ _ _ (blk_act hA hF _ _) ?_)
  exact bpe_map_move _ (blk_fuse hC hF g f)

/-- **The clause on composites in `NetP`.** -/
theorem compP_composites (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (g : NetP (Ψ₁ ++ A.dual :: Ψ₂)) (f : NetP (Δ₁ ++ A :: Δ₂)) :
    compP hC hF A g f = actP hA hF (ListIso.composites Δ₁ Δ₂ Ψ₁ Ψ₂)
      (compP hC hF A.dual (actP hA hF (ListIso.ofEq (Γ' := Δ₁ ++ A.dual.dual :: Δ₂)
        (by rw [Formula.dual_dual A])) f) g) := by
  induction f using NetP.ind with | h f => ?_
  induction g using NetP.ind with | h g => ?_
  refine NetP.mk_eq_iff.2 (stars_of_blk hF ?_)
  refine hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _) ?_
  refine hF.presEquiv_trans _ _ _ (composites_blocks hF (holdsLeaves_cells f)
    (holdsLeaves_cells g)) ?_
  refine hF.presEquiv_symm _ _ (hF.presEquiv_trans _ _ _ (blk_act hA hF _ _) ?_)
  refine bpe_map_move _ (hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _) ?_)
  exact fuseCut_congr hF (blk_act_ofEq hA hF _ f) (hF.presEquiv_refl _)

/-- **The left unit law in `NetP`**, at every position of the cut entry. -/
theorem compP_unit_left (A : Formula) {Δ₁ Δ₂ : List Formula} (f : NetP (Δ₁ ++ A :: Δ₂)) :
    compP hC hF A (Ψ₁ := [A]) (Ψ₂ := []) (identP hW A) f =
      actP hA hF (ListIso.unitLeft Δ₁ Δ₂ A) f := by
  induction f using NetP.ind with | h f => ?_
  refine NetP.mk_eq_iff.2 (stars_of_blk hF ?_)
  refine hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _) ?_
  refine hF.presEquiv_trans _ _ _ (unit_left_blocks hF f (hF.presEquiv_symm _ _
    (blocks_cells hF (pe_refl _)))) ?_
  exact hF.presEquiv_symm _ _ (blk_act hA hF _ _)

/-- **The right unit law in `NetP`**, at every position of the cut entry. -/
theorem compP_unit_right (A : Formula) {Ψ₁ Ψ₂ : List Formula} (f : NetP (Ψ₁ ++ A.dual :: Ψ₂)) :
    compP hC hF A (Δ₁ := []) (Δ₂ := [A.dual]) f (identP hW A) =
      actP hA hF (ListIso.unitRight Ψ₁ Ψ₂ A.dual) f := by
  induction f using NetP.ind with | h f => ?_
  refine NetP.mk_eq_iff.2 (stars_of_blk hF ?_)
  refine hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _) ?_
  refine hF.presEquiv_trans _ _ _ (unit_right_blocks hF f (hF.presEquiv_symm _ _
    (blocks_cells hF (pe_refl _)))) ?_
  exact hF.presEquiv_symm _ _ (blk_act hA hF _ _)

/-- **(2.4) in `NetP`, `B` after `A•` in `g`.** -/
theorem compP_assoc_after (A B : Formula) {Δ₁ Δ₂ Ψ₁ Ψ₂ Ψ₃ Ω₁ Ω₂ : List Formula}
    (x : NetP (Δ₁ ++ A :: Δ₂)) (y : NetP (Ψ₁ ++ A.dual :: (Ψ₂ ++ B :: Ψ₃)))
    (z : NetP (Ω₁ ++ B.dual :: Ω₂)) :
    compP hC hF A (actP hA hF (ListIso.ofEq (Γ' := Ψ₁ ++ A.dual :: (Ψ₂ ++ Ψ₃ ++ Ω₁ ++ Ω₂))
        (by simp)) (compP hC hF B z (actP hA hF (ListIso.ofEq
          (Γ' := (Ψ₁ ++ A.dual :: Ψ₂) ++ B :: Ψ₃) (by simp)) y))) x =
      actP hA hF (ListIso.ofEq (by simp))
        (compP hC hF B z (actP hA hF (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) ++ B :: Ψ₃)
          (by simp)) (compP hC hF A y x))) := by
  induction x using NetP.ind with | h f => ?_
  induction y using NetP.ind with | h g => ?_
  induction z using NetP.ind with | h k => ?_
  refine NetP.mk_eq_iff.2 (stars_of_blk hF ?_)
  refine hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _) ?_
  refine hF.presEquiv_trans _ _ _ (fuseCut_congr hF (hF.presEquiv_trans _ _ _
    (blk_act_ofEq hA hF _ _) (hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _)
      (fuseCut_congr hF (hF.presEquiv_refl _) (blk_act_ofEq hA hF _ _))))
    (hF.presEquiv_refl _)) ?_
  refine hF.presEquiv_trans _ _ _ (assoc_after_blocks hF (holdsLeaves_cells f)
    (holdsLeaves_cells g) (holdsLeaves_cells k)) ?_
  refine hF.presEquiv_symm _ _ (hF.presEquiv_trans _ _ _ (blk_act_ofEq hA hF _ _) ?_)
  refine hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _) ?_
  exact fuseCut_congr hF (hF.presEquiv_refl _) (hF.presEquiv_trans _ _ _
    (blk_act_ofEq hA hF _ _) (blk_fuse hC hF _ _))

/-- **(2.4) in `NetP`, `B` before `A•` in `g`.** -/
theorem compP_assoc_before (A B : Formula) {Δ₁ Δ₂ Ψ₁ Ψ₂ Ψ₃ Ω₁ Ω₂ : List Formula}
    (x : NetP (Δ₁ ++ A :: Δ₂)) (y : NetP ((Ψ₁ ++ B :: Ψ₂) ++ A.dual :: Ψ₃))
    (z : NetP (Ω₁ ++ B.dual :: Ω₂)) :
    compP hC hF A (actP hA hF (ListIso.ofEq (Γ' := (Ψ₁ ++ Ψ₂) ++ A.dual :: (Ψ₃ ++ Ω₁ ++ Ω₂))
        (by simp)) (compP hC hF B z (actP hA hF (ListIso.ofEq
          (Γ' := Ψ₁ ++ B :: (Ψ₂ ++ A.dual :: Ψ₃)) (by simp)) y))) x =
      actP hA hF (ListIso.ofEq (by simp))
        (compP hC hF B z (actP hA hF (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂ ++ Ψ₁) ++ B :: (Ψ₂ ++ Ψ₃))
          (by simp)) (compP hC hF A y x))) := by
  induction x using NetP.ind with | h f => ?_
  induction y using NetP.ind with | h g => ?_
  induction z using NetP.ind with | h k => ?_
  refine NetP.mk_eq_iff.2 (stars_of_blk hF ?_)
  refine hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _) ?_
  refine hF.presEquiv_trans _ _ _ (fuseCut_congr hF (hF.presEquiv_trans _ _ _
    (blk_act_ofEq hA hF _ _) (hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _)
      (fuseCut_congr hF (hF.presEquiv_refl _) (blk_act_ofEq hA hF _ _))))
    (hF.presEquiv_refl _)) ?_
  refine hF.presEquiv_trans _ _ _ (assoc_before_blocks hF (holdsLeaves_cells f)
    (holdsLeaves_cells g) (holdsLeaves_cells k)) ?_
  refine hF.presEquiv_symm _ _ (hF.presEquiv_trans _ _ _ (blk_act_ofEq hA hF _ _) ?_)
  refine hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _) ?_
  exact fuseCut_congr hF (hF.presEquiv_refl _) (hF.presEquiv_trans _ _ _
    (blk_act_ofEq hA hF _ _) (blk_fuse hC hF _ _))

/-- **(2.5) in `NetP`, `B•` before `A•` in `h`.** -/
theorem compP_parallel_out_ba (A B : Formula) {Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃ : List Formula}
    (x : NetP (Δ₁ ++ A :: Δ₂)) (y : NetP (Λ₁ ++ B :: Λ₂))
    (z : NetP (Ω₁ ++ B.dual :: (Ω₂ ++ A.dual :: Ω₃))) :
    compP hC hF A (actP hA hF (ListIso.ofEq (Γ' := (Λ₁ ++ Λ₂ ++ Ω₁ ++ Ω₂) ++ A.dual :: Ω₃)
        (by simp)) (compP hC hF B z y)) x =
      actP hA hF (ListIso.parallelOutBA Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃)
        (compP hC hF B (actP hA hF (ListIso.ofEq
          (Γ' := (Δ₁ ++ Δ₂ ++ Ω₁) ++ B.dual :: (Ω₂ ++ Ω₃)) (by simp))
          (compP hC hF A (actP hA hF (ListIso.ofEq
            (Γ' := (Ω₁ ++ B.dual :: Ω₂) ++ A.dual :: Ω₃) (by simp)) z) x)) y) := by
  induction x using NetP.ind with | h f => ?_
  induction y using NetP.ind with | h g => ?_
  induction z using NetP.ind with | h k => ?_
  refine NetP.mk_eq_iff.2 (stars_of_blk hF ?_)
  refine hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _) ?_
  refine hF.presEquiv_trans _ _ _ (fuseCut_congr hF (hF.presEquiv_trans _ _ _
    (blk_act_ofEq hA hF _ _) (blk_fuse hC hF _ _)) (hF.presEquiv_refl _)) ?_
  refine hF.presEquiv_trans _ _ _ (parallel_out_ba_blocks hF (holdsLeaves_cells f)
    (holdsLeaves_cells g) (holdsLeaves_cells k)) ?_
  refine hF.presEquiv_symm _ _ (hF.presEquiv_trans _ _ _ (blk_act hA hF _ _) ?_)
  refine bpe_map_move _ (hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _) ?_)
  refine fuseCut_congr hF (hF.presEquiv_trans _ _ _ (blk_act_ofEq hA hF _ _)
    (hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _) ?_)) (hF.presEquiv_refl _)
  exact fuseCut_congr hF (blk_act_ofEq hA hF _ _) (hF.presEquiv_refl _)

/-- **(2.5) in `NetP`, `A•` before `B•` in `h`.** -/
theorem compP_parallel_out_ab (A B : Formula) {Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃ : List Formula}
    (x : NetP (Δ₁ ++ A :: Δ₂)) (y : NetP (Λ₁ ++ B :: Λ₂))
    (z : NetP (Ω₁ ++ A.dual :: (Ω₂ ++ B.dual :: Ω₃))) :
    compP hC hF A (actP hA hF (ListIso.ofEq (Γ' := (Λ₁ ++ Λ₂ ++ Ω₁) ++ A.dual :: (Ω₂ ++ Ω₃))
        (by simp)) (compP hC hF B (actP hA hF (ListIso.ofEq
          (Γ' := (Ω₁ ++ A.dual :: Ω₂) ++ B.dual :: Ω₃) (by simp)) z) y)) x =
      actP hA hF (ListIso.parallelOutAB Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃)
        (compP hC hF B (actP hA hF (ListIso.ofEq
          (Γ' := (Δ₁ ++ Δ₂ ++ Ω₁ ++ Ω₂) ++ B.dual :: Ω₃) (by simp))
          (compP hC hF A z x)) y) := by
  induction x using NetP.ind with | h f => ?_
  induction y using NetP.ind with | h g => ?_
  induction z using NetP.ind with | h k => ?_
  refine NetP.mk_eq_iff.2 (stars_of_blk hF ?_)
  refine hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _) ?_
  refine hF.presEquiv_trans _ _ _ (fuseCut_congr hF (hF.presEquiv_trans _ _ _
    (blk_act_ofEq hA hF _ _) (hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _)
      (fuseCut_congr hF (blk_act_ofEq hA hF _ _) (hF.presEquiv_refl _))))
    (hF.presEquiv_refl _)) ?_
  refine hF.presEquiv_trans _ _ _ (parallel_out_ab_blocks hF (holdsLeaves_cells f)
    (holdsLeaves_cells g) (holdsLeaves_cells k)) ?_
  refine hF.presEquiv_symm _ _ (hF.presEquiv_trans _ _ _ (blk_act hA hF _ _) ?_)
  refine bpe_map_move _ (hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _) ?_)
  exact fuseCut_congr hF (hF.presEquiv_trans _ _ _ (blk_act_ofEq hA hF _ _)
    (blk_fuse hC hF _ _)) (hF.presEquiv_refl _)

/-- **(2.6) in `NetP`, `A` before `B` in `f`.** -/
theorem compP_parallel_in_ab (A B : Formula) {Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂ : List Formula}
    (x : NetP (Δ₁ ++ A :: (Δ₂ ++ B :: Δ₃))) (y : NetP (Ψ₁ ++ A.dual :: Ψ₂))
    (z : NetP (Ω₁ ++ B.dual :: Ω₂)) :
    compP hC hF B z (actP hA hF (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂) ++ B :: (Δ₃ ++ Ψ₁ ++ Ψ₂))
        (by simp)) (compP hC hF A y x)) =
      actP hA hF (ListIso.parallelInAB Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂)
        (compP hC hF A y (actP hA hF (ListIso.ofEq (Γ' := Δ₁ ++ A :: (Δ₂ ++ Δ₃ ++ Ω₁ ++ Ω₂))
          (by simp)) (compP hC hF B z (actP hA hF (ListIso.ofEq
            (Γ' := (Δ₁ ++ A :: Δ₂) ++ B :: Δ₃) (by simp)) x)))) := by
  induction x using NetP.ind with | h f => ?_
  induction y using NetP.ind with | h g => ?_
  induction z using NetP.ind with | h k => ?_
  refine NetP.mk_eq_iff.2 (stars_of_blk hF ?_)
  refine hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _) ?_
  refine hF.presEquiv_trans _ _ _ (fuseCut_congr hF (hF.presEquiv_refl _)
    (hF.presEquiv_trans _ _ _ (blk_act_ofEq hA hF _ _) (blk_fuse hC hF _ _))) ?_
  refine hF.presEquiv_trans _ _ _ (parallel_in_ab_blocks hF (holdsLeaves_cells f)
    (holdsLeaves_cells g) (holdsLeaves_cells k)) ?_
  refine hF.presEquiv_symm _ _ (hF.presEquiv_trans _ _ _ (blk_act hA hF _ _) ?_)
  refine bpe_map_move _ (hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _) ?_)
  refine fuseCut_congr hF (hF.presEquiv_refl _) (hF.presEquiv_trans _ _ _
    (blk_act_ofEq hA hF _ _) (hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _) ?_))
  exact fuseCut_congr hF (hF.presEquiv_refl _) (blk_act_ofEq hA hF _ _)

/-- **(2.6) in `NetP`, `B` before `A` in `f`.** -/
theorem compP_parallel_in_ba (A B : Formula) {Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂ : List Formula}
    (x : NetP (Δ₁ ++ B :: (Δ₂ ++ A :: Δ₃))) (y : NetP (Ψ₁ ++ A.dual :: Ψ₂))
    (z : NetP (Ω₁ ++ B.dual :: Ω₂)) :
    compP hC hF B z (actP hA hF (ListIso.ofEq (Γ' := Δ₁ ++ B :: (Δ₂ ++ Δ₃ ++ Ψ₁ ++ Ψ₂))
        (by simp)) (compP hC hF A y (actP hA hF (ListIso.ofEq
          (Γ' := (Δ₁ ++ B :: Δ₂) ++ A :: Δ₃) (by simp)) x))) =
      actP hA hF (ListIso.parallelInBA Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂)
        (compP hC hF A y (actP hA hF (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂) ++ A :: (Δ₃ ++ Ω₁ ++ Ω₂))
          (by simp)) (compP hC hF B z x))) := by
  induction x using NetP.ind with | h f => ?_
  induction y using NetP.ind with | h g => ?_
  induction z using NetP.ind with | h k => ?_
  refine NetP.mk_eq_iff.2 (stars_of_blk hF ?_)
  refine hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _) ?_
  refine hF.presEquiv_trans _ _ _ (fuseCut_congr hF (hF.presEquiv_refl _)
    (hF.presEquiv_trans _ _ _ (blk_act_ofEq hA hF _ _) (hF.presEquiv_trans _ _ _
      (blk_fuse hC hF _ _) (fuseCut_congr hF (hF.presEquiv_refl _) (blk_act_ofEq hA hF _ _)))))
    ?_
  refine hF.presEquiv_trans _ _ _ (parallel_in_ba_blocks hF (holdsLeaves_cells f)
    (holdsLeaves_cells g) (holdsLeaves_cells k)) ?_
  refine hF.presEquiv_symm _ _ (hF.presEquiv_trans _ _ _ (blk_act hA hF _ _) ?_)
  refine bpe_map_move _ (hF.presEquiv_trans _ _ _ (blk_fuse hC hF _ _) ?_)
  exact fuseCut_congr hF (hF.presEquiv_refl _) (hF.presEquiv_trans _ _ _
    (blk_act_ofEq hA hF _ _) (blk_fuse hC hF _ _))

end NetPLaws

/-! ## The static `∗`-polycategory with units, and its transfer to `DerivE` -/

section Structure

/-- **The G-nets up to presentation, with static composition, relocation and the static
identities, satisfy Shulman's Definition 7.2 for `X = {0} × N` with units**, statically: every law
from the laws of fusion (P1), with closure of fusion and of relocation as hypotheses. -/
theorem netP_rightStarUnits (hW : CellNets.WitnessOrthogonal) (hC : FuseClosed) (hA : ActClosed)
    (hF : FusionLaws) :
    RightStarPolycategoryUnits Formula.dual NetP (actP hA hF) (compP hC hF) (identP hW) where
  dual_dual := Formula.dual_dual
  act_refl := actP_refl hA hF
  act_trans := actP_trans hA hF
  composites := fun A _ _ _ _ g f => compP_composites hC hA hF A g f
  assoc_after := fun A B _ _ _ _ _ _ _ f g h => compP_assoc_after hC hA hF A B f g h
  assoc_before := fun A B _ _ _ _ _ _ _ f g h => compP_assoc_before hC hA hF A B f g h
  parallel_out_ba := fun A B _ _ _ _ _ _ _ f g h => compP_parallel_out_ba hC hA hF A B f g h
  parallel_out_ab := fun A B _ _ _ _ _ _ _ f g h => compP_parallel_out_ab hC hA hF A B f g h
  parallel_in_ab := fun A B _ _ _ _ _ _ _ f g h => compP_parallel_in_ab hC hA hF A B f g h
  parallel_in_ba := fun A B _ _ _ _ _ _ _ f g h => compP_parallel_in_ba hC hA hF A B f g h
  equivariance := fun A _ _ _ _ _ _ _ _ σ ρ hσ hρ f g =>
    compP_equivariance hC hA hF A σ ρ hσ hρ f g
  unit_left := fun A _ _ f => compP_unit_left hW hC hA hF A f
  unit_right := fun A _ _ f => compP_unit_right hW hC hA hF A f

/-- **The cut-free G-derivations up to `GDeriv.Equiv`, with composition by cut elimination
(`compDS`), satisfy Definition 7.2 with units**, transferred from `NetP` along the static
bijection (`derivIsoS`). Nothing executes. -/
theorem derivArrowsS_rightStarUnits (hW : CellNets.WitnessOrthogonal) (hC : FuseClosed)
    (hA : ActClosed) (hF : FusionLaws) (hSC : StepsCutFormNetStmt) :
    RightStarPolycategoryUnits Formula.dual DerivE actD compDS identD where
  toRightStarPolycategory :=
    (netP_rightStarUnits hW hC hA hF).toRightStarPolycategory.of_surjective
      (derivIsoS hW hC hA hF hSC).invFun (fun b => ⟨_, (derivIsoS hW hC hA hF hSC).left_inv b⟩)
      (fun σ a => ((derivIsoS hW hC hA hF hSC).inv_act σ a).symm)
      (fun A _ _ _ _ g f => ((derivIsoS hW hC hA hF hSC).inv_comp A g f).symm)
  unit_left := fun A _ _ b => by
    obtain ⟨a, rfl⟩ : ∃ a, (derivIsoS hW hC hA hF hSC).invFun a = b :=
      ⟨_, (derivIsoS hW hC hA hF hSC).left_inv b⟩
    have e := congrArg (derivIsoS hW hC hA hF hSC).invFun
      ((netP_rightStarUnits hW hC hA hF).unit_left A a)
    rwa [(derivIsoS hW hC hA hF hSC).inv_comp, (derivIsoS hW hC hA hF hSC).inv_act,
      (derivIsoS hW hC hA hF hSC).inv_ident] at e
  unit_right := fun A _ _ b => by
    obtain ⟨a, rfl⟩ : ∃ a, (derivIsoS hW hC hA hF hSC).invFun a = b :=
      ⟨_, (derivIsoS hW hC hA hF hSC).left_inv b⟩
    have e := congrArg (derivIsoS hW hC hA hF hSC).invFun
      ((netP_rightStarUnits hW hC hA hF).unit_right A a)
    rwa [(derivIsoS hW hC hA hF hSC).inv_comp, (derivIsoS hW hC hA hF hSC).inv_act,
      (derivIsoS hW hC hA hF hSC).inv_ident] at e

end Structure

end TranscendentalSyntax.MLL.ProbeMultiplicative
