import Experiments.LocalisedStellar.StaticFusionLaws
import Experiments.LocalisedStellar.GCutReductions
import Experiments.LocalisedStellar.GExchangeWords
import Experiments.LocalisedStellar.GCellDerivations

/-!
# The localised stellar model: the static net of a G-derivation with cuts

**The static net** (`GDeriv.staticBlocks`, `GDeriv.staticNet`) has the clauses of the net
`GDeriv.blocks` for the axioms, `⅋`, `⊗` and exchanges, and static fusion at each cut: the cut of
`d` and `d'` is `fuseCut A [] Δ [] Γ d'.staticBlocks d.staticBlocks`, as `cutHom` composes. It is
defined by structural recursion on the derivation, with no reduction, no normal form and no
correctness. It is the static net of a derivation with cuts; the cut branch of `GDeriv.blocks` is a
placeholder and is never read for one.
- On a cut-free derivation it is the net, literally (`GDeriv.staticBlocks_eq_blocks`).
- It holds only leaves of the conclusion (`GDeriv.staticBlocks_leaf`), so its addresses are below
  the roots (`GDeriv.staticBlocks_hold_lt`).
- An exchange word moves its roots by the word's permutation (`GDeriv.staticBlocks_exchWord`), and
  the cut-form's static net is the static fusion of the operands' static nets, literally
  (`GDeriv.staticBlocks_cutForm`).

**S = C at the axioms** (`axAx_staticBlocks`): the merged axiom's block presents the static fusion
of the two axiom blocks along the cut. The atomic law (F5) applies to the two named axiom blocks,
its merge is the block of `cutMerge` literally (`blockMerge_entryBlocks`), and uniqueness
concludes.

**The key cases** (`staticBlocks_tensorPar`, `staticBlocks_parTensor`). The reduct cuts the two
components in turn; the redex cuts their tensor or par once, along the same leaves
(`cutWires_tensor`, `cutWires_par`). The reduct's static net is a fusion of the redex's inputs
along the redex's wires, and uniqueness concludes.
- The outer cut's interface is renamed to the redex's interface routes on its side, with the output
  unchanged (F7, `isFusion_cutAt_bound`, with `prefixAt`).
- The inner cut is pushed under the outer naming (F3, `isFusion_cutAt_push`). Its interface is first
  sent to the redex's interface routes on the other side (`freshen`), never through the outer
  naming: a nested cut's interface index can equal an outer root (in `⊗` against `⅋` with
  `Γ = []`, the inner index is the outer right interface root).
- The premise outside the inner cut is inert for the inner wires (F4), and the two fusions compose
  (F2), the wire ends distinct because the redex's are (`endsNodup_cutWires_of_root_ne`).
- The root computations are lemmas over the lengths only, decided region by region (the local
  tactic `addr`).

**Preservation** (`GDeriv.CutRed.staticBlocks`, `GDeriv.Step.staticBlocks`,
`GDeriv.Steps.staticBlocks`): every rule keeps the static net up to presentation, with no
correctness hypothesis.
- The exchanges and the commutations below the cut push one injective relocation into the reduct's
  cut (F3): the exchange of the conclusion (`staticBlocks_exchL`, `staticBlocks_exchR`),
  `parAddr` (`staticBlocks_parL`), `tensorAddrR` (`staticBlocks_tensorLR`), or the front word, the
  rule and the back word of a rule at a position (`staticBlocks_parR`, `staticBlocks_tensorRR`).
  Each already sends the inner interface to the redex's, so no freshening is needed there. The
  untouched `⊗` premise is inert (F4), and F1 reorders.
- An exchange moving the cut formula only moves the cut position (`staticBlocks_exchLCut`,
  `staticBlocks_exchRCut`): the two cuts have the same inputs.
- In `staticBlocks_tensorLL` and `staticBlocks_tensorRL` the untouched premise's roots meet the
  inner cut's index, so the inner interface is freshened straight to the redex's before F3 and F4.
  Only these two rules and the two key cases need the freshening.
- In context, the static net is compositional (map and append for `⅋`, `⊗` and exchanges); at a cut,
  a change of presentation of an operand carries through the fusion (F1′ and uniqueness,
  `presEquiv_fuseBlocks_congr`).

**S = C** (`steps_cutForm_net`): the net of a cut-free reduct of the cut-form presents the static
fusion `fuseCut` of the operands' nets (`GDeriv.staticBlocks_cutForm`, three times
`GDeriv.staticBlocks_eq_blocks`, and F0).

**The laws** are `fusionLaws`, which takes no hypothesis (`LocalisedStellar.StaticFusionLaws`).
Every result here holds with no hypothesis on fusion.

**Independence.** Static: no execution, no interpretation, no `hMGU`, and no theorem here takes a
correctness hypothesis. The module imports the laws of static fusion
(`LocalisedStellar.StaticFusionLaws`), G's cut reductions and exchange words
(`LocalisedStellar.GCutReductions`, `LocalisedStellar.GExchangeWords`), and
`LocalisedStellar.GCellDerivations`, for `Block.move_move`. It imports no module of the localised
model's execution layer; the library's execution infrastructure comes in through
`LocalisedStellar.Core`.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.StaticFusionLaws`, `LocalisedStellar.GCutReductions`,
`LocalisedStellar.GExchangeWords` and `LocalisedStellar.GCellDerivations`, through their
definitions and theorems.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryStaticNetCuts.lean`, with `GDeriv.sblocks` and `GDeriv.snet` from
`Probe/PolycategoryStaticFusionDefs.lean`, of branch `research/c3-v0-multiplicative` at a415129,
unchanged but for these:
- the names: `sblocks` and `snet` are `staticBlocks` and `staticNet`, in every name made from them
  (for example `GDeriv.sblocks_eq_blocks`, `axAx_sblocks` and `GDeriv.Steps.sblocks` are
  `GDeriv.staticBlocks_eq_blocks`, `axAx_staticBlocks` and `GDeriv.Steps.staticBlocks`);
- the laws are discharged: 26 theorems that took `hF : FusionLaws` take nothing, and their proofs
  use `fusionLaws`;
- the probe's private copies of lemmas that have a kept copy are not ported: the kept copies
  (the probe `Probe/PolycategoryFusionClosure.lean`'s statements and proofs) are ported under the
  copies' names, `BlockVariant.move`, `BlocksVariant.refl`, `BlocksVariant.append`,
  `BlocksVariant.map_move`, `BlocksPresEquiv.of_perm`, `BlocksPresEquiv.map_move`,
  `BlocksPresEquiv.append`, `IsFusion.hold`, `isFusion_congr_wires`, `map_move_map_move`,
  `map_move_id`, `blocksHold_map_move`, `blocksHold_append` and `map_move_congr`, and
  `nodup_ends_of_root_ne` and `endsNodup_cutWires_of_root_ne` (the probe's `nodup_ends` and
  `FusionClosure.endsNodup_cutWires`: the library's `ProofStructure.nodup_ends` and
  `LocalisedStellar.StaticFusionLaws`' `endsNodup_cutWires` are other statements); the others are
  `LocalisedStellar.StaticFusion`'s `StaticFusion.blockVariant_refl`, `cutWires_tensor`,
  `cutWires_par` and `StaticFusion.atEnd_cutWires`, and `isFusion_fuseBlocks`, which with the laws
  discharged has the statement of the probe's `FusionClosure.fuseBlocks_spec`;
- `main`'s forms: `Coxeter.blockWord` and `Coxeter.swapWord_blockWord` for the probe's `blockWord`
  and `swapWord_blockWord`, core's `List.zipIdx_map_snd` for the probe's `map_snd_zipIdx`, and
  `CellNets.flatMap_congr_mem` for the probe's copy;
- not ported: `GDeriv.normalForm_equiv`, which is package 8's PR 8G, and two declarations that
  nothing uses, `BlocksPresEquiv.of_eq` and `GDeriv.sblocks_lt`;
- docstrings no longer cite research sections, and the lines over 100 characters are rewrapped; the
  header is new.

**Scope.** The static net of G-derivations with cuts, on blocks. No semantics is stated here; the
interpretation of a derivation with cuts as its static net is package 8's PR 8H.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar StaticFusion

/-- Resolve the conditions of `if`s by `omega`. -/
local macro "ite_omega" : tactic =>
  `(tactic| simp (disch := omega) only [ite_eq_left, ite_eq_right, ite_true, ite_false, true_or,
    or_true, false_or, or_false])

/-- Close an equation of addresses with one route by `omega` on the roots. -/
local macro "pair_omega" : tactic =>
  `(tactic| (simp only [Option.getD_some, Prod.mk.injEq, and_true, List.length_range', Nat.one_mul,
    List.length_append, List.length_cons, List.length_nil]; try omega))

/-- Resolve the `if`s of root maps, then compare the roots. -/
local macro "roots" : tactic => `(tactic| ((try ite_omega) <;> (try simp only [Option.getD_some,
  Prod.mk.injEq, and_true, List.length_range', Nat.one_mul, List.length_append, List.length_cons,
  List.length_nil]) <;> (try omega)))



/-! ## The static net of a derivation with cuts -/

section StaticNet

/-- **The static net of a derivation with cuts**: `GDeriv.blocks`' clauses, and the raw fusion at
each cut, as `cutHom` composes (`homComp` with `Ψ₁ = Δ₁ = []`, `Ψ₂ = Δ`, `Δ₂ = Γ`). -/
noncomputable def GDeriv.staticBlocks : {Γ : List Formula} → GDeriv Γ → List Block
  | _, .ax e h => (GDeriv.ax e h).blocks
  | _, .par d => d.staticBlocks.map (Block.move parAddr)
  | _, .tensor (Γ := Γ) d d' =>
      d.staticBlocks.map (Block.move tensorAddrL)
        ++ d'.staticBlocks.map (Block.move (tensorAddrR Γ.length))
  | _, .exch Γ (A := A) (B := B) (Δ := Δ) d =>
      d.staticBlocks.map (Block.move (permAddr (exchIso Γ A B Δ).pos))
  | _, .cut (A := A) (Γ := Γ) (Δ := Δ) d d' => fuseCut A [] Δ [] Γ d'.staticBlocks d.staticBlocks

/-- **⟦staticNet D⟧**: one star per block of the static net. -/
noncomputable def GDeriv.staticNet {Γ : List Formula} (D : GDeriv Γ) : RawConstellation signature :=
  blockNet D.staticBlocks

end StaticNet

/-! ## Blocks, moved -/

section Moves

theorem map_move_map_move (f g : SequentVertex → SequentVertex) (bs : List Block) :
    (bs.map (Block.move f)).map (Block.move g) = bs.map (Block.move fun u => g (f u)) := by
  rw [List.map_map]
  exact List.map_congr_left fun b _ => Block.move_move g f b

theorem map_move_id (bs : List Block) : bs.map (Block.move fun u => u) = bs := by
  conv => rhs; rw [← List.map_id bs]
  refine List.map_congr_left fun b _ => ?_
  simp [Block.move]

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

private theorem forall_mem_map_move {f : SequentVertex → SequentVertex} {bs : List Block}
    {P : SequentVertex → Prop} (h : ∀ v, BlocksHold bs v → P (f v)) :
    ∀ b ∈ bs.map (Block.move f), ∀ c ∈ b, P c.2.1 := by
  intro b hb c hc
  obtain ⟨v, hv, e⟩ := blocksHold_map_move.1 ⟨b, hb, c, hc, rfl⟩
  exact e ▸ h v hv

theorem map_move_congr {bs : List Block} {f g : SequentVertex → SequentVertex}
    (h : ∀ u, BlocksHold bs u → f u = g u) : bs.map (Block.move f) = bs.map (Block.move g) := by
  refine List.map_congr_left fun b hb => List.map_congr_left fun c hc => ?_
  rw [h c.2.1 ⟨b, hb, c, hc, rfl⟩]

end Moves

/-! ## Presentation of blocks, from the definitions -/

section Presentation

theorem BlockVariant.move (f : SequentVertex → SequentVertex) {b b' : Block}
    (h : BlockVariant b b') : BlockVariant (Block.move f b) (Block.move f b') := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ, ?_⟩
  have e : ((Block.move f b).map fun c => (c.1, c.2.1, φ.forward c.2.2)) =
      ((b.map fun c => (c.1, c.2.1, φ.forward c.2.2)).map fun c => (c.1, f c.2.1, c.2.2)) := by
    simp only [Block.move, List.map_map]
    rfl
  rw [e]
  exact hφ.map _

theorem BlocksVariant.refl : ∀ bs : List Block, BlocksVariant bs bs
  | [] => .nil
  | b :: bs => .cons (StaticFusion.blockVariant_refl b) (BlocksVariant.refl bs)

theorem BlocksVariant.append {bs₁ bs₁' bs₂ bs₂' : List Block} :
    BlocksVariant bs₁ bs₁' → BlocksVariant bs₂ bs₂' → BlocksVariant (bs₁ ++ bs₂) (bs₁' ++ bs₂')
  | .nil, h => h
  | .cons hb h, h' => .cons hb (BlocksVariant.append h h')

theorem BlocksVariant.map_move (f : SequentVertex → SequentVertex) {bs bs' : List Block} :
    BlocksVariant bs bs' → BlocksVariant (bs.map (Block.move f)) (bs'.map (Block.move f))
  | .nil => .nil
  | .cons hb h => .cons (BlockVariant.move f hb) (BlocksVariant.map_move f h)

theorem BlocksPresEquiv.of_perm {bs bs' : List Block} (h : bs.Perm bs') : BlocksPresEquiv bs bs' :=
  ⟨bs, h, BlocksVariant.refl bs⟩

theorem BlocksPresEquiv.map_move (f : SequentVertex → SequentVertex) {bs bs' : List Block}
    (h : BlocksPresEquiv bs bs') :
    BlocksPresEquiv (bs.map (Block.move f)) (bs'.map (Block.move f)) := by
  obtain ⟨bs'', hp, hv⟩ := h
  exact ⟨bs''.map (Block.move f), hp.map _, BlocksVariant.map_move f hv⟩

theorem BlocksPresEquiv.append {bs₁ bs₁' bs₂ bs₂' : List Block} (h₁ : BlocksPresEquiv bs₁ bs₁')
    (h₂ : BlocksPresEquiv bs₂ bs₂') : BlocksPresEquiv (bs₁ ++ bs₂) (bs₁' ++ bs₂') := by
  obtain ⟨c₁, hp₁, hv₁⟩ := h₁
  obtain ⟨c₂, hp₂, hv₂⟩ := h₂
  exact ⟨c₁ ++ c₂, hp₁.append hp₂, BlocksVariant.append hv₁ hv₂⟩

end Presentation

/-! ## Fusion, from the definition: the output's addresses, and the order of the wires -/

section FusionDefs

/-- **The entries of a fusion are entries of its blocks, off the wire ends.** -/
theorem IsFusion.hold {W : List Wire} {bs out : List Block} (h : IsFusion W bs out)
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
  have hL : BlockWireLink bs W = BlockWireLink bs W' := by
    funext a c
    apply propext
    simp only [BlockWireLink]
    exact ⟨fun ⟨w, hw, h⟩ => ⟨w, (hW w).1 hw, h⟩, fun ⟨w, hw, h⟩ => ⟨w, (hW w).2 hw, h⟩⟩
  have hJ : BlockJoin bs W = BlockJoin bs W' := by
    simp only [BlockJoin, hL]
  have hC : compEntries bs W = compEntries bs W' := by
    funext f ν i
    simp only [compEntries]
    refine CellNets.flatMap_congr_mem fun k _ => ?_
    congr 1
    refine List.filter_congr fun c _ => ?_
    simp only [Bool.not_eq_eq_eq_not, Bool.not_not, decide_eq_decide]
    exact hA _
  simp only [IsFusion, hJ, hL, hC]

end FusionDefs

/-! ## The laws, in the forms used here -/

section LawForms

/-- **Any fusion presents the chosen one** (uniqueness). -/
private theorem presEquiv_fuseBlocks {W : List Wire} {bs out : List Block} (h : IsFusion W bs out) :
    BlocksPresEquiv (fuseBlocks W bs) out :=
  fusionLaws.unique W bs _ _ (isFusion_fuseBlocks W bs) h

/-- **(F3), with the output moved by any relocation that agrees off the wire ends.** -/
private theorem isFusion_move {W : List Wire} {bs out : List Block} (h : IsFusion W bs out)
    {σ ρ : SequentVertex → SequentVertex}
    (hinj : ∀ u v, (BlocksHold bs u ∨ AtEnd W u) → (BlocksHold bs v ∨ AtEnd W v) → σ u = σ v →
      u = v)
    (hρ : ∀ u, BlocksHold bs u → ¬ AtEnd W u → σ u = ρ u) :
    IsFusion (W.map (Prod.map σ σ)) (bs.map (Block.move σ)) (out.map (Block.move ρ)) := by
  have := fusionLaws.natural W bs out σ hinj h
  rwa [map_move_congr (bs := out) (f := σ) (g := ρ) fun u hu =>
    hρ u (h.hold hu).1 (h.hold hu).2] at this

end LawForms

/-! ## The static net: casts, cut-free derivations -/

section Basics

@[simp] theorem GDeriv.staticBlocks_cast {L L' : List Formula} (h : L = L') (d : GDeriv L) :
    (d.cast h).staticBlocks = d.staticBlocks := by
  subst h
  rfl

/-- **On a cut-free derivation, the static net is the net**, literally. -/
theorem GDeriv.staticBlocks_eq_blocks : ∀ {Γ : List Formula} (d : GDeriv Γ), d.CutFree →
    d.staticBlocks = d.blocks
  | _, .ax _ _, _ => rfl
  | _, .par d, hd => by
      show d.staticBlocks.map _ = d.blocks.map _
      rw [GDeriv.staticBlocks_eq_blocks d hd]
  | _, .tensor d d', hd => by
      show d.staticBlocks.map _ ++ d'.staticBlocks.map _ = d.blocks.map _ ++ d'.blocks.map _
      rw [GDeriv.staticBlocks_eq_blocks d hd.1, GDeriv.staticBlocks_eq_blocks d' hd.2]
  | _, .exch _ d, hd => by
      show d.staticBlocks.map _ = d.blocks.map _
      rw [GDeriv.staticBlocks_eq_blocks d hd]
  | _, .cut _ _, hd => hd.elim

end Basics

/-! ## Root maps: permutations of positions, and the namings of a cut -/

section RootMaps

theorem permAddr_eq (Q : List (Formula × Nat)) (v : SequentVertex) :
    permAddr Q v = (((Q.map Prod.snd)[v.1]?).getD v.1, v.2) := by
  simp only [permAddr, List.getElem?_map]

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

theorem permAddr_zipIdx (Γ : List Formula) (v : SequentVertex) : permAddr Γ.zipIdx v = v := by
  obtain ⟨j, π⟩ := v
  rw [permAddr_eq, List.zipIdx_map_snd]
  by_cases hj : j < Γ.length
  · simp [List.getElem?_range' hj]
  · simp [List.getElem?_eq_none (show (List.range' 0 Γ.length).length ≤ j by simp; omega)]

theorem permAddr_ofEq {Γ Γ' : List Formula} (h : Γ = Γ') (v : SequentVertex) :
    permAddr (ListIso.ofEq h).pos v = v :=
  permAddr_zipIdx Γ' v

/-- **The root map of a block move**: `X ++ P ++ Q ++ Y` to `X ++ Q ++ P ++ Y`, with `|X| = o`,
`|P| = m` and `|Q| = p`. -/
def blockRoot (o m p j : Nat) : Nat :=
  if j < o then j else if j < o + m then j + p else if j < o + m + p then j - m else j

theorem swapWord_blockWord_reverse {α : Type} (P Q X Y : List α) :
    Coxeter.swapWord (Coxeter.blockWord X.length P.length Q.length).reverse (X ++ Q ++ P ++ Y) =
      X ++ P ++ Q ++ Y := by
  have h₁ := Coxeter.swapWord_blockWord P Y Q X
  have h₂ := Coxeter.swapWord_append_reverse (Coxeter.blockWord X.length P.length Q.length).reverse
    (X ++ P ++ Q ++ Y)
  rw [List.reverse_reverse, Coxeter.swapWord_append, h₁] at h₂
  exact h₂

theorem getD_blockRoot (o m p r j : Nat) :
    ((List.range' 0 o ++ List.range' (o + p) m ++ List.range' o p ++
      List.range' (o + p + m) r)[j]?).getD j = blockRoot o m p j := by
  unfold blockRoot
  simp only [List.append_assoc]
  by_cases h₁ : j < o
  · rw [List.getElem?_append_left (by simpa using h₁), List.getElem?_range' h₁]
    ite_omega
    pair_omega
  by_cases h₂ : j < o + m
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_range' (by simp; omega)]
    ite_omega
    pair_omega
  by_cases h₃ : j < o + m + p
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_left (by simp; omega), List.getElem?_range' (by simp; omega)]
    ite_omega
    pair_omega
  by_cases h₄ : j < o + m + p + r
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega), List.getElem?_range' (by simp; omega)]
    ite_omega
    pair_omega
  · rw [List.getElem?_eq_none (by simp; omega)]
    ite_omega
    rfl

/-- **The roots moved by the word of a block move.** -/
theorem permAddr_wordIso_blockWord {L : List Formula} {o m p : Nat} (h : o + m + p ≤ L.length)
    (v : SequentVertex) :
    permAddr (wordIso (Coxeter.blockWord o m p) L).pos v = (blockRoot o m p v.1, v.2) := by
  rw [permAddr_eq, snd_wordIso]
  have hr : List.range L.length = List.range' 0 o ++ List.range' o p ++ List.range' (o + p) m ++
      List.range' (o + p + m) (L.length - (o + m + p)) := by
    have e₁ := @List.range'_append_1 0 o p
    have e₂ := @List.range'_append_1 0 (o + p) m
    have e₃ := @List.range'_append_1 0 (o + p + m) (L.length - (o + m + p))
    simp only [Nat.zero_add] at e₁ e₂ e₃
    rw [e₁, e₂, e₃, List.range_eq_range']
    congr 1
    omega
  have hw := swapWord_blockWord_reverse (List.range' (o + p) m) (List.range' o p) (List.range' 0 o)
    (List.range' (o + p + m) (L.length - (o + m + p)))
  simp only [List.length_range'] at hw
  rw [hr, hw, getD_blockRoot]

/-- **The relocation of a block move**: `blockRoot` on the root, the route kept. -/
def blockAddr (o m p : Nat) (v : SequentVertex) : SequentVertex := (blockRoot o m p v.1, v.2)

theorem permAddr_wordIso_blockWord' {L : List Formula} {o m p : Nat} (h : o + m + p ≤ L.length) :
    permAddr (wordIso (Coxeter.blockWord o m p) L).pos = blockAddr o m p :=
  funext (permAddr_wordIso_blockWord h)

/-- **The exchange at `i` moves the roots by the block move of one entry past one.** -/
theorem permAddr_swapIso {L : List Formula} {i : Nat} (h : i + 1 < L.length) :
    permAddr (swapIso i L).pos = blockAddr i 1 1 := by
  funext v
  have e := permAddr_wordIso_blockWord (L := L) (o := i) (m := 1) (p := 1) (by omega) v
  rw [show Coxeter.blockWord i 1 1 = [i] from rfl] at e
  show _ = (blockRoot i 1 1 v.1, v.2)
  rw [← e]
  show _ = permAddr ((ListIso.refl L).trans (swapIso i L)).pos v
  rw [permAddr_trans]
  exact congrArg _ (permAddr_zipIdx L v).symm

/-- **The relocation of the left premise of a cut**: root `j` stays before `k`, goes to `c` at
`k`, and to `j - 1` after `k`, below `n`. -/
def cutLeftAddr (k n c : Nat) (v : SequentVertex) : SequentVertex :=
  (if v.1 < k then v.1 else if v.1 = k then c else if v.1 < n then v.1 - 1 else v.1, v.2)

/-- **The relocation of the right premise of a cut**: root `j` goes to `o + j` before `l`, to
`c + 1` at `l`, and to `o + j - 1` after `l`, below `n`. -/
def cutRightAddr (o l n c : Nat) (v : SequentVertex) : SequentVertex :=
  (if v.1 < l then o + v.1 else if v.1 = l then c + 1 else if v.1 < n then o + v.1 - 1 else v.1,
    v.2)

theorem permAddr_leftNames (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) (v : SequentVertex) :
    permAddr (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) v =
      cutLeftAddr Δ₁.length (Δ₁.length + 1 + Δ₂.length) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v := by
  obtain ⟨j, π⟩ := v
  rw [permAddr_eq]
  simp only [leftNames, List.map_append, List.map_cons, List.zipIdx_map_snd, cutLeftAddr]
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
      cutRightAddr (Δ₁.length + Δ₂.length) Ψ₁.length (Ψ₁.length + 1 + Ψ₂.length)
        (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂) v := by
  obtain ⟨j, π⟩ := v
  rw [permAddr_eq]
  simp only [rightNames, List.map_append, List.map_cons, List.zipIdx_map_snd, cutRightAddr]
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

theorem parAddr_eq (j : Nat) (π : List Branch) :
    parAddr (j, π) = if j = 0 then (0, .left :: π) else if j = 1 then (0, .right :: π) else
      (j - 1, π) := by
  match j with
  | 0 => rfl
  | 1 => rfl
  | j + 2 => simp [parAddr]

theorem tensorAddrL_eq (j : Nat) (π : List Branch) :
    tensorAddrL (j, π) = if j = 0 then (0, .left :: π) else (j, π) := by
  match j with
  | 0 => rfl
  | j + 1 => simp [tensorAddrL]

theorem tensorAddrR_eq (n j : Nat) (π : List Branch) :
    tensorAddrR n (j, π) = if j = 0 then (0, .right :: π) else (n + j, π) := by
  match j with
  | 0 => rfl
  | j + 1 => simp only [tensorAddrR]; ite_omega; pair_omega

theorem blockRoot_inj {o m p i j : Nat} (h : blockRoot o m p i = blockRoot o m p j) : i = j := by
  unfold blockRoot at h
  split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
    (try split at h) <;> omega

theorem blockAddr_injective {o m p : Nat} {u v : SequentVertex}
    (h : blockAddr o m p u = blockAddr o m p v) : u = v := by
  simp only [blockAddr, Prod.mk.injEq] at h
  exact Prod.ext (blockRoot_inj h.1) h.2

theorem parAddr_injective {u v : SequentVertex} (h : parAddr u = parAddr v) : u = v := by
  obtain ⟨i, π⟩ := u
  obtain ⟨j, π'⟩ := v
  rw [parAddr_eq, parAddr_eq] at h
  split at h <;> split at h <;> (try split at h) <;> (try split at h) <;>
    simp only [Prod.mk.injEq, List.cons.injEq, reduceCtorEq, false_and, and_false,
      true_and] at h <;>
    first
    | (exfalso; omega)
    | exact Prod.ext (by simp only; omega) (by simp only; first | exact h | exact h.2)

theorem tensorAddrL_injective {u v : SequentVertex} (h : tensorAddrL u = tensorAddrL v) : u = v
    := by
  obtain ⟨i, π⟩ := u
  obtain ⟨j, π'⟩ := v
  rw [tensorAddrL_eq, tensorAddrL_eq] at h
  split at h <;> split at h <;>
    simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h <;>
    first
    | (exfalso; omega)
    | exact Prod.ext (by simp only; omega) (by simp only; first | exact h | exact h.2)

theorem tensorAddrR_injective {n : Nat} {u v : SequentVertex}
    (h : tensorAddrR n u = tensorAddrR n v) : u = v := by
  obtain ⟨i, π⟩ := u
  obtain ⟨j, π'⟩ := v
  rw [tensorAddrR_eq, tensorAddrR_eq] at h
  split at h <;> split at h <;>
    simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h <;>
    first
    | (exfalso; omega)
    | exact Prod.ext (by simp only; omega) (by simp only; first | exact h | exact h.2)

theorem getElem?_swapAt {α : Type} (L : List α) {i : Nat} (h : i + 1 < L.length) (k : Nat) :
    (Coxeter.swapAt i L)[k]? = L[blockRoot i 1 1 k]? := by
  rw [Coxeter.swapAt_eq_take_append h]
  have ht : (L.take i).length = i := by simp only [List.length_take]; omega
  unfold blockRoot
  by_cases h₁ : k < i
  · ite_omega
    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt h₁]
  by_cases h₂ : k = i
  · subst h₂
    ite_omega
    rw [List.getElem?_append_right (by omega), show k - (L.take k).length = 0 by omega,
      List.getElem?_cons_zero, List.getElem?_eq_getElem (by omega)]
  by_cases h₃ : k = i + 1
  · subst h₃
    ite_omega
    rw [List.getElem?_append_right (by omega), show i + 1 - (L.take i).length = 1 by omega,
      List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_eq_getElem (by omega)]
    simp only [Nat.add_sub_cancel]
  · ite_omega
    rw [List.getElem?_append_right (by omega), show k - (L.take i).length
      = (k - i - 2) + 2 by omega,
      List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_drop]
    congr 1
    omega

private theorem getElem_swapAt {L : List Formula} {i k j : Nat} (hi : i + 1 < L.length)
    (hk : k < (Coxeter.swapAt i L).length) (hj : j < L.length) (e : blockRoot i 1 1 k = j) :
    (Coxeter.swapAt i L)[k] = L[j] := by
  have := getElem?_swapAt L hi k
  rw [e, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hj] at this
  exact Option.some.inj this

end RootMaps

/-! ## The static net of exchanges, of the cut-form and of the positional cut -/

section Cuts

theorem GDeriv.staticBlocks_exch {Γ : List Formula} {A B : Formula} {Δ : List Formula}
    (d : GDeriv (Γ ++ A :: B :: Δ)) :
    (GDeriv.exch Γ d).staticBlocks
      = d.staticBlocks.map (Block.move (permAddr (exchIso Γ A B Δ).pos)) := rfl

theorem GDeriv.staticBlocks_cut {A : Formula} {Γ Δ : List Formula} (d : GDeriv (A :: Γ))
    (d' : GDeriv (A.dual :: Δ)) :
    (GDeriv.cut d d').staticBlocks = fuseCut A [] Δ [] Γ d'.staticBlocks d.staticBlocks := rfl

/-- **An exchange at a position moves the roots by its permutation.** -/
theorem GDeriv.staticBlocks_exchAt (i : Nat) {L : List Formula} (d : GDeriv L) :
    (d.exchAt i).staticBlocks = d.staticBlocks.map (Block.move (permAddr (swapIso i L).pos)) := by
  unfold GDeriv.exchAt swapIso
  by_cases h : i + 1 < L.length
  · simp only [h, ↓reduceDIte, GDeriv.staticBlocks_cast, GDeriv.staticBlocks_exch]
    congr 2
    funext v
    rw [permAddr_trans, permAddr_trans, permAddr_ofEq, permAddr_ofEq]
  · simp only [h, ↓reduceDIte, GDeriv.staticBlocks_cast]
    rw [show permAddr (ListIso.ofEq (Coxeter.swapAt_of_length_le (Nat.le_of_not_lt h)).symm).pos =
      fun v => v from funext (permAddr_ofEq _), map_move_id]

/-- **A word of exchanges moves the roots by its permutation.** -/
theorem GDeriv.staticBlocks_exchWord : ∀ (V : Coxeter.Word) {L : List Formula} (d : GDeriv L),
    (d.exchWord V).staticBlocks = d.staticBlocks.map (Block.move (permAddr (wordIso V L).pos))
  | [], L, d => by
      show d.staticBlocks = d.staticBlocks.map (Block.move (permAddr L.zipIdx))
      rw [show permAddr L.zipIdx = fun v => v from funext (permAddr_zipIdx L), map_move_id]
  | i :: V, L, d => by
      show ((d.exchWord V).exchAt i).staticBlocks =
        d.staticBlocks.map (Block.move (permAddr ((wordIso V L).trans (swapIso i _)).pos))
      rw [GDeriv.staticBlocks_exchAt, GDeriv.staticBlocks_exchWord V d, map_move_map_move]
      congr 2
      funext v
      rw [permAddr_trans]

/-- **The static net of the cut-form is the static fusion of the operands' static nets**,
literally: the front words composed with the cut's namings with `[]` are the namings of `fuseCut`
(`cutSum_frontIso`'s computation, on addresses). -/
theorem GDeriv.staticBlocks_cutForm (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) :
    (cutForm A d₂ d₁).staticBlocks = fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.staticBlocks d₁.staticBlocks := by
  unfold cutForm
  rw [GDeriv.staticBlocks_cast, GDeriv.staticBlocks_cut, GDeriv.staticBlocks_cast,
    GDeriv.staticBlocks_cast,
    GDeriv.staticBlocks_exchWord, GDeriv.staticBlocks_exchWord]
  unfold fuseCut
  rw [map_move_map_move, map_move_map_move]
  have hc : cutIdx [] (Δ₁ ++ Δ₂) [] (Ψ₁ ++ Ψ₂) = cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ := by
    simp only [cutIdx, List.length_nil, List.length_append]
    omega
  rw [hc]
  have hl : (fun u => permAddr (leftNames A [] (Ψ₁ ++ Ψ₂) [] (Δ₁ ++ Δ₂))
      (permAddr (wordIso (List.range' 0 Δ₁.length) (Δ₁ ++ A :: Δ₂)).pos u)) =
      permAddr (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) := by
    funext v
    obtain ⟨j, π⟩ := v
    rw [show List.range' 0 Δ₁.length = Coxeter.blockWord 0 Δ₁.length 1 from rfl,
      permAddr_wordIso_blockWord (by simp), permAddr_leftNames, permAddr_leftNames, hc]
    simp only [cutLeftAddr, blockRoot, List.length_nil, List.length_append]
    rcases (by omega : j < Δ₁.length ∨ j = Δ₁.length ∨
      (Δ₁.length < j ∧ j < Δ₁.length + 1 + Δ₂.length) ∨ Δ₁.length + 1 + Δ₂.length ≤ j)
      with h | h | h | h <;> roots
  have hr : (fun u => permAddr (rightNames A [] (Ψ₁ ++ Ψ₂) [] (Δ₁ ++ Δ₂))
      (permAddr (wordIso (List.range' 0 Ψ₁.length) (Ψ₁ ++ A.dual :: Ψ₂)).pos u)) =
      permAddr (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) := by
    funext v
    obtain ⟨j, π⟩ := v
    rw [show List.range' 0 Ψ₁.length = Coxeter.blockWord 0 Ψ₁.length 1 from rfl,
      permAddr_wordIso_blockWord (by simp), permAddr_rightNames, permAddr_rightNames, hc]
    simp only [cutRightAddr, blockRoot, List.length_nil, List.length_append]
    rcases (by omega : j < Ψ₁.length ∨ j = Ψ₁.length ∨
      (Ψ₁.length < j ∧ j < Ψ₁.length + 1 + Ψ₂.length) ∨ Ψ₁.length + 1 + Ψ₂.length ≤ j)
      with h | h | h | h <;> roots
  rw [hl, hr]

/-- **The static net of a positional cut**, literally. -/
theorem GDeriv.staticBlocks_cutAt {L₁ L₂ : List Formula} (d₁ : GDeriv L₁) (k : Nat)
    (hk : k < L₁.length)
    (d₂ : GDeriv L₂) (l : Nat) (hl : l < L₂.length) (hd : L₂[l] = L₁[k].dual) :
    (GDeriv.cutAt d₁ k hk d₂ l hl hd).staticBlocks =
      fuseCut L₁[k] (L₂.take l) (L₂.drop (l + 1)) (L₁.take k) (L₁.drop (k + 1)) d₂.staticBlocks
        d₁.staticBlocks := by
  unfold GDeriv.cutAt
  rw [GDeriv.staticBlocks_cast, GDeriv.staticBlocks_cutForm, GDeriv.staticBlocks_cast,
    GDeriv.staticBlocks_cast]

/-- **The static composite of a positional cut, with its relocations explicit**: the cut at `c`,
`c + 1`, where `c + 2 = |L₁| + |L₂|`. -/
theorem fuseCut_take_drop {L₁ L₂ : List Formula} {k l : Nat} (hk : k < L₁.length)
    (hl : l < L₂.length) {c : Nat} (hc : L₁.length + L₂.length = c + 2) (g f : List Block) :
    fuseCut L₁[k] (L₂.take l) (L₂.drop (l + 1)) (L₁.take k) (L₁.drop (k + 1)) g f =
      fuseBlocks (cutWires L₁[k] (c, []) (c + 1, []))
        (f.map (Block.move (cutLeftAddr k L₁.length c)) ++
          g.map (Block.move (cutRightAddr (L₁.length - 1) l L₂.length c))) := by
  unfold fuseCut
  have e : cutIdx (L₁.take k) (L₁.drop (k + 1)) (L₂.take l) (L₂.drop (l + 1)) = c := by
    simp only [cutIdx, List.length_take, List.length_drop]
    omega
  have e₁ : (L₁.take k).length = k := by simp only [List.length_take]; omega
  have e₂ : (L₁.take k).length + 1 + (L₁.drop (k + 1)).length = L₁.length := by
    simp only [List.length_take, List.length_drop]; omega
  have e₃ : (L₁.take k).length + (L₁.drop (k + 1)).length = L₁.length - 1 := by
    simp only [List.length_take, List.length_drop]; omega
  have e₄ : (L₂.take l).length = l := by simp only [List.length_take]; omega
  have e₅ : (L₂.take l).length + 1 + (L₂.drop (l + 1)).length = L₂.length := by
    simp only [List.length_take, List.length_drop]; omega
  rw [e, show permAddr (leftNames L₁[k] (L₂.take l) (L₂.drop (l + 1)) (L₁.take k)
      (L₁.drop (k + 1))) = cutLeftAddr k L₁.length c from funext fun v => by
        rw [permAddr_leftNames, e, e₂, e₁],
    show permAddr (rightNames L₁[k] (L₂.take l) (L₂.drop (l + 1)) (L₁.take k)
      (L₁.drop (k + 1))) = cutRightAddr (L₁.length - 1) l L₂.length c from funext fun v => by
        rw [permAddr_rightNames, e, e₃, e₅, e₄]]

/-- **The static net of a positional cut, with its relocations explicit.** -/
theorem GDeriv.staticBlocks_cutAt' {L₁ L₂ : List Formula} (d₁ : GDeriv L₁) (k : Nat)
    (hk : k < L₁.length)
    (d₂ : GDeriv L₂) (l : Nat) (hl : l < L₂.length) (hd : L₂[l] = L₁[k].dual) {c : Nat}
    (hc : L₁.length + L₂.length = c + 2) :
    (GDeriv.cutAt d₁ k hk d₂ l hl hd).staticBlocks =
      fuseBlocks (cutWires L₁[k] (c, []) (c + 1, []))
        (d₁.staticBlocks.map (Block.move (cutLeftAddr k L₁.length c)) ++
          d₂.staticBlocks.map (Block.move (cutRightAddr (L₁.length - 1) l L₂.length c))) := by
  rw [GDeriv.staticBlocks_cutAt, fuseCut_take_drop hk hl hc]

/-- **An exchange at a position in range is the block move of one entry past one.** -/
theorem GDeriv.staticBlocks_exchAt' {L : List Formula} (d : GDeriv L) {i : Nat}
    (h : i + 1 < L.length) :
    (d.exchAt i).staticBlocks = d.staticBlocks.map (Block.move (blockAddr i 1 1)) := by
  rw [GDeriv.staticBlocks_exchAt, permAddr_swapIso h]

/-- **A block-move word moves the roots by the block move.** -/
theorem GDeriv.staticBlocks_exchWord_blockWord {L : List Formula} (d : GDeriv L) {o m p : Nat}
    (h : o + m + p ≤ L.length) :
    (d.exchWord (Coxeter.blockWord o m p)).staticBlocks
      = d.staticBlocks.map (Block.move (blockAddr o m p)) := by
  rw [GDeriv.staticBlocks_exchWord, permAddr_wordIso_blockWord' h]

theorem GDeriv.staticBlocks_parAt (X : List Formula) {A B : Formula} {Y : List Formula}
    (d : GDeriv (X ++ A :: B :: Y)) :
    (GDeriv.parAt X d).staticBlocks = d.staticBlocks.map (Block.move fun u =>
      blockAddr 0 1 X.length (parAddr (blockAddr 0 X.length 2 u))) := by
  unfold GDeriv.parAt
  rw [GDeriv.staticBlocks_cast, GDeriv.staticBlocks_exchWord_blockWord _ (by simp; omega)]
  show ((((d.exchWord (Coxeter.blockWord 0 X.length 2)).cast _).staticBlocks.map
    (Block.move parAddr)).map _) = _
  rw [GDeriv.staticBlocks_cast, GDeriv.staticBlocks_exchWord_blockWord _ (by simp),
    map_move_map_move,
    map_move_map_move]

theorem GDeriv.staticBlocks_tensorAtL (X : List Formula) {A B : Formula} {Y Z : List Formula}
    (d : GDeriv (X ++ A :: Y)) (e : GDeriv (B :: Z)) :
    (GDeriv.tensorAtL X d e).staticBlocks =
      d.staticBlocks.map (Block.move fun u => blockAddr 0 1 X.length (tensorAddrL
        (blockAddr 0 X.length 1 u))) ++
        e.staticBlocks.map (Block.move fun u => blockAddr 0 1 X.length (tensorAddrR (X
          ++ Y).length u)) := by
  unfold GDeriv.tensorAtL
  rw [GDeriv.staticBlocks_cast, GDeriv.staticBlocks_exchWord_blockWord _ (by simp; omega)]
  show (((d.exchWord (Coxeter.blockWord 0 X.length 1)).cast _).staticBlocks.map
    (Block.move tensorAddrL) ++
    e.staticBlocks.map (Block.move (tensorAddrR (X ++ Y).length))).map _ = _
  rw [GDeriv.staticBlocks_cast, GDeriv.staticBlocks_exchWord_blockWord _ (by simp), List.map_append,
    map_move_map_move, map_move_map_move, map_move_map_move]

theorem GDeriv.staticBlocks_tensorAtR (X : List Formula) {A B : Formula} {Y Z : List Formula}
    (e : GDeriv (A :: Y)) (d : GDeriv (X ++ B :: Z)) :
    (GDeriv.tensorAtR X e d).staticBlocks =
      e.staticBlocks.map (Block.move fun u => blockAddr 0 (Y.length + 1) X.length
        (tensorAddrL u)) ++
        d.staticBlocks.map (Block.move fun u =>
          blockAddr 0 (Y.length + 1) X.length (tensorAddrR Y.length (blockAddr 0 X.length 1 u)))
            := by
  unfold GDeriv.tensorAtR
  rw [GDeriv.staticBlocks_cast, GDeriv.staticBlocks_exchWord_blockWord _ (by simp; omega)]
  show (e.staticBlocks.map (Block.move tensorAddrL) ++
    ((d.exchWord (Coxeter.blockWord 0 X.length 1)).cast _).staticBlocks.map (Block.move
      (tensorAddrR Y.length))).map
      _ = _
  rw [GDeriv.staticBlocks_cast, GDeriv.staticBlocks_exchWord_blockWord _ (by simp), List.map_append,
    map_move_map_move, map_move_map_move, map_move_map_move]


end Cuts

/-! ## The wires of a cut -/

section Wires

private theorem atEnd_cutWires_left {A : Formula} {w v : SequentVertex} {π : List Branch}
    (hπ : π ∈ A.leafRoutes) : AtEnd (cutWires A w v) (w.1, w.2 ++ π) :=
  atEnd_cutWires.2 ⟨π, hπ, .inl rfl⟩

private theorem atEnd_cutWires_right {A : Formula} {w v : SequentVertex} {π : List Branch}
    (hπ : π ∈ A.leafRoutes) : AtEnd (cutWires A w v) (v.1, v.2 ++ π) :=
  atEnd_cutWires.2 ⟨π, hπ, .inr rfl⟩

end Wires

/-! ## Leaves: the static net holds leaves of the conclusion -/

section Leaves

/-- **A leaf of a list of formulas**: a root of the list, at a leaf route of its formula. -/
def LeafOf (Γ : List Formula) (u : SequentVertex) : Prop :=
  ∃ A, Γ[u.1]? = some A ∧ u.2 ∈ A.leafRoutes

theorem LeafOf.lt {Γ : List Formula} {u : SequentVertex} (h : LeafOf Γ u) : u.1 < Γ.length := by
  obtain ⟨A, hA, -⟩ := h
  exact (List.getElem?_eq_some_iff.1 hA).1

theorem leafRoutes_lit (s : Bool) (i : Nat) : (lit s i).leafRoutes = [[]] := by
  cases s <;> rfl

theorem leafOf_permAddr {Γ Γ' : List Formula} (σ : ListIso Γ Γ') {u : SequentVertex}
    (h : LeafOf Γ u) : LeafOf Γ' (permAddr σ.pos u) := by
  obtain ⟨j, π⟩ := u
  have hj : j < Γ.length := h.lt
  obtain ⟨A, hA, hπ⟩ := h
  have hj' : j < σ.pos.length := by rw [σ.length_pos]; exact hj
  have hm : σ.pos[j] ∈ Γ'.zipIdx := σ.perm.subset (List.getElem_mem hj')
  have h₁ := List.mem_zipIdx_iff_getElem?.1 hm
  have h₂ : some σ.pos[j].1 = Γ[j]? := by
    have := congrArg (fun l => l[j]?) σ.fst
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj', Option.map_some] at this
    exact this
  simp only [permAddr, List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some]
  exact ⟨A, by rw [h₁, h₂]; exact hA, hπ⟩

/-- **The static net holds only leaves of the conclusion**: a cut removes exactly the entries at its
interface, which are the leaves of the cut formulas. -/
theorem GDeriv.staticBlocks_leaf : ∀ {Γ : List Formula} (d : GDeriv Γ) (u : SequentVertex),
    BlocksHold d.staticBlocks u → LeafOf Γ u
  | _, .ax e _, u, hu => by
      obtain ⟨b, hb, c, hc, rfl⟩ := hu
      simp only [GDeriv.staticBlocks, GDeriv.blocks, List.mem_singleton] at hb
      subst hb
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc
      refine ⟨lit (e.get p).1 (e.get p).2.1, ?_, ?_⟩
      · simp [GAxiom.sequent]
      · simp [leafRoutes_lit]
  | _, .par (A := A) (B := B) (Γ := Γ) d, u, hu => by
      obtain ⟨v, hv, rfl⟩ := blocksHold_map_move.1 hu
      obtain ⟨X, hX, hπ⟩ := GDeriv.staticBlocks_leaf d v hv
      obtain ⟨j, π⟩ := v
      match j, hX, hπ with
      | 0, hX, hπ =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hX
          subst hX
          exact ⟨_, rfl, by simpa [parAddr, Formula.leafRoutes] using hπ⟩
      | 1, hX, hπ =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hX
          subst hX
          exact ⟨_, rfl, by simpa [parAddr, Formula.leafRoutes] using hπ⟩
      | j + 2, hX, hπ =>
          exact ⟨X, by simpa [parAddr] using hX, hπ⟩
  | _, .tensor (A := A) (B := B) (Γ := Γ) (Δ := Δ) d d', u, hu => by
      rcases blocksHold_append.1 hu with hu | hu
      · obtain ⟨v, hv, rfl⟩ := blocksHold_map_move.1 hu
        obtain ⟨X, hX, hπ⟩ := GDeriv.staticBlocks_leaf d v hv
        obtain ⟨j, π⟩ := v
        match j, hX, hπ with
        | 0, hX, hπ =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hX
            subst hX
            exact ⟨_, rfl, by simpa [tensorAddrL, Formula.leafRoutes] using hπ⟩
        | j + 1, hX, hπ =>
            refine ⟨X, ?_, hπ⟩
            have hj : j < Γ.length := by
              have := (List.getElem?_eq_some_iff.1 hX).1
              simp only [List.length_cons] at this
              omega
            simp only [List.getElem?_cons_succ] at hX
            simp only [tensorAddrL, List.getElem?_cons_succ]
            rw [List.getElem?_append_left hj]
            exact hX
      · obtain ⟨v, hv, rfl⟩ := blocksHold_map_move.1 hu
        obtain ⟨X, hX, hπ⟩ := GDeriv.staticBlocks_leaf d' v hv
        obtain ⟨j, π⟩ := v
        match j, hX, hπ with
        | 0, hX, hπ =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hX
            subst hX
            exact ⟨_, rfl, by simpa [tensorAddrR, Formula.leafRoutes] using hπ⟩
        | j + 1, hX, hπ =>
            refine ⟨X, ?_, hπ⟩
            simp only [List.getElem?_cons_succ] at hX
            simp only [tensorAddrR]
            rw [show Γ.length + 1 + j = (Γ.length + j) + 1 by omega, List.getElem?_cons_succ,
              List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
            exact hX
  | _, .exch _ d, u, hu => by
      obtain ⟨v, hv, rfl⟩ := blocksHold_map_move.1 hu
      exact leafOf_permAddr _ (GDeriv.staticBlocks_leaf d v hv)
  | _, .cut (A := A) (Γ := Γ) (Δ := Δ) d d', u, hu => by
      have hfus := isFusion_fuseBlocks (cutWires A (cutIdx [] Γ [] Δ, [])
        (cutIdx [] Γ [] Δ + 1,
          [])) (d.staticBlocks.map (Block.move (permAddr (leftNames A [] Δ [] Γ))) ++
          d'.staticBlocks.map (Block.move (permAddr (rightNames A [] Δ [] Γ))))
      obtain ⟨hin, hend⟩ := hfus.hold (u := u) hu
      rcases blocksHold_append.1 hin with hin | hin
      · obtain ⟨v, hv, rfl⟩ := blocksHold_map_move.1 hin
        obtain ⟨X, hX, hπ⟩ := GDeriv.staticBlocks_leaf d v hv
        obtain ⟨j, π⟩ := v
        rw [permAddr_leftNames] at hend ⊢
        match j, hX, hπ with
        | 0, hX, hπ =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hX
            subst hX
            have he := atEnd_cutWires_left (w := (cutIdx [] Γ [] Δ, []))
              (v := (cutIdx [] Γ [] Δ + 1, [])) hπ
            simp only [List.nil_append] at he
            exact absurd he (by simpa [cutLeftAddr] using hend)
        | j + 1, hX, hπ =>
            refine ⟨X, ?_, hπ⟩
            have hj : j < Γ.length := by
              have := (List.getElem?_eq_some_iff.1 hX).1
              simp only [List.length_cons] at this
              omega
            simp only [List.getElem?_cons_succ] at hX
            simp only [cutLeftAddr, List.length_nil]
            ite_omega
            rw [show j + 1 - 1 = j by omega, List.getElem?_append_left hj]
            exact hX
      · obtain ⟨v, hv, rfl⟩ := blocksHold_map_move.1 hin
        obtain ⟨X, hX, hπ⟩ := GDeriv.staticBlocks_leaf d' v hv
        obtain ⟨j, π⟩ := v
        rw [permAddr_rightNames] at hend ⊢
        match j, hX, hπ with
        | 0, hX, hπ =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hX
            subst hX
            have hπ' : π ∈ A.leafRoutes := by simpa [Formula.leafRoutes_dual] using hπ
            have he := atEnd_cutWires_right (w := (cutIdx [] Γ [] Δ, []))
              (v := (cutIdx [] Γ [] Δ + 1, [])) hπ'
            simp only [List.nil_append] at he
            exact absurd he (by simpa [cutRightAddr] using hend)
        | j + 1, hX, hπ =>
            refine ⟨X, ?_, hπ⟩
            have hj : j < Δ.length := by
              have := (List.getElem?_eq_some_iff.1 hX).1
              simp only [List.length_cons] at this
              omega
            simp only [List.getElem?_cons_succ] at hX
            simp only [cutRightAddr, List.length_nil]
            ite_omega
            rw [show 0 + Γ.length + (j + 1) - 1 = Γ.length + j by omega,
              List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
            exact hX

end Leaves

/-! ## The atomic correspondence: S = C at the axioms -/

section Axioms

/-- **The block of the entries `E`, at the roots from `n`.** -/
def entryBlock (E : List GEntry) (n : Nat) : Block :=
  (E.zipIdx n).map fun x => (x.1.1, ((x.2, []) : SequentVertex), x.1.2.2)

theorem blocks_ax (e : List GEntry) (h : GAxiom e) : (GDeriv.ax e h).blocks = [entryBlock e 0] := by
  show [List.ofFn _] = _
  congr 1
  apply List.ext_getElem (by simp [entryBlock])
  intro i h₁ h₂
  simp [entryBlock, List.getElem_ofFn, List.getElem_zipIdx]

theorem entryBlock_append (E F : List GEntry) (n : Nat) :
    entryBlock (E ++ F) n = entryBlock E n ++ entryBlock F (n + E.length) := by
  simp [entryBlock, List.zipIdx_append]

theorem entryBlock_cons (x : GEntry) (E : List GEntry) (n : Nat) :
    entryBlock (x :: E) n = (x.1, ((n, []) : SequentVertex), x.2.2) :: entryBlock E (n + 1) := by
  simp [entryBlock, List.zipIdx_cons]

theorem mem_entryBlock {E : List GEntry} {n : Nat} {c : Bool × SequentVertex × Nat}
    (hc : c ∈ entryBlock E n) : n ≤ c.2.1.1 ∧ c.2.1.1 < n + E.length ∧ c.2.1.2 = [] := by
  obtain ⟨⟨x, i⟩, hx, rfl⟩ := List.mem_map.1 hc
  have := List.mem_zipIdx hx
  exact ⟨this.1, this.2.1, rfl⟩

theorem move_entryBlock {f : SequentVertex → SequentVertex} :
    ∀ {E : List GEntry} {n m : Nat}, (∀ i < E.length, f (n + i, []) = (m + i, [])) →
      Block.move f (entryBlock E n) = entryBlock E m
  | [], _, _, _ => rfl
  | x :: E, n, m, h => by
      rw [entryBlock_cons, entryBlock_cons]
      have h₀ := h 0 (by simp)
      simp only [Nat.add_zero] at h₀
      simp only [Block.move, List.map_cons, h₀]
      congr 1
      exact move_entryBlock fun i hi => by
        have := h (i + 1) (by simp; omega)
        rw [show n + 1 + i = n + (i + 1) by omega, show m + 1 + i = m + (i + 1) by omega]
        exact this

theorem map_entryBlock (g : Nat → Nat) (E : List GEntry) (n : Nat) :
    (entryBlock E n).map (fun c => (c.1, c.2.1, g c.2.2)) =
      entryBlock (E.map fun x => (x.1, x.2.1, g x.2.2)) n := by
  simp [entryBlock, List.zipIdx_map, List.map_map, Function.comp_def]

/-- **The left axiom's block, named for the cut.** -/
theorem move_entryBlock_cutLeft (e : List GEntry) {k c : Nat} (hk : k < e.length) :
    Block.move (cutLeftAddr k e.length c) (entryBlock e 0) =
      entryBlock (e.take k) 0 ++
        (e[k].1, ((c, []) : SequentVertex), e[k].2.2) :: entryBlock (e.drop (k + 1)) k := by
  have hk' : (e.take k).length = k := by simp only [List.length_take]; omega
  have hZ : (e.drop (k + 1)).length = e.length - (k + 1) := List.length_drop
  generalize hn : e.length = n
  rw [hn] at hk hZ
  conv => lhs; rw [← List.take_append_drop k e, List.drop_eq_getElem_cons (hn ▸ hk)]
  rw [entryBlock_append, entryBlock_cons, Block.move, List.map_append, List.map_cons]
  simp only [Nat.zero_add, hk']
  rw [← Block.move, ← Block.move, move_entryBlock (m := 0) fun i hi => by
      rw [hk'] at hi
      simp only [cutLeftAddr]
      roots,
    move_entryBlock (m := k) fun i hi => by
      rw [hZ] at hi
      simp only [cutLeftAddr]
      roots]
  simp only [cutLeftAddr]
  roots

/-- **The right axiom's block, named for the cut.** -/
theorem move_entryBlock_cutRight (e : List GEntry) {o l c : Nat} (hl : l < e.length) :
    Block.move (cutRightAddr o l e.length c) (entryBlock e 0) =
      entryBlock (e.take l) o ++
        (e[l].1, ((c + 1, []) : SequentVertex), e[l].2.2) :: entryBlock (e.drop (l + 1)) (o + l)
          := by
  have hl' : (e.take l).length = l := by simp only [List.length_take]; omega
  have hZ : (e.drop (l + 1)).length = e.length - (l + 1) := List.length_drop
  generalize hn : e.length = n
  rw [hn] at hl hZ
  conv => lhs; rw [← List.take_append_drop l e, List.drop_eq_getElem_cons (hn ▸ hl)]
  rw [entryBlock_append, entryBlock_cons, Block.move, List.map_append, List.map_cons]
  simp only [Nat.zero_add, hl']
  rw [← Block.move, ← Block.move, move_entryBlock (m := o) fun i hi => by
      rw [hl'] at hi
      simp only [cutRightAddr]
      roots,
    move_entryBlock (m := o + l) fun i hi => by
      rw [hZ] at hi
      simp only [cutRightAddr]
      roots]
  simp only [cutRightAddr]
  roots

theorem entryBlock_ne {E : List GEntry} {n r : Nat} (h : r < n ∨ n + E.length ≤ r)
    {π : List Branch} : ∀ c ∈ entryBlock E n, c.2.1 ≠ (r, π) := by
  intro c hc he
  have := mem_entryBlock hc
  rw [he] at this
  simp only at this
  omega

theorem filter_entryBlock {E : List GEntry} {n r : Nat} (h : r < n ∨ n + E.length ≤ r)
    {π : List Branch} : (entryBlock E n).filter (fun c => decide (c.2.1 ≠ (r, π)))
      = entryBlock E n :=
  List.filter_eq_self.2 fun c hc => by simpa using entryBlock_ne h c hc

theorem countP_entryBlock {E : List GEntry} {n r : Nat} (h : r < n ∨ n + E.length ≤ r)
    {π : List Branch} : (entryBlock E n).countP (fun c => decide (c.2.1 = (r, π))) = 0 :=
  List.countP_eq_zero.2 fun c hc => by simpa using entryBlock_ne h c hc

theorem find?_entryBlock {E : List GEntry} {n r : Nat} (h : r < n ∨ n + E.length ≤ r)
    {π : List Branch} : (entryBlock E n).find? (fun c => decide (c.2.1 = (r, π))) = none :=
  List.find?_eq_none.2 fun c hc => by simpa using entryBlock_ne h c hc

theorem varAt_split {X Z : Block} {y : Bool × SequentVertex × Nat} {u : SequentVertex}
    (hX : X.find? (fun c => decide (c.2.1 = u)) = none) (hy : y.2.1 = u) :
    Block.varAt (X ++ y :: Z) u = y.2.2 := by
  simp [Block.varAt, List.find?_append, hX, hy]

/-- **The atomic law's merge of the two named axiom blocks is the block of `cutMerge`**,
literally: the entries off the cut in order, the variables of the left block doubled, the cut
variable of the right block sent to the double of the left one, the others to odd numbers. -/
theorem blockMerge_entryBlocks (e₁ e₂ : List GEntry) {k l c : Nat} (hk : k < e₁.length)
    (hl : l < e₂.length) (hc : c = e₁.length - 1 + (e₂.length - 1)) :
    blockMerge (c, []) (c + 1, [])
      (entryBlock (e₁.take k) 0 ++
        (e₁[k].1, ((c, []) : SequentVertex), e₁[k].2.2) :: entryBlock (e₁.drop (k + 1)) k)
      (entryBlock (e₂.take l) (e₁.length - 1) ++
        (e₂[l].1, ((c + 1, []) : SequentVertex), e₂[l].2.2) ::
          entryBlock (e₂.drop (l + 1)) (e₁.length - 1 + l)) =
      entryBlock (cutMerge e₁ k e₂ l) 0 := by
  have hX₁ : (e₁.take k).length = k := by simp only [List.length_take]; omega
  have hZ₁ : (e₁.drop (k + 1)).length = e₁.length - (k + 1) := List.length_drop
  have hX₂ : (e₂.take l).length = l := by simp only [List.length_take]; omega
  have hZ₂ : (e₂.drop (l + 1)).length = e₂.length - (l + 1) := List.length_drop
  unfold blockMerge
  rw [varAt_split (u := (c, [])) (find?_entryBlock (by omega)) rfl,
    varAt_split (u := (c + 1, [])) (find?_entryBlock (by omega)) rfl,
    List.filter_append, List.filter_cons_of_neg (by simp), filter_entryBlock (by omega),
    filter_entryBlock (by omega), List.filter_append, List.filter_cons_of_neg (by simp),
    filter_entryBlock (by omega), filter_entryBlock (by omega), List.map_append, List.map_append,
    map_entryBlock (fun z => 2 * z), map_entryBlock (fun z => 2 * z),
    map_entryBlock (fun z => if z = e₂[l].2.2 then 2 * e₁[k].2.2 else 2 * z + 1),
    map_entryBlock (fun z => if z = e₂[l].2.2 then 2 * e₁[k].2.2 else 2 * z + 1)]
  have g₁ : e₁.getD k (true, 0, 0) = e₁[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have g₂ : e₂.getD l (true, 0, 0) = e₂[l] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  have hL : ((e₁.eraseIdx k).map mergeRenL).length = e₁.length - 1 := by
    simp only [List.length_map, List.length_eraseIdx, hk, ↓reduceIte]
  rw [cutMerge, g₁, g₂, entryBlock_append, hL, List.eraseIdx_eq_take_drop_succ,
    List.eraseIdx_eq_take_drop_succ, List.map_append, List.map_append, entryBlock_append,
    entryBlock_append, List.length_map, List.length_map, hX₁, hX₂]
  simp only [Nat.zero_add]
  rfl

/-- **S = C at the axioms**: the merged axiom's block presents the static fusion of the two
axiom blocks along the cut. By the atomic law (F5), whose merge is `cutMerge` on the named blocks,
and uniqueness. -/
theorem axAx_staticBlocks {e₁ e₂ : List GEntry} (h₁ : GAxiom e₁) (h₂ : GAxiom e₂) {k l : Nat}
    (hk : k < (GAxiom.sequent e₁).length) (hl : l < (GAxiom.sequent e₂).length)
    (hd : (GAxiom.sequent e₂)[l] = ((GAxiom.sequent e₁)[k]).dual) :
    BlocksPresEquiv (GDeriv.ax (cutMerge e₁ k e₂ l) (gAxiom_cutMerge_of_dual h₁ h₂ hk hl hd)).blocks
      (fuseCut (GAxiom.sequent e₁)[k] ((GAxiom.sequent e₂).take l)
        ((GAxiom.sequent e₂).drop (l + 1)) ((GAxiom.sequent e₁).take k)
        ((GAxiom.sequent e₁).drop (k + 1)) (GDeriv.ax e₂ h₂).blocks (GDeriv.ax e₁ h₁).blocks) := by
  have hk' : k < e₁.length := by rwa [gSequent_length] at hk
  have hl' : l < e₂.length := by rwa [gSequent_length] at hl
  have hc : (GAxiom.sequent e₁).length + (GAxiom.sequent e₂).length =
      (e₁.length - 1 + (e₂.length - 1)) + 2 := by
    simp only [gSequent_length]
    omega
  have hW : cutWires (GAxiom.sequent e₁)[k] (e₁.length - 1 + (e₂.length - 1), [])
      (e₁.length - 1 + (e₂.length - 1) + 1, []) =
      [(((e₁.length - 1 + (e₂.length - 1)), []), ((e₁.length - 1 + (e₂.length - 1) + 1), []))] := by
    simp [GAxiom.sequent, cutWires, leafRoutes_lit]
  rw [fuseCut_take_drop hk hl hc, blocks_ax, blocks_ax, blocks_ax, hW]
  simp only [gSequent_length, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rw [move_entryBlock_cutLeft e₁ hk', move_entryBlock_cutRight e₂ hl']
  have hX₁ : (e₁.take k).length = k := by simp only [List.length_take]; omega
  have hZ₁ : (e₁.drop (k + 1)).length = e₁.length - (k + 1) := List.length_drop
  have hX₂ : (e₂.take l).length = l := by simp only [List.length_take]; omega
  have hZ₂ : (e₂.drop (l + 1)).length = e₂.length - (l + 1) := List.length_drop
  generalize hcd : e₁.length - 1 + (e₂.length - 1) = c
  have hat := fusionLaws.atomic (c, []) (c + 1, [])
    (entryBlock (e₁.take k) 0 ++
      (e₁[k].1, ((c, []) : SequentVertex), e₁[k].2.2) :: entryBlock (e₁.drop (k + 1)) k)
    (entryBlock (e₂.take l) (e₁.length - 1) ++
      (e₂[l].1, ((c + 1, []) : SequentVertex), e₂[l].2.2) ::
        entryBlock (e₂.drop (l + 1)) (e₁.length - 1 + l))
    (by
      rw [List.countP_append, List.countP_cons, countP_entryBlock (by omega),
        countP_entryBlock (by omega)]
      simp)
    (by
      intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact entryBlock_ne (by omega) x hx
      · simp
      · exact entryBlock_ne (by omega) x hx)
    (by
      rw [List.countP_append, List.countP_cons, countP_entryBlock (by omega),
        countP_entryBlock (by omega)]
      simp)
    (by
      intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact entryBlock_ne (by omega) x hx
      · simp
      · exact entryBlock_ne (by omega) x hx)
  rw [blockMerge_entryBlocks e₁ e₂ hk' hl' hcd.symm] at hat
  exact fusionLaws.presEquiv_symm _ _ (presEquiv_fuseBlocks hat)

end Axioms

/-! ## Tools for the preservation proofs -/

section Tools

/-- **The wires of a cut, relocated root by root.** -/
theorem cutWires_map {A : Formula} {w v w' v' : SequentVertex} {σ : SequentVertex → SequentVertex}
    (hw : ∀ π, σ (w.1, w.2 ++ π) = (w'.1, w'.2 ++ π))
    (hv : ∀ π, σ (v.1, v.2 ++ π) = (v'.1, v'.2 ++ π)) :
    (cutWires A w v).map (Prod.map σ σ) = cutWires A w' v' := by
  simp only [cutWires, List.map_map]
  refine List.map_congr_left fun π _ => ?_
  simp only [Function.comp_apply, Prod.map_apply, hw, hv]

theorem nodup_ends_of_root_ne {w v : SequentVertex} (h : w.1 ≠ v.1) :
    ∀ {R : List (List Branch)}, R.Nodup →
      (R.flatMap fun π => [((w.1, w.2 ++ π) : SequentVertex), (v.1, v.2 ++ π)]).Nodup
  | [], _ => List.nodup_nil
  | π :: R, hR => by
      rw [List.nodup_cons] at hR
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, nodup_ends_of_root_ne h hR.2, ?_⟩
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

theorem endsNodup_cutWires_of_root_ne (A : Formula) {w v : SequentVertex} (h : w.1 ≠ v.1) :
    EndsNodup (cutWires A w v) := by
  unfold EndsNodup cutWires
  rw [List.flatMap_map]
  exact nodup_ends_of_root_ne h (Formula.leafRoutes_nodup A)

private theorem endsNodup_of_perm {W W' : List Wire} (h : EndsNodup W)
    (hp : W.Perm W') : EndsNodup W' :=
  List.Nodup.perm h (hp.flatMap_right _)

private theorem atEnd_cutWires_root {A : Formula} {c : Nat} {u : SequentVertex}
    (h : AtEnd (cutWires A (c, []) (c + 1, [])) u) : u.1 = c ∨ u.1 = c + 1 := by
  obtain ⟨π, -, h | h⟩ := atEnd_cutWires.1 h <;> subst h
  · exact .inl rfl
  · exact .inr rfl

/-- **The routes at a cut's interface `c`, `c + 1`, prefixed by `p`.** -/
def prefixAt (c : Nat) (p : List Branch) (u : SequentVertex) : SequentVertex :=
  if u.1 = c ∨ u.1 = c + 1 then (u.1, p ++ u.2) else u

theorem prefixAt_injective (c : Nat) (p : List Branch) {u v : SequentVertex}
    (h : prefixAt c p u = prefixAt c p v) : u = v := by
  obtain ⟨i, π⟩ := u
  obtain ⟨j, π'⟩ := v
  simp only [prefixAt] at h
  split at h <;> split at h <;> simp only [Prod.mk.injEq, List.append_cancel_left_eq] at h
  · rw [h.1, h.2]
  · rename_i h₁ h₂
    exact absurd (h.1 ▸ h₁) h₂
  · rename_i h₁ h₂
    exact absurd (h.1 ▸ h₂) h₁
  · rw [h.1, h.2]

theorem prefixAt_of_lt {c : Nat} {p : List Branch} {u : SequentVertex} (h : u.1 < c) :
    prefixAt c p u = u := by
  simp only [prefixAt]
  ite_omega

/-- **A relocation, with a cut's interface `n`, `n + 1` sent to `(X, p·π)`, `(X + 1, p·π)`.** -/
def freshen (ρ : SequentVertex → SequentVertex) (n X : Nat) (p : List Branch) (u : SequentVertex) :
    SequentVertex :=
  if u.1 < n then ρ u else if u.1 = n then (X, p ++ u.2) else (X + 1, p ++ u.2)

theorem freshen_injBelow {ρ : SequentVertex → SequentVertex} {n X : Nat} {p : List Branch}
    (hρ : ∀ u v, u.1 < n → v.1 < n → ρ u = ρ v → u = v)
    (havoid : ∀ u, u.1 < n → ∀ π, ρ u ≠ (X, p ++ π) ∧ ρ u ≠ (X + 1, p ++ π)) :
    ∀ u v, u.1 < n + 2 → v.1 < n + 2 → freshen ρ n X p u = freshen ρ n X p v → u = v := by
  rintro ⟨i, π⟩ ⟨j, π'⟩ hi hj h
  simp only at hi hj
  simp only [freshen] at h
  by_cases h₁ : i < n <;> by_cases h₂ : j < n
  · simp only [h₁, h₂, ite_true] at h
    exact hρ _ _ h₁ h₂ h
  · simp only [h₁, h₂, ite_true, ite_false] at h
    split at h
    · exact absurd h (havoid _ h₁ π').1
    · exact absurd h (havoid _ h₁ π').2
  · simp only [h₁, h₂, ite_true, ite_false] at h
    split at h
    · exact absurd h.symm (havoid _ h₂ π).1
    · exact absurd h.symm (havoid _ h₂ π).2
  · simp only [h₁, h₂, ite_false] at h
    split at h <;> split at h <;> simp only [Prod.mk.injEq, List.append_cancel_left_eq] at h
    · rename_i e₁ e₂
      rw [e₁, e₂, h.2]
    · omega
    · omega
    · rw [show i = j by omega, h.2]

theorem cutWires_map_freshen {A : Formula} {ρ : SequentVertex → SequentVertex} {n X : Nat}
    {p : List Branch} :
    (cutWires A (n, []) (n + 1, [])).map (Prod.map (freshen ρ n X p) (freshen ρ n X p)) =
      cutWires A (X, p) (X + 1, p) :=
  cutWires_map (fun π => by simp only [freshen, List.nil_append]; ite_omega)
    (fun π => by simp only [freshen, List.nil_append]; ite_omega)

theorem cutWires_map_prefixAt {A : Formula} {c : Nat} {p : List Branch} :
    (cutWires A (c, []) (c + 1, [])).map (Prod.map (prefixAt c p) (prefixAt c p)) =
      cutWires A (c, p) (c + 1, p) :=
  cutWires_map (fun π => by simp [prefixAt]) (fun π => by simp [prefixAt])

/-- **Moved blocks agree when their relocations agree below a bound of their roots.** -/
private theorem map_move_agree {bs : List Block} {N : Nat} (hlt : ∀ u, BlocksHold bs u → u.1 < N)
    {f g : SequentVertex → SequentVertex} (h : ∀ u : SequentVertex, u.1 < N → f u = g u) :
    bs.map (Block.move f) = bs.map (Block.move g) :=
  map_move_congr fun u hu => h u (hlt u hu)



private theorem not_atEnd_of_lt {A : Formula} {c : Nat} {u : SequentVertex} (h : u.1 < c) :
    ¬ AtEnd (cutWires A (c, []) (c + 1, [])) u := fun he => by
  rcases atEnd_cutWires_root he with e | e <;> omega

theorem cutWires_map_roots {A : Formula} {c c' : Nat} {f : SequentVertex → SequentVertex}
    (hw : ∀ π, f (c', π) = (c, π)) (hv : ∀ π, f (c' + 1, π) = (c + 1, π)) :
    (cutWires A (c', []) (c' + 1, [])).map (Prod.map f f) = cutWires A (c, []) (c + 1, []) :=
  cutWires_map (fun π => by simpa using hw π) (fun π => by simpa using hv π)


end Tools

/-! ## Root maps evaluated region by region -/

section Regions

variable {j : Nat} {π : List Branch}

theorem cutLeftAddr_lt {k n c : Nat} (h : j < k) : cutLeftAddr k n c (j, π) = (j, π) := by
  simp only [cutLeftAddr]; ite_omega
theorem cutLeftAddr_at {k n c : Nat} (h : j = k) : cutLeftAddr k n c (j, π) = (c, π) := by
  simp only [cutLeftAddr]; ite_omega
theorem cutLeftAddr_gt {k n c : Nat} (h : k < j) (h' : j < n) : cutLeftAddr k n c (j, π) = (j - 1,
    π) := by
  simp only [cutLeftAddr]; ite_omega
theorem cutRightAddr_lt {o l n c : Nat} (h : j < l) : cutRightAddr o l n c (j, π) = (o + j, π) := by
  simp only [cutRightAddr]; ite_omega
theorem cutRightAddr_at {o l n c : Nat} (h : j = l) : cutRightAddr o l n c (j, π) = (c + 1, π) := by
  simp only [cutRightAddr]; ite_omega
theorem cutRightAddr_gt {o l n c : Nat} (h : l < j) (h' : j < n) :
    cutRightAddr o l n c (j, π) = (o + j - 1, π) := by
  simp only [cutRightAddr]; ite_omega
theorem prefixAt_off {c : Nat} {p : List Branch} (h : j ≠ c) (h' : j ≠ c + 1) :
    prefixAt c p (j, π) = (j, π) := by
  simp only [prefixAt]; ite_omega
theorem prefixAt_on {c : Nat} {p : List Branch} (h : j = c ∨ j = c + 1) :
    prefixAt c p (j, π) = (j, p ++ π) := by
  simp only [prefixAt]; ite_omega
theorem freshen_lt {ρ : SequentVertex → SequentVertex} {n X : Nat} {p : List Branch} (h : j < n) :
    freshen ρ n X p (j, π) = ρ (j, π) := by
  simp only [freshen]; ite_omega
theorem freshen_at₀ {ρ : SequentVertex → SequentVertex} {n X : Nat} {p : List Branch} (h : j = n) :
    freshen ρ n X p (j, π) = (X, p ++ π) := by
  simp only [freshen]; ite_omega
theorem freshen_at₁ {ρ : SequentVertex → SequentVertex} {n X : Nat} {p : List Branch}
    (h : j = n + 1) : freshen ρ n X p (j, π) = (X + 1, p ++ π) := by
  simp only [freshen]; ite_omega
theorem parAddr_at₀ (h : j = 0) : parAddr (j, π) = (0, .left :: π) := by subst h; rfl
theorem parAddr_at₁ (h : j = 1) : parAddr (j, π) = (0, .right :: π) := by subst h; rfl
theorem parAddr_ge (h : 2 ≤ j) : parAddr (j, π) = (j - 1, π) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  rfl
theorem tensorAddrL_at₀ (h : j = 0) : tensorAddrL (j, π) = (0, .left :: π) := by subst h; rfl
theorem tensorAddrL_ge (h : 1 ≤ j) : tensorAddrL (j, π) = (j, π) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rfl
theorem tensorAddrR_at₀ {n : Nat} (h : j = 0) : tensorAddrR n (j, π) = (0, .right :: π) := by
  subst h; rfl
theorem tensorAddrR_ge {n : Nat} (h : 1 ≤ j) : tensorAddrR n (j, π) = (n + j, π) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [tensorAddrR]
  congr 1
  omega
theorem blockRoot_lt {o m p : Nat} (h : j < o) : blockRoot o m p j = j := by
  simp only [blockRoot]; ite_omega
theorem blockRoot_mid₁ {o m p : Nat} (h : o ≤ j) (h' : j < o + m) : blockRoot o m p j = j + p := by
  simp only [blockRoot]; ite_omega
theorem blockRoot_mid₂ {o m p : Nat} (h : o + m ≤ j) (h' : j < o + m + p) :
    blockRoot o m p j = j - m := by
  simp only [blockRoot]; ite_omega
theorem blockRoot_ge {o m p : Nat} (h : o + m + p ≤ j) : blockRoot o m p j = j := by
  simp only [blockRoot]; ite_omega
theorem blockAddr_lt {o m p : Nat} (h : j < o) : blockAddr o m p (j, π) = (j, π) := by
  simp only [blockAddr, blockRoot]; ite_omega
theorem blockAddr_mid₁ {o m p : Nat} (h : o ≤ j) (h' : j < o + m) :
    blockAddr o m p (j, π) = (j + p, π) := by
  simp only [blockAddr, blockRoot]; ite_omega
theorem blockAddr_mid₂ {o m p : Nat} (h : o + m ≤ j) (h' : j < o + m + p) :
    blockAddr o m p (j, π) = (j - m, π) := by
  simp only [blockAddr, blockRoot]; ite_omega
theorem blockAddr_ge {o m p : Nat} (h : o + m + p ≤ j) : blockAddr o m p (j, π) = (j, π) := by
  simp only [blockAddr, blockRoot]; ite_omega

theorem cutLeftAddr_injBelow {k n c : Nat} (hn : n ≤ c + 1) {u v : SequentVertex} (hu : u.1 < n)
    (hv : v.1 < n) (h : cutLeftAddr k n c u = cutLeftAddr k n c v) : u = v := by
  obtain ⟨i, π⟩ := u
  obtain ⟨i', π'⟩ := v
  simp only at hu hv
  rcases (by omega : i < k ∨ i = k ∨ k < i) with hi | hi | hi <;>
    rcases (by omega : i' < k ∨ i' = k ∨ k < i') with hi' | hi' | hi' <;>
    simp (disch := omega) only [cutLeftAddr_lt, cutLeftAddr_at, cutLeftAddr_gt,
      Prod.mk.injEq] at h <;>
    exact Prod.ext (by simp only; omega) h.2

theorem cutRightAddr_injBelow {o l n c : Nat} (hc : o + n
    = c + 1) {u v : SequentVertex} (hu : u.1 < n)
    (hv : v.1 < n) (h : cutRightAddr o l n c u = cutRightAddr o l n c v) : u = v := by
  obtain ⟨i, π⟩ := u
  obtain ⟨i', π'⟩ := v
  simp only at hu hv
  rcases (by omega : i < l ∨ i = l ∨ l < i) with hi | hi | hi <;>
    rcases (by omega : i' < l ∨ i' = l ∨ l < i') with hi' | hi' | hi' <;>
    simp (disch := omega) only [cutRightAddr_lt, cutRightAddr_at, cutRightAddr_gt,
      Prod.mk.injEq] at h <;>
    exact Prod.ext (by simp only; omega) h.2

end Regions

/-- Evaluate root maps region by region, the regions decided by `omega`, then compare. -/
local macro "addr" : tactic => `(tactic| ((try simp (disch := omega) only [cutLeftAddr_lt,
  cutLeftAddr_at,
  cutLeftAddr_gt, cutRightAddr_lt, cutRightAddr_at, cutRightAddr_gt, prefixAt_off, prefixAt_on,
    freshen_lt,
  freshen_at₀, freshen_at₁, parAddr_at₀, parAddr_at₁, parAddr_ge, tensorAddrL_at₀, tensorAddrL_ge,
  tensorAddrR_at₀, tensorAddrR_ge, blockRoot_lt, blockRoot_mid₁, blockRoot_mid₂, blockRoot_ge,
  blockAddr_lt, blockAddr_mid₁, blockAddr_mid₂, blockAddr_ge, Prod.mk.injEq, List.cons_append,
    List.nil_append, List.cons.injEq, and_true, true_and,
  reduceCtorEq, and_false, false_and, ne_eq, not_false_eq_true, not_true_eq_false,
  false_implies]) <;> (try omega)))

/-! ## Tools, with the laws -/

section LawTools

theorem GDeriv.staticBlocks_hold_lt {Γ : List Formula} (d : GDeriv Γ) (u : SequentVertex)
    (hu : BlocksHold d.staticBlocks u) : u.1 < Γ.length :=
  (GDeriv.staticBlocks_leaf d u hu).lt

section CutAt

variable {L₁ L₂ : List Formula} (d₁ : GDeriv L₁) (k : Nat) (hk : k < L₁.length) (d₂ : GDeriv L₂)
  (l : Nat) (hl : l < L₂.length) (hd : L₂[l] = L₁[k].dual) {A : Formula} {o n₂ c : Nat}

include hk hl in
/-- **The static net of a positional cut, with chosen names for its formula and lengths.** -/
theorem staticBlocks_cutAt_eq (hA : L₁[k] = A) (h₁ : L₁.length = o + 1) (h₂ : L₂.length = n₂)
    (hc : o + n₂ = c + 1) :
    (GDeriv.cutAt d₁ k hk d₂ l hl hd).staticBlocks =
      fuseBlocks (cutWires A (c, []) (c + 1, []))
        (d₁.staticBlocks.map (Block.move (cutLeftAddr k (o + 1) c)) ++
          d₂.staticBlocks.map (Block.move (cutRightAddr o l n₂ c))) := by
  rw [GDeriv.staticBlocks_cutAt' d₁ k hk d₂ l hl hd (c := c) (by omega), hA, h₁, h₂]
  rfl

include hk hl hd in
/-- **The inputs of a positional cut hold its interface or roots below the cut index.** -/
theorem cutAt_inputs_hold (hA : L₁[k] = A) (h₁ : L₁.length = o + 1) (h₂ : L₂.length = n₂)
    (hc : o + n₂ = c + 1) {u : SequentVertex}
    (hu : BlocksHold (d₁.staticBlocks.map (Block.move (cutLeftAddr k (o + 1) c)) ++
      d₂.staticBlocks.map (Block.move (cutRightAddr o l n₂ c))) u) :
    u.1 < c ∨ AtEnd (cutWires A (c, []) (c + 1, [])) u := by
  subst hA
  rcases blocksHold_append.1 hu with hu | hu
  · obtain ⟨v, hv, rfl⟩ := blocksHold_map_move.1 hu
    obtain ⟨X, hX, hπ⟩ := GDeriv.staticBlocks_leaf d₁ v hv
    obtain ⟨j, π⟩ := v
    have hj : j < o + 1 := h₁ ▸ (List.getElem?_eq_some_iff.1 hX).1
    by_cases hjk : j = k
    · subst hjk
      rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hX
      subst hX
      refine .inr ?_
      have := atEnd_cutWires_left (A := L₁[j]) (w := (c, [])) (v := (c + 1, [])) hπ
      simpa [cutLeftAddr] using this
    · refine .inl ?_
      simp only [cutLeftAddr]
      by_cases hjk' : j < k <;> roots
  · obtain ⟨v, hv, rfl⟩ := blocksHold_map_move.1 hu
    obtain ⟨X, hX, hπ⟩ := GDeriv.staticBlocks_leaf d₂ v hv
    obtain ⟨j, π⟩ := v
    have hj : j < n₂ := h₂ ▸ (List.getElem?_eq_some_iff.1 hX).1
    by_cases hjl : j = l
    · subst hjl
      rw [List.getElem?_eq_getElem hl, Option.some.injEq, hd] at hX
      subst hX
      refine .inr ?_
      have := atEnd_cutWires_right (A := L₁[k]) (w := (c, [])) (v := (c + 1, []))
        (by simpa [Formula.leafRoutes_dual] using hπ)
      simpa [cutRightAddr] using this
    · refine .inl ?_
      simp only [cutRightAddr]
      by_cases hjl' : j < l <;> roots

include hd in
/-- **Pushing a relocation into a positional cut** (F3): with `σ` injective below `c + 2`, the
moved inputs fuse into the static net moved by `ρ`, when `σ` and `ρ` agree below the cut index. -/
theorem isFusion_cutAt_push (hA : L₁[k] = A) (h₁ : L₁.length = o + 1) (h₂ : L₂.length = n₂)
    (hc : o + n₂ = c + 1) {σ ρ : SequentVertex → SequentVertex}
    (hinj : ∀ u v, u.1 < c + 2 → v.1 < c + 2 → σ u = σ v → u = v)
    (hρ : ∀ u, u.1 < c → σ u = ρ u) :
    IsFusion ((cutWires A (c, []) (c + 1, [])).map (Prod.map σ σ))
      (d₁.staticBlocks.map (Block.move fun u => σ (cutLeftAddr k (o + 1) c u)) ++
        d₂.staticBlocks.map (Block.move fun u => σ (cutRightAddr o l n₂ c u)))
      ((GDeriv.cutAt d₁ k hk d₂ l hl hd).staticBlocks.map (Block.move ρ)) := by
  have hS := isFusion_fuseBlocks (cutWires A (c, []) (c + 1, []))
    (d₁.staticBlocks.map (Block.move (cutLeftAddr k (o + 1) c)) ++
      d₂.staticBlocks.map (Block.move (cutRightAddr o l n₂ c)))
  rw [← staticBlocks_cutAt_eq d₁ k hk d₂ l hl hd hA h₁ h₂ hc] at hS
  have hb : ∀ u, (BlocksHold (d₁.staticBlocks.map (Block.move (cutLeftAddr k (o + 1) c)) ++
      d₂.staticBlocks.map (Block.move (cutRightAddr o l n₂ c))) u ∨
        AtEnd (cutWires A (c, []) (c + 1, [])) u) → u.1 < c + 2 := by
    rintro u (hu | hu)
    · rcases cutAt_inputs_hold d₁ k hk d₂ l hl hd hA h₁ h₂ hc hu with h | h
      · omega
      · rcases atEnd_cutWires_root h with h | h <;> omega
    · rcases atEnd_cutWires_root hu with h | h <;> omega
  have := isFusion_move hS (σ := σ) (ρ := ρ) (fun u v hu hv => hinj u v (hb u hu) (hb v hv))
    (fun u hu hne => hρ u ((cutAt_inputs_hold d₁ k hk d₂ l hl hd hA h₁ h₂ hc hu).resolve_right
      hne))
  rwa [List.map_append, map_move_map_move, map_move_map_move] at this

include hd in
/-- **Renaming the interface of a positional cut** (F7): with `f` injective below `c + 2` and the
identity below the cut index, the renamed inputs fuse into the same static net. -/
theorem isFusion_cutAt_bound (hA : L₁[k] = A) (h₁ : L₁.length = o + 1) (h₂ : L₂.length = n₂)
    (hc : o + n₂ = c + 1) {f : SequentVertex → SequentVertex}
    (hinj : ∀ u v, u.1 < c + 2 → v.1 < c + 2 → f u = f v → u = v)
    (hid : ∀ u, u.1 < c → f u = u) :
    IsFusion ((cutWires A (c, []) (c + 1, [])).map (Prod.map f f))
      (d₁.staticBlocks.map (Block.move fun u => f (cutLeftAddr k (o + 1) c u)) ++
        d₂.staticBlocks.map (Block.move fun u => f (cutRightAddr o l n₂ c u)))
      (GDeriv.cutAt d₁ k hk d₂ l hl hd).staticBlocks := by
  have hS := isFusion_fuseBlocks (cutWires A (c, []) (c + 1, []))
    (d₁.staticBlocks.map (Block.move (cutLeftAddr k (o + 1) c)) ++
      d₂.staticBlocks.map (Block.move (cutRightAddr o l n₂ c)))
  rw [← staticBlocks_cutAt_eq d₁ k hk d₂ l hl hd hA h₁ h₂ hc] at hS
  have hb : ∀ u, (BlocksHold (d₁.staticBlocks.map (Block.move (cutLeftAddr k (o + 1) c)) ++
      d₂.staticBlocks.map (Block.move (cutRightAddr o l n₂ c))) u ∨
        AtEnd (cutWires A (c, []) (c + 1, [])) u) → u.1 < c + 2 := by
    rintro u (hu | hu)
    · rcases cutAt_inputs_hold d₁ k hk d₂ l hl hd hA h₁ h₂ hc hu with h | h
      · omega
      · rcases atEnd_cutWires_root h with h | h <;> omega
    · rcases atEnd_cutWires_root hu with h | h <;> omega
  have := (fusionLaws.bound _ _ _ f (fun u v hu hv => hinj u v (hb u hu) (hb v hv))
    (fun u hu hne => hid u ((cutAt_inputs_hold d₁ k hk d₂ l hl hd hA h₁ h₂ hc hu).resolve_right
      hne))).1 hS
  rwa [List.map_append, map_move_map_move, map_move_map_move] at this

include hd in
/-- **To compare a positional cut with blocks, show they fuse its inputs.** -/
theorem presEquiv_cutAt (hA : L₁[k] = A) (h₁ : L₁.length = o + 1) (h₂ : L₂.length = n₂)
    (hc : o + n₂ = c + 1) {X : List Block}
    (h : IsFusion (cutWires A (c, []) (c + 1, []))
      (d₁.staticBlocks.map (Block.move (cutLeftAddr k (o + 1) c)) ++
        d₂.staticBlocks.map (Block.move (cutRightAddr o l n₂ c))) X) :
    BlocksPresEquiv (GDeriv.cutAt d₁ k hk d₂ l hl hd).staticBlocks X := by
  rw [staticBlocks_cutAt_eq d₁ k hk d₂ l hl hd hA h₁ h₂ hc]
  exact presEquiv_fuseBlocks h

end CutAt

end LawTools

/-! ## The key cases -/

section KeyCases

/-! ### `⊗` against `⅋`: the root maps

`g`, `δ`, `θ` are the lengths of `Γ`, `Δ`, `Θ`; the redex and the outer cut are at `g + δ + θ`, the
inner cut at `δ + θ + 1`. -/

private theorem tensorPar_avoid (g δ θ : Nat) : ∀ u : SequentVertex, u.1 < δ + θ + 1 →
    ∀ π : List Branch,
      prefixAt (g + δ + θ) [.left] (cutRightAddr g δ (δ + 1 + θ) (g + δ + θ) u) ≠
          (g + δ + θ, [.right] ++ π) ∧
        prefixAt (g + δ + θ) [.left] (cutRightAddr g δ (δ + 1 + θ) (g + δ + θ) u) ≠
          (g + δ + θ + 1, [.right] ++ π) := by
  rintro ⟨j, π'⟩ hu π
  simp only at hu
  rcases (by omega : j < δ ∨ j = δ ∨ δ < j) with h | h | h <;> addr

private theorem tensorPar_a (g δ θ : Nat) : ∀ u : SequentVertex, u.1 < g + 1 →
    prefixAt (g + δ + θ) [.left] (cutLeftAddr 0 (g + 1) (g + δ + θ) u) =
      cutLeftAddr 0 (g + δ + 1) (g + δ + θ) (tensorAddrL u) := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ 1 ≤ j) with h | h <;> addr

private theorem tensorPar_b (g δ θ : Nat) : ∀ u : SequentVertex, u.1 < δ + 1 →
    freshen (fun u => prefixAt (g + δ + θ) [.left] (cutRightAddr g δ (δ + 1 + θ) (g + δ + θ) u))
      (δ + θ + 1) (g + δ + θ) [.right] (cutLeftAddr 0 (δ + 1) (δ + θ + 1) u) =
      cutLeftAddr 0 (g + δ + 1) (g + δ + θ) (tensorAddrR g u) := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ 1 ≤ j) with h | h <;> addr

private theorem tensorPar_d (g δ θ : Nat) : ∀ u : SequentVertex, u.1 < θ + 2 →
    freshen (fun u => prefixAt (g + δ + θ) [.left] (cutRightAddr g δ (δ + 1 + θ) (g + δ + θ) u))
      (δ + θ + 1) (g + δ + θ) [.right] (cutRightAddr δ 1 (θ + 2) (δ + θ + 1) u) =
      cutRightAddr (g + δ) 0 (θ + 1) (g + δ + θ) (parAddr u) := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with h | h | h <;> addr

private theorem tensorPar_inert (C : Formula) (g δ θ : Nat) : ∀ u : SequentVertex, u.1 < g + 1 →
    ¬ AtEnd (cutWires C (g + δ + θ, [.right]) (g + δ + θ + 1, [.right]))
      (cutLeftAddr 0 (g + δ + 1) (g + δ + θ) (tensorAddrL u)) := by
  rintro ⟨j, π⟩ hj hend
  simp only at hj
  obtain ⟨π', -, e | e⟩ := atEnd_cutWires.1 hend <;> revert e <;>
    rcases (by omega : j = 0 ∨ 1 ≤ j) with h | h <;> addr

/-! ### `⅋` against `⊗`: the root maps

`g`, `t`, `t'` are the lengths of `Γ`, `Θ`, `Θ'`; the redex and the outer cut are at `g + t + t'`,
the inner cut at `g + 1 + t`. -/

private theorem parTensor_avoid (g t t' : Nat) : ∀ u : SequentVertex, u.1 < g + 1 + t →
    ∀ π : List Branch,
      prefixAt (g + t + t') [.right] (cutLeftAddr 0 (g + t + 1) (g + t + t') u) ≠
          (g + t + t', [.left] ++ π) ∧
        prefixAt (g + t + t') [.right] (cutLeftAddr 0 (g + t + 1) (g + t + t') u) ≠
          (g + t + t' + 1, [.left] ++ π) := by
  rintro ⟨j, π'⟩ hu π
  simp only at hu
  rcases (by omega : j = 0 ∨ 1 ≤ j) with h | h <;> addr

private theorem parTensor_d (g t t' : Nat) : ∀ u : SequentVertex, u.1 < g + 1 + 1 →
    freshen (fun u => prefixAt (g + t + t') [.right] (cutLeftAddr 0 (g + t + 1) (g + t + t') u))
      (g + 1 + t) (g + t + t') [.left] (cutLeftAddr 0 (g + 1 + 1) (g + 1 + t) u) =
      cutLeftAddr 0 (g + 1) (g + t + t') (parAddr u) := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with h | h | h <;> addr

private theorem parTensor_a (g t t' : Nat) : ∀ u : SequentVertex, u.1 < t + 1 →
    freshen (fun u => prefixAt (g + t + t') [.right] (cutLeftAddr 0 (g + t + 1) (g + t + t') u))
      (g + 1 + t) (g + t + t') [.left] (cutRightAddr (g + 1) 0 (t + 1) (g + 1 + t) u) =
      cutRightAddr g 0 (t + t' + 1) (g + t + t') (tensorAddrL u) := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ 1 ≤ j) with h | h <;> addr

private theorem parTensor_b (g t t' : Nat) : ∀ u : SequentVertex, u.1 < t' + 1 →
    prefixAt (g + t + t') [.right] (cutRightAddr (g + t) 0 (t' + 1) (g + t + t') u) =
      cutRightAddr g 0 (t + t' + 1) (g + t + t') (tensorAddrR t u) := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ 1 ≤ j) with h | h <;> addr

private theorem parTensor_inert (B : Formula) (g t t' : Nat) : ∀ u : SequentVertex, u.1 < t' + 1 →
    ¬ AtEnd (cutWires B (g + t + t', [.left]) (g + t + t' + 1, [.left]))
      (cutRightAddr g 0 (t + t' + 1) (g + t + t') (tensorAddrR t u)) := by
  rintro ⟨j, π⟩ hj hend
  simp only at hj
  obtain ⟨π', -, e | e⟩ := atEnd_cutWires.1 hend <;> revert e <;>
    rcases (by omega : j = 0 ∨ 1 ≤ j) with h | h <;> addr

/-- **The key case `⊗` against `⅋` keeps the static net.** The reduct's outer cut has its interface
renamed to the `l` routes of the redex's interface (F7); its inner cut is pushed under the outer
naming with its interface sent to the `r` routes (F3, freshened); the other premise is inert for the
inner wires (F4); then the two fusions compose (F2) along the redex's wires (`cutWires_tensor`). -/
theorem staticBlocks_tensorPar {B C : Formula} {Γ Δ Θ : List Formula} (d₁a : GDeriv (B :: Γ))
    (d₁b : GDeriv (C :: Δ)) (d₂ : GDeriv (B.dual :: C.dual :: Θ))
    (hk : 0 < (Formula.tensor B C :: (Γ ++ Δ)).length)
    (hl : 0 < (Formula.par B.dual C.dual :: Θ).length)
    (hd : (Formula.par B.dual C.dual :: Θ)[0] = (Formula.tensor B C :: (Γ ++ Δ))[0].dual)
    (hk₁ : 0 < (C :: Δ).length) (hl₁ : 1 < (B.dual :: C.dual :: Θ).length)
    (hd₁ : (B.dual :: C.dual :: Θ)[1] = (C :: Δ)[0].dual)
    (hk₂ : 0 < (B :: Γ).length) (hl₂ : Δ.length < (Δ ++ B.dual :: Θ).length)
    (hd₂ : (Δ ++ B.dual :: Θ)[Δ.length] = (B :: Γ)[0].dual) :
    BlocksPresEquiv (GDeriv.cutAt (.tensor d₁a d₁b) 0 hk (.par d₂) 0 hl hd).staticBlocks
      (GDeriv.cutAt d₁a 0 hk₂ (GDeriv.cutAt d₁b 0 hk₁ d₂ 1 hl₁ hd₁) Δ.length hl₂ hd₂).staticBlocks
        := by
  -- the reduct's outer cut, its interface sent to the `l` routes (F7)
  have hout := isFusion_cutAt_bound d₁a 0 hk₂ (GDeriv.cutAt d₁b 0 hk₁ d₂ 1 hl₁ hd₁) Δ.length hl₂
    hd₂ (A := B) (o := Γ.length) (n₂ := Δ.length + 1 + Θ.length)
    (c := Γ.length + Δ.length + Θ.length) rfl rfl
    (by show (Δ ++ B.dual :: Θ).length = _; simp only [List.length_append, List.length_cons]; omega)
    (by omega) (f := prefixAt (Γ.length + Δ.length + Θ.length) [.left])
    (fun u v _ _ e => prefixAt_injective _ _ e) (fun u hu => prefixAt_of_lt hu)
  rw [cutWires_map_prefixAt,
    map_move_agree (GDeriv.staticBlocks_hold_lt d₁a)
      (tensorPar_a Γ.length Δ.length Θ.length)] at hout
  -- the reduct's inner cut, under the outer naming, its interface sent to the `r` routes (F3)
  have hin := isFusion_cutAt_push d₁b 0 hk₁ d₂ 1 hl₁ hd₁ (A := C) (o := Δ.length)
    (n₂ := Θ.length + 2) (c := Δ.length + Θ.length + 1) rfl rfl rfl (by omega)
    (σ := freshen (fun u => prefixAt (Γ.length + Δ.length + Θ.length) [.left]
      (cutRightAddr Γ.length Δ.length (Δ.length + 1 + Θ.length) (Γ.length + Δ.length + Θ.length) u))
      (Δ.length + Θ.length + 1) (Γ.length + Δ.length + Θ.length) [.right])
    (ρ := fun u => prefixAt (Γ.length + Δ.length + Θ.length) [.left]
      (cutRightAddr Γ.length Δ.length (Δ.length + 1 + Θ.length) (Γ.length + Δ.length + Θ.length) u))
    (freshen_injBelow
      (fun u v hu hv e => cutRightAddr_injBelow (by omega) (by omega) (by omega)
        (prefixAt_injective _ _ e))
      (tensorPar_avoid Γ.length Δ.length Θ.length))
    (fun u hu => freshen_lt hu)
  rw [cutWires_map_freshen,
    map_move_agree (GDeriv.staticBlocks_hold_lt d₁b) (tensorPar_b Γ.length Δ.length Θ.length),
    map_move_agree (GDeriv.staticBlocks_hold_lt d₂) (tensorPar_d Γ.length Δ.length Θ.length)] at hin
  -- the left premise is inert for the inner wires (F4); the two fusions compose (F2)
  have h₄ := fusionLaws.inert _ _ _ (d₁a.staticBlocks.map (Block.move fun u =>
      cutLeftAddr 0 (Γ.length + Δ.length + 1) (Γ.length + Δ.length + Θ.length) (tensorAddrL u)))
    (forall_mem_map_move (P := fun u => ¬ AtEnd (cutWires C (Γ.length + Δ.length + Θ.length,
      [.right]) (Γ.length + Δ.length + Θ.length + 1, [.right])) u) fun v hv =>
        tensorPar_inert C Γ.length Δ.length Θ.length v (GDeriv.staticBlocks_hold_lt d₁a v hv)) hin
  have h₂ := fusionLaws.append _ _ _ _ _ ?_ h₄ (fusionLaws.perm _ _ _ _ List.perm_append_comm hout)
  · refine presEquiv_cutAt (.tensor d₁a d₁b) 0 hk (.par d₂) 0 hl hd (A := B.tensor C)
      (o := Γ.length + Δ.length) (n₂ := Θ.length + 1) (c := Γ.length + Δ.length + Θ.length) rfl
      (by simp only [List.length_cons, List.length_append]) rfl (by omega) ?_
    show IsFusion _ ((d₁a.staticBlocks.map (Block.move tensorAddrL) ++
      d₁b.staticBlocks.map (Block.move (tensorAddrR Γ.length))).map (Block.move _) ++
        (d₂.staticBlocks.map (Block.move parAddr)).map (Block.move _)) _
    rw [List.map_append, map_move_map_move, map_move_map_move, map_move_map_move, cutWires_tensor]
    simp only [child, List.nil_append]
    refine (isFusion_congr_wires (fun w => ?_) _ _).1
      (fusionLaws.perm _ _ _ _ (List.perm_append_comm.trans (List.Perm.of_eq
        (List.append_assoc _ _ _).symm))
        h₂)
    simp only [List.mem_append]
    exact or_comm
  · have := endsNodup_cutWires_of_root_ne (B.tensor C) (w := (Γ.length + Δ.length + Θ.length, []))
      (v := (Γ.length + Δ.length + Θ.length + 1, [])) (by simp)
    rw [cutWires_tensor] at this
    simp only [child, List.nil_append] at this
    exact endsNodup_of_perm this List.perm_append_comm

/-- **The key case `⅋` against `⊗` keeps the static net.** As for `⊗` against `⅋`, with the cuts in
the other order: the reduct's outer cut, along `C`, has its interface renamed to the `r` routes of
the redex's interface (F7); its inner cut, along `B`, is pushed under the outer naming with its
interface sent to the `l` routes (F3, freshened); the right `⊗` premise is inert for the inner
wires (F4); then F2 along the redex's wires (`cutWires_par`). -/
theorem staticBlocks_parTensor {B C : Formula} {Γ Θ Θ' : List Formula} (d₁ : GDeriv (B :: C :: Γ))
    (d₂a : GDeriv (B.dual :: Θ)) (d₂b : GDeriv (C.dual :: Θ'))
    (hk : 0 < (Formula.par B C :: Γ).length)
    (hl : 0 < (Formula.tensor B.dual C.dual :: (Θ ++ Θ')).length)
    (hd : (Formula.tensor B.dual C.dual :: (Θ ++ Θ'))[0] = (Formula.par B C :: Γ)[0].dual)
    (hk₁ : 0 < (B :: C :: Γ).length) (hl₁ : 0 < (B.dual :: Θ).length)
    (hd₁ : (B.dual :: Θ)[0] = (B :: C :: Γ)[0].dual)
    (hk₂ : 0 < (C :: (Γ ++ Θ)).length) (hl₂ : 0 < (C.dual :: Θ').length)
    (hd₂ : (C.dual :: Θ')[0] = (C :: (Γ ++ Θ))[0].dual) :
    BlocksPresEquiv (GDeriv.cutAt (.par d₁) 0 hk (.tensor d₂a d₂b) 0 hl hd).staticBlocks
      (GDeriv.cutAt (GDeriv.cutAt d₁ 0 hk₁ d₂a 0 hl₁ hd₁) 0 hk₂ d₂b 0 hl₂ hd₂).staticBlocks := by
  -- the reduct's outer cut, along `C`, its interface sent to the `r` routes (F7)
  have hout := isFusion_cutAt_bound (GDeriv.cutAt d₁ 0 hk₁ d₂a 0 hl₁ hd₁) 0 hk₂ d₂b 0 hl₂ hd₂
    (A := C) (o := Γ.length + Θ.length) (n₂ := Θ'.length + 1)
    (c := Γ.length + Θ.length + Θ'.length) rfl
    (by show (C :: (Γ ++ Θ)).length = _; simp only [List.length_cons, List.length_append]) rfl
    (by omega) (f := prefixAt (Γ.length + Θ.length + Θ'.length) [.right])
    (fun u v _ _ e => prefixAt_injective _ _ e) (fun u hu => prefixAt_of_lt hu)
  rw [cutWires_map_prefixAt,
    map_move_agree (GDeriv.staticBlocks_hold_lt d₂b)
      (parTensor_b Γ.length Θ.length Θ'.length)] at hout
  -- the reduct's inner cut, along `B`, under the outer naming, its interface sent to the `l` routes
  have hin := isFusion_cutAt_push d₁ 0 hk₁ d₂a 0 hl₁ hd₁ (A := B) (o := Γ.length + 1)
    (n₂ := Θ.length + 1) (c := Γ.length + 1 + Θ.length) rfl rfl rfl (by omega)
    (σ := freshen (fun u => prefixAt (Γ.length + Θ.length + Θ'.length) [.right]
      (cutLeftAddr 0 (Γ.length + Θ.length + 1) (Γ.length + Θ.length + Θ'.length) u))
      (Γ.length + 1 + Θ.length) (Γ.length + Θ.length + Θ'.length) [.left])
    (ρ := fun u => prefixAt (Γ.length + Θ.length + Θ'.length) [.right]
      (cutLeftAddr 0 (Γ.length + Θ.length + 1) (Γ.length + Θ.length + Θ'.length) u))
    (freshen_injBelow
      (fun u v hu hv e => cutLeftAddr_injBelow (by omega) (by omega) (by omega)
        (prefixAt_injective _ _ e))
      (parTensor_avoid Γ.length Θ.length Θ'.length))
    (fun u hu => freshen_lt hu)
  rw [cutWires_map_freshen,
    map_move_agree (GDeriv.staticBlocks_hold_lt d₁) (parTensor_d Γ.length Θ.length Θ'.length),
    map_move_agree (GDeriv.staticBlocks_hold_lt d₂a)
      (parTensor_a Γ.length Θ.length Θ'.length)] at hin
  -- the right `⊗` premise is inert for the inner wires (F4); the two fusions compose (F2)
  have h₄ := fusionLaws.inert _ _ _ (d₂b.staticBlocks.map (Block.move fun u =>
      cutRightAddr Γ.length 0 (Θ.length + Θ'.length + 1) (Γ.length + Θ.length + Θ'.length)
        (tensorAddrR Θ.length u)))
    (forall_mem_map_move (P := fun u => ¬ AtEnd (cutWires B (Γ.length + Θ.length + Θ'.length,
      [.left]) (Γ.length + Θ.length + Θ'.length + 1, [.left])) u) fun v hv =>
        parTensor_inert B Γ.length Θ.length Θ'.length v (GDeriv.staticBlocks_hold_lt d₂b v hv)) hin
  have h₂ := fusionLaws.append _ _ _ _ _ ?_ h₄ hout
  · refine presEquiv_cutAt (.par d₁) 0 hk (.tensor d₂a d₂b) 0 hl hd (A := B.par C)
      (o := Γ.length) (n₂ := Θ.length + Θ'.length + 1) (c := Γ.length + Θ.length + Θ'.length) rfl
      rfl (by simp only [List.length_cons, List.length_append]) (by omega) ?_
    show IsFusion _ ((d₁.staticBlocks.map (Block.move parAddr)).map (Block.move _) ++
      (d₂a.staticBlocks.map (Block.move tensorAddrL) ++
        d₂b.staticBlocks.map (Block.move (tensorAddrR Θ.length))).map (Block.move _)) _
    rw [List.map_append, map_move_map_move, map_move_map_move, map_move_map_move, cutWires_par]
    simp only [child, List.nil_append]
    rw [← List.append_assoc]
    exact h₂
  · have := endsNodup_cutWires_of_root_ne (B.par C) (w := (Γ.length + Θ.length + Θ'.length, []))
      (v := (Γ.length + Θ.length + Θ'.length + 1, [])) (by simp)
    rw [cutWires_par] at this
    simpa only [child, List.nil_append] using this

end KeyCases

/-! ## The commutations and the exchanges -/

section Commutations

/-! ### Root maps -/

private theorem parL_d₁ (g m c k : Nat) (hk : k < g) (hm : 1 ≤ m) (hc : g + m = c + 1) :
    ∀ u : SequentVertex, u.1 < g + 1 + 1 →
      parAddr (cutLeftAddr (k + 2) (g + 1 + 1) (c + 1) u)
        = cutLeftAddr (k + 1) (g + 1) c (parAddr u) := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ (2 ≤ j ∧ j < k + 2) ∨ j = k + 2 ∨ k + 2 < j) with
    h | h | h | h | h <;> addr

private theorem parL_d₂ (g m c l : Nat) (hg : 1 ≤ g) (hc : g + m = c + 1) :
    ∀ u : SequentVertex, u.1 < m →
      parAddr (cutRightAddr (g + 1) l m (c + 1) u) = cutRightAddr g l m c u := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j < l ∨ j = l ∨ l < j) with h | h | h <;> addr

private theorem tensorLR_b (ga gb m c k : Nat) (hka : ga ≤ k) (hk : k < ga + gb) (hm : 1 ≤ m)
    (hc : ga + gb + m = c + 1) :
    ∀ u : SequentVertex, u.1 < gb + 1 →
      tensorAddrR ga (cutLeftAddr (k - ga + 1) (gb + 1) (c - ga) u) =
        cutLeftAddr (k + 1) (ga + gb + 1) c (tensorAddrR ga u) := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ (1 ≤ j ∧ j < k - ga + 1) ∨ j = k - ga + 1 ∨ k - ga + 1 < j) with
    h | h | h | h <;> addr

private theorem tensorLR_d (ga gb m c l : Nat) (hgb : 1 ≤ gb) (hc : ga + gb + m = c + 1) :
    ∀ u : SequentVertex, u.1 < m →
      tensorAddrR ga (cutRightAddr gb l m (c - ga) u) = cutRightAddr (ga + gb) l m c u := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j < l ∨ j = l ∨ l < j) with h | h | h <;> addr

private theorem tensorLR_a (ga gb c k : Nat) (hka : ga ≤ k) :
    ∀ u : SequentVertex, u.1 < ga + 1 →
      tensorAddrL u = cutLeftAddr (k + 1) (ga + gb + 1) c (tensorAddrL u) := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ 1 ≤ j) with h | h <;> addr

private theorem tensorLR_lt (ga gb m c k : Nat) (hka : ga ≤ k) (hk : k < ga + gb) (hm : 1 ≤ m)
    (hc : ga + gb + m = c + 1) :
    ∀ u : SequentVertex, u.1 < ga + 1 → (cutLeftAddr (k + 1) (ga + gb + 1) c (tensorAddrL u)).1 < c
      := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ 1 ≤ j) with h | h <;> addr


private theorem exchL_d₁ (o c k i : Nat) (hk : k < o + 1) (hi : i + 1 < o + 1)
    (hki : k ≠ i ∧ k ≠ i + 1) (hc : o ≤ c) :
    ∀ u : SequentVertex, u.1 < o + 1 →
      blockAddr (if i < k then i else i - 1) 1 1 (cutLeftAddr k (o + 1) c u) =
        cutLeftAddr k (o + 1) c (blockAddr i 1 1 u) := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  by_cases hik : i < k <;> simp only [hik, ↓reduceIte] <;>
    rcases (by omega : j < k ∨ j = k ∨ k < j) with h₁ | h₁ | h₁ <;>
    rcases (by omega : j < i ∨ j = i ∨ j = i + 1 ∨ i + 1 < j) with h₂ | h₂ | h₂ | h₂ <;> addr

private theorem exchL_d₂ (o m c k l i : Nat) (hk : k < o + 1) (hi : i + 1 < o + 1)
    (hki : k ≠ i ∧ k ≠ i + 1) (hc : o + m = c + 1) :
    ∀ u : SequentVertex, u.1 < m →
      blockAddr (if i < k then i else i - 1) 1 1 (cutRightAddr o l m c u) = cutRightAddr o l m c u
        := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  by_cases hik : i < k <;> simp only [hik, ↓reduceIte] <;>
    rcases (by omega : j < l ∨ j = l ∨ l < j) with h | h | h <;> addr

private theorem exchLCut_d₁ (o c k i : Nat) (hi : i + 1 < o + 1) (hki : k = i ∨ k = i + 1) :
    ∀ u : SequentVertex, u.1 < o + 1 →
      cutLeftAddr k (o + 1) c (blockAddr i 1 1 u) = cutLeftAddr (if k
        = i then i + 1 else i) (o + 1) c u := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  by_cases hik : k = i <;> simp only [hik, ↓reduceIte] <;>
    rcases (by omega : j < i ∨ j = i ∨ j = i + 1 ∨ i + 1 < j) with h | h | h | h <;> addr

private theorem exchR_d₁ (o m c k l i : Nat) (hk : k < o + 1) (hi : i + 1 < m)
    (hli : l ≠ i ∧ l ≠ i + 1) (hl : l < m) (hc : o + m = c + 1) :
    ∀ u : SequentVertex, u.1 < o + 1 →
      blockAddr (o + (if i < l then i else i - 1)) 1 1 (cutLeftAddr k (o + 1) c u) =
        cutLeftAddr k (o + 1) c u := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  by_cases hil : i < l <;> simp only [hil, ↓reduceIte] <;>
    rcases (by omega : j < k ∨ j = k ∨ k < j) with h | h | h <;> addr

private theorem exchR_d₂ (o m c l i : Nat) (hi : i + 1 < m) (hli : l ≠ i ∧ l ≠ i + 1)
    (hc : o + m = c + 1) :
    ∀ u : SequentVertex, u.1 < m →
      blockAddr (o + (if i < l then i else i - 1)) 1 1 (cutRightAddr o l m c u) =
        cutRightAddr o l m c (blockAddr i 1 1 u) := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  by_cases hil : i < l <;> simp only [hil, ↓reduceIte] <;>
    rcases (by omega : j < l ∨ j = l ∨ l < j) with h₁ | h₁ | h₁ <;>
    rcases (by omega : j < i ∨ j = i ∨ j = i + 1 ∨ i + 1 < j) with h₂ | h₂ | h₂ | h₂ <;> addr

private theorem exchRCut_d₂ (o m c l i : Nat) (hi : i + 1 < m) (hli : l = i ∨ l = i + 1) :
    ∀ u : SequentVertex, u.1 < m →
      cutRightAddr o l m c (blockAddr i 1 1 u) = cutRightAddr o (if l = i then i + 1 else i) m c u
        := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  by_cases hil : l = i <;> simp only [hil, ↓reduceIte] <;>
    rcases (by omega : j < i ∨ j = i ∨ j = i + 1 ∨ i + 1 < j) with h | h | h | h <;> addr


private theorem parR_d₁ (o θ k : Nat) (hk : k < o + 1) (hθ : 1 ≤ θ) :
    ∀ u : SequentVertex, u.1 < o + 1 →
      blockAddr 0 1 o (parAddr (blockAddr 0 o 2 (cutLeftAddr k (o + 1) (o + θ + 1) u))) =
        cutLeftAddr k (o + 1) (o + θ) u := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j < k ∨ j = k ∨ k < j) with h | h | h <;> addr

private theorem parR_d₂ (o θ l : Nat) :
    ∀ u : SequentVertex, u.1 < θ + 2 →
      blockAddr 0 1 o (parAddr (blockAddr 0 o 2 (cutRightAddr o (l + 2) (θ + 2) (o + θ + 1) u))) =
        cutRightAddr o (l + 1) (θ + 1) (o + θ) (parAddr u) := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ (2 ≤ j ∧ j < l + 2) ∨ j = l + 2 ∨ l + 2 < j) with
    h | h | h | h | h <;> addr

private theorem parR_wire (o θ : Nat) (hθ : 1 ≤ θ) (r : Nat) (hr : r = o + θ ∨ r = o + θ + 1)
    (π : List Branch) : blockAddr 0 1 o (parAddr (blockAddr 0 o 2 (r + 1, π))) = (r, π) := by
  rcases hr with rfl | rfl <;> addr

private theorem tensorRR_d₁ (o ta tb k : Nat) (hk : k < o + 1) (htb : 1 ≤ tb) :
    ∀ u : SequentVertex, u.1 < o + 1 →
      blockAddr 0 (ta + 1) o (tensorAddrR ta (blockAddr 0 o 1 (cutLeftAddr k (o + 1) (o + tb) u))) =
        cutLeftAddr k (o + 1) (o + ta + tb) u := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j < k ∨ j = k ∨ k < j) with h | h | h <;> addr

private theorem tensorRR_b (o ta tb l : Nat) (hla : ta ≤ l) :
    ∀ u : SequentVertex, u.1 < tb + 1 →
      blockAddr 0 (ta + 1) o (tensorAddrR ta (blockAddr 0 o 1
          (cutRightAddr o (l - ta + 1) (tb + 1) (o + tb) u))) =
        cutRightAddr o (l + 1) (ta + tb + 1) (o + ta + tb) (tensorAddrR ta u) := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ (1 ≤ j ∧ j < l - ta + 1) ∨ j = l - ta + 1 ∨ l - ta + 1 < j) with
    h | h | h | h <;> addr

private theorem tensorRR_wire (o ta tb : Nat) (htb : 1 ≤ tb) (r : Nat) (hr : r = 0 ∨ r = 1)
    (π : List Branch) :
    blockAddr 0 (ta + 1) o (tensorAddrR ta (blockAddr 0 o 1 (o + tb + r, π))) =
      (o + ta + tb + r, π) := by
  rcases hr with rfl | rfl <;> addr

private theorem tensorRR_a (o ta tb l : Nat) (hla : ta ≤ l) :
    ∀ u : SequentVertex, u.1 < ta + 1 →
      blockAddr 0 (ta + 1) o (tensorAddrL u) =
        cutRightAddr o (l + 1) (ta + tb + 1) (o + ta + tb) (tensorAddrL u) := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ 1 ≤ j) with h | h <;> addr

private theorem tensorRR_lt (o ta tb l : Nat) (hla : ta ≤ l) (hl : l < ta + tb) :
    ∀ u : SequentVertex, u.1 < ta + 1 →
      (cutRightAddr o (l + 1) (ta + tb + 1) (o + ta + tb) (tensorAddrL u)).1 < o + ta + tb := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ 1 ≤ j) with h | h <;> addr

private theorem tensorLL_avoid (ga gb m c : Nat) (hga : 1 ≤ ga) (hm : 1 ≤ m)
    (hc : ga + gb + m = c + 1) : ∀ u : SequentVertex, u.1 < c - gb → ∀ π : List Branch,
      blockAddr (ga - 1 + 1) (m - 1) gb (tensorAddrL u) ≠ (c, [] ++ π) ∧
        blockAddr (ga - 1 + 1) (m - 1) gb (tensorAddrL u) ≠ (c + 1, [] ++ π) := by
  rintro ⟨j, π'⟩ hu π
  simp only at hu
  rcases (by omega : j = 0 ∨ (1 ≤ j ∧ j < ga) ∨ (ga ≤ j ∧ j < ga + (m - 1)) ∨ ga + (m - 1) ≤ j) with
    h | h | h | h <;> addr

private theorem tensorLL_a (ga gb m c k : Nat) (hk : k < ga) (hm : 1 ≤ m)
    (hc : ga + gb + m = c + 1) : ∀ u : SequentVertex, u.1 < ga + 1 →
      freshen (fun u => blockAddr (ga - 1 + 1) (m - 1) gb (tensorAddrL u)) (c - gb) c []
          (cutLeftAddr (k + 1) (ga + 1) (c - gb) u) =
        cutLeftAddr (k + 1) (ga + gb + 1) c (tensorAddrL u) := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ (1 ≤ j ∧ j < k + 1) ∨ j = k + 1 ∨ k + 1 < j) with
    h | h | h | h <;> addr

private theorem tensorLL_d (ga gb m c l : Nat) (hga : 1 ≤ ga) (hl : l < m)
    (hc : ga + gb + m = c + 1) : ∀ u : SequentVertex, u.1 < m →
      freshen (fun u => blockAddr (ga - 1 + 1) (m - 1) gb (tensorAddrL u)) (c - gb) c []
          (cutRightAddr ga l m (c - gb) u) =
        cutRightAddr (ga + gb) l m c u := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j < l ∨ j = l ∨ l < j) with h | h | h <;> addr

private theorem tensorLL_b (ga gb m c k : Nat) (hk : k < ga) (hm : 1 ≤ m)
    (hc : ga + gb + m = c + 1) : ∀ u : SequentVertex, u.1 < gb + 1 →
      blockAddr (ga - 1 + 1) (m - 1) gb (tensorAddrR (ga - 1 + (m - 1)) u) =
        cutLeftAddr (k + 1) (ga + gb + 1) c (tensorAddrR ga u) := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ 1 ≤ j) with h | h <;> addr

private theorem tensorLL_lt (ga gb m c k : Nat) (hk : k < ga) (hm : 1 ≤ m)
    (hc : ga + gb + m = c + 1) : ∀ u : SequentVertex, u.1 < gb + 1 →
      (cutLeftAddr (k + 1) (ga + gb + 1) c (tensorAddrR ga u)).1 < c := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ 1 ≤ j) with h | h <;> addr

private theorem tensorRL_avoid (o ta tb : Nat) : ∀ u : SequentVertex, u.1 < o + ta →
    ∀ π : List Branch,
      blockAddr 0 1 o (tensorAddrL (blockAddr 0 o 1 u)) ≠ (o + ta + tb, [] ++ π) ∧
        blockAddr 0 1 o (tensorAddrL (blockAddr 0 o 1 u)) ≠ (o + ta + tb + 1, [] ++ π) := by
  rintro ⟨j, π'⟩ hu π
  simp only at hu
  rcases (by omega : j < o ∨ j = o ∨ o < j) with h | h | h <;> addr

private theorem tensorRL_d₁ (o ta tb k : Nat) (hk : k < o + 1) (hta : 1 ≤ ta) :
    ∀ u : SequentVertex, u.1 < o + 1 →
      freshen (fun u => blockAddr 0 1 o (tensorAddrL (blockAddr 0 o 1 u))) (o + ta) (o + ta + tb) []
          (cutLeftAddr k (o + 1) (o + ta) u) =
        cutLeftAddr k (o + 1) (o + ta + tb) u := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j < k ∨ j = k ∨ k < j) with h | h | h <;> addr

private theorem tensorRL_a (o ta tb l : Nat) (hl : l < ta) :
    ∀ u : SequentVertex, u.1 < ta + 1 →
      freshen (fun u => blockAddr 0 1 o (tensorAddrL (blockAddr 0 o 1 u))) (o + ta) (o + ta + tb) []
          (cutRightAddr o (l + 1) (ta + 1) (o + ta) u) =
        cutRightAddr o (l + 1) (ta + tb + 1) (o + ta + tb) (tensorAddrL u) := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ (1 ≤ j ∧ j < l + 1) ∨ j = l + 1 ∨ l + 1 < j) with
    h | h | h | h <;> addr

private theorem tensorRL_b (o ta tb l : Nat) (hl : l < ta) :
    ∀ u : SequentVertex, u.1 < tb + 1 →
      blockAddr 0 1 o (tensorAddrR (o + (ta - 1)) u) =
        cutRightAddr o (l + 1) (ta + tb + 1) (o + ta + tb) (tensorAddrR ta u) := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ 1 ≤ j) with h | h <;> addr

private theorem tensorRL_lt (o ta tb l : Nat) (hl : l < ta) : ∀ u : SequentVertex, u.1 < tb + 1 →
    (cutRightAddr o (l + 1) (ta + tb + 1) (o + ta + tb) (tensorAddrR ta u)).1 < o + ta + tb := by
  rintro ⟨j, π⟩ hj
  simp only at hj
  rcases (by omega : j = 0 ∨ 1 ≤ j) with h | h <;> addr

/-- **A `⅋` of the left premise passes below the cut**: F3 with `parAddr`, which sends the inner
interface to the redex's. -/
theorem staticBlocks_parL {A B : Formula} {Γ L₂ : List Formula} (d₁ : GDeriv (A :: B :: Γ))
    (k : Nat)
    (hk : k + 1 < (Formula.par A B :: Γ).length) (d₂ : GDeriv L₂) (l : Nat)
    (hl : l < L₂.length) (hd : L₂[l] = (Formula.par A B :: Γ)[k + 1].dual)
    (hk' : k + 2 < (A :: B :: Γ).length) (hd' : L₂[l] = (A :: B :: Γ)[k + 2].dual) :
    BlocksPresEquiv (GDeriv.cutAt (.par d₁) (k + 1) hk d₂ l hl hd).staticBlocks
      (GDeriv.par (GDeriv.cutAt d₁ (k + 2) hk' d₂ l hl hd')).staticBlocks := by
  have hk₀ : k < Γ.length := by simp only [List.length_cons] at hk; omega
  obtain ⟨c, hc⟩ : ∃ c, Γ.length + L₂.length = c + 1 := ⟨Γ.length + L₂.length - 1, by omega⟩
  have hin := isFusion_cutAt_push d₁ (k + 2) hk' d₂ l hl hd' (A := (A :: B :: Γ)[k + 2])
    (o := Γ.length + 1) (n₂ := L₂.length) (c := c + 1) rfl rfl rfl (by omega)
    (σ := parAddr) (ρ := parAddr) (fun u v _ _ e => parAddr_injective e) (fun _ _ => rfl)
  rw [cutWires_map_roots (c := c) (fun π => parAddr_ge (by omega))
      (fun π => by rw [parAddr_ge (by omega)]; congr 1),
    map_move_agree (GDeriv.staticBlocks_hold_lt d₁) (parL_d₁ Γ.length L₂.length c k hk₀
      (by omega) hc),
    map_move_agree (GDeriv.staticBlocks_hold_lt d₂) (parL_d₂ Γ.length L₂.length c l
      (by omega) hc)] at hin
  refine presEquiv_cutAt (.par d₁) (k + 1) hk d₂ l hl hd (A := (A :: B :: Γ)[k + 2])
    (o := Γ.length) (n₂ := L₂.length) (c := c) rfl rfl rfl hc ?_
  show IsFusion _ ((d₁.staticBlocks.map (Block.move parAddr)).map _ ++ _) _
  rw [map_move_map_move]
  exact hin

/-- **A `⊗` of the left premise passes below the cut, the cut formula in its right premise**: F3
with `tensorAddrR`, F4 for the left premise. -/
theorem staticBlocks_tensorLR {A B : Formula} {Γa Γb L₂ : List Formula} (d₁a : GDeriv (A :: Γa))
    (d₁b : GDeriv (B :: Γb)) (k : Nat) (hka : Γa.length ≤ k)
    (hk : k + 1 < (Formula.tensor A B :: (Γa ++ Γb)).length) (d₂ : GDeriv L₂) (l : Nat)
    (hl : l < L₂.length) (hd : L₂[l] = (Formula.tensor A B :: (Γa ++ Γb))[k + 1].dual)
    (hk' : k - Γa.length + 1 < (B :: Γb).length)
    (hd' : L₂[l] = (B :: Γb)[k - Γa.length + 1].dual)
    (h : Formula.tensor A B :: (Γa ++ (Γb.eraseIdx (k - Γa.length) ++ L₂.eraseIdx l)) =
      (Formula.tensor A B :: (Γa ++ Γb)).eraseIdx (k + 1) ++ L₂.eraseIdx l) :
    BlocksPresEquiv (GDeriv.cutAt (.tensor d₁a d₁b) (k + 1) hk d₂ l hl hd).staticBlocks
      ((GDeriv.tensor d₁a (GDeriv.cutAt d₁b
        (k - Γa.length + 1) hk' d₂ l hl hd')).cast h).staticBlocks := by
  rw [GDeriv.staticBlocks_cast]
  have hk₀ : k < Γa.length + Γb.length := by
    simp only [List.length_cons, List.length_append] at hk; omega
  obtain ⟨c, hc⟩ : ∃ c, Γa.length + Γb.length + L₂.length = c + 1 :=
    ⟨Γa.length + Γb.length + L₂.length - 1, by omega⟩
  have hA : (B :: Γb)[k - Γa.length + 1] = (Formula.tensor A B :: (Γa ++ Γb))[k + 1] := by
    simp only [List.getElem_cons_succ]
    rw [List.getElem_append_right (by omega)]
  have hin := isFusion_cutAt_push d₁b (k - Γa.length + 1) hk' d₂ l hl hd'
    (A := (Formula.tensor A B :: (Γa ++ Γb))[k + 1]) (o := Γb.length) (n₂ := L₂.length)
    (c := c - Γa.length) hA rfl rfl (by omega) (σ := tensorAddrR Γa.length)
    (ρ := tensorAddrR Γa.length) (fun u v _ _ e => tensorAddrR_injective e) (fun _ _ => rfl)
  rw [cutWires_map_roots (c := c) (fun π => by rw [tensorAddrR_ge (by omega)]; congr 1; omega)
      (fun π => by rw [tensorAddrR_ge (by omega)]; congr 1; omega),
    map_move_agree (GDeriv.staticBlocks_hold_lt d₁b)
      (tensorLR_b Γa.length Γb.length L₂.length c k hka hk₀ (by omega) hc),
    map_move_agree (GDeriv.staticBlocks_hold_lt d₂)
      (tensorLR_d Γa.length Γb.length L₂.length c l (by omega) hc)] at hin
  have h₄ := fusionLaws.inert _ _ _ (d₁a.staticBlocks.map (Block.move fun u =>
      cutLeftAddr (k + 1) (Γa.length + Γb.length + 1) c (tensorAddrL u)))
    (forall_mem_map_move (P := fun u => ¬ AtEnd (cutWires (Formula.tensor A B :: (Γa ++ Γb))[k + 1]
      (c, []) (c + 1, [])) u) fun v hv => not_atEnd_of_lt
      (tensorLR_lt Γa.length Γb.length L₂.length c k hka hk₀ (by omega) hc v
        (GDeriv.staticBlocks_hold_lt d₁a v hv))) hin
  have e₁ : (GDeriv.tensor d₁a (GDeriv.cutAt d₁b
    (k - Γa.length + 1) hk' d₂ l hl hd')).staticBlocks =
      d₁a.staticBlocks.map (Block.move fun u =>
        cutLeftAddr (k + 1) (Γa.length + Γb.length + 1) c (tensorAddrL u)) ++
      (GDeriv.cutAt d₁b (k - Γa.length + 1) hk' d₂ l hl hd').staticBlocks.map
        (Block.move (tensorAddrR Γa.length)) := by
    show d₁a.staticBlocks.map _ ++ _ = _
    rw [map_move_agree (GDeriv.staticBlocks_hold_lt d₁a) (tensorLR_a Γa.length Γb.length c k hka)]
    rfl
  rw [e₁]
  refine fusionLaws.presEquiv_trans _ _ _ ?_ (BlocksPresEquiv.of_perm List.perm_append_comm)
  refine presEquiv_cutAt (.tensor d₁a d₁b) (k + 1) hk d₂ l hl hd
    (A := (Formula.tensor A B :: (Γa ++ Γb))[k + 1]) (o := Γa.length + Γb.length)
    (n₂ := L₂.length) (c := c) rfl (by simp only [List.length_cons, List.length_append]) rfl hc ?_
  show IsFusion _ ((d₁a.staticBlocks.map (Block.move tensorAddrL) ++
    d₁b.staticBlocks.map (Block.move (tensorAddrR Γa.length))).map _ ++ _) _
  rw [List.map_append, map_move_map_move, map_move_map_move]
  refine fusionLaws.perm _ _ _ _ ?_ h₄
  exact List.perm_append_comm.trans (List.Perm.of_eq (List.append_assoc _ _ _).symm)

/-- **An exchange of the left premise, away from the cut formula, passes below the cut**: F3 with
the exchange of the cut's conclusion. -/
theorem staticBlocks_exchL {L L₂ : List Formula} (d₁ : GDeriv L) (i : Nat) (hi : i + 1 < L.length)
    (k : Nat) (hk : k < (Coxeter.swapAt i L).length) (hki : k ≠ i ∧ k ≠ i + 1) (d₂ : GDeriv L₂)
    (l : Nat) (hl : l < L₂.length) (hd : L₂[l] = (Coxeter.swapAt i L)[k].dual)
    (hk' : k < L.length) (hd' : L₂[l] = L[k].dual)
    (h : Coxeter.swapAt (if i < k then i else i - 1) (L.eraseIdx k ++ L₂.eraseIdx l) =
      (Coxeter.swapAt i L).eraseIdx k ++ L₂.eraseIdx l) :
    BlocksPresEquiv (GDeriv.cutAt (d₁.exchAt i) k hk d₂ l hl hd).staticBlocks
      (((GDeriv.cutAt d₁ k hk' d₂ l hl hd').exchAt
        (if i < k then i else i - 1)).cast h).staticBlocks := by
  obtain ⟨o, ho⟩ : ∃ o, L.length = o + 1 := ⟨L.length - 1, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, o + L₂.length = c + 1 := ⟨o + L₂.length - 1, by omega⟩
  have hlen : (L.eraseIdx k ++ L₂.eraseIdx l).length = c := by
    rw [List.length_append, List.length_eraseIdx_of_lt hk', List.length_eraseIdx_of_lt hl]
    omega
  rw [GDeriv.staticBlocks_cast, GDeriv.staticBlocks_exchAt' _ (by rw [hlen]; split <;> omega)]
  have hin := isFusion_cutAt_push d₁ k hk' d₂ l hl hd' (A := L[k]) (o := o)
    (n₂ := L₂.length) (c := c) rfl ho rfl hc (σ := blockAddr (if i < k then i else i - 1) 1 1)
    (ρ := blockAddr (if i < k then i else i - 1) 1 1) (fun u v _ _ e => blockAddr_injective e)
    (fun _ _ => rfl)
  rw [cutWires_map_roots (c := c) (fun π => blockAddr_ge (by split <;> omega))
      (fun π => blockAddr_ge (by split <;> omega)),
    map_move_agree (fun u hu => ho ▸ GDeriv.staticBlocks_hold_lt d₁ u hu)
      (exchL_d₁ o c k i (by omega) (by omega) hki (by omega)),
    map_move_agree (GDeriv.staticBlocks_hold_lt d₂)
      (exchL_d₂ o L₂.length c k l i (by omega) (by omega) hki hc)] at hin
  refine presEquiv_cutAt (d₁.exchAt i) k hk d₂ l hl hd (A := L[k]) (o := o) (n₂ := L₂.length)
    (c := c) (getElem_swapAt hi hk hk' (by unfold blockRoot; by_cases hki' : k < i <;> ite_omega))
    (by rw [Coxeter.length_swapAt, ho]) rfl hc ?_
  rw [GDeriv.staticBlocks_exchAt' _ hi, map_move_map_move]
  exact hin

/-- **An exchange of the left premise moving the cut formula: the cut at its other position**, with
the same inputs. -/
theorem staticBlocks_exchLCut {L L₂ : List Formula} (d₁ : GDeriv L) (i : Nat)
    (hi : i + 1 < L.length)
    (k : Nat) (hk : k < (Coxeter.swapAt i L).length) (hki : k = i ∨ k = i + 1) (d₂ : GDeriv L₂)
    (l : Nat) (hl : l < L₂.length) (hd : L₂[l] = (Coxeter.swapAt i L)[k].dual)
    (hk' : (if k = i then i + 1 else i) < L.length)
    (hd' : L₂[l] = L[if k = i then i + 1 else i].dual)
    (h : L.eraseIdx (if k = i then i + 1 else i) ++ L₂.eraseIdx l =
      (Coxeter.swapAt i L).eraseIdx k ++ L₂.eraseIdx l) :
    BlocksPresEquiv (GDeriv.cutAt (d₁.exchAt i) k hk d₂ l hl hd).staticBlocks
      ((GDeriv.cutAt d₁ (if k = i then i + 1 else i) hk' d₂ l hl hd').cast h).staticBlocks := by
  obtain ⟨o, ho⟩ : ∃ o, L.length = o + 1 := ⟨L.length - 1, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, o + L₂.length = c + 1 := ⟨o + L₂.length - 1, by omega⟩
  rw [GDeriv.staticBlocks_cast]
  refine presEquiv_cutAt (d₁.exchAt i) k hk d₂ l hl hd (A := L[if k = i then i + 1 else i])
    (o := o) (n₂ := L₂.length) (c := c)
    (getElem_swapAt hi hk hk' (by
      rcases hki with rfl | rfl <;> (simp only [blockRoot]; ite_omega; try omega)))
    (by rw [Coxeter.length_swapAt, ho]) rfl hc ?_
  rw [GDeriv.staticBlocks_exchAt' _ hi, map_move_map_move,
    map_move_agree (fun u hu => ho ▸ GDeriv.staticBlocks_hold_lt d₁ u hu)
      (exchLCut_d₁ o c k i (by omega) hki),
    staticBlocks_cutAt_eq d₁ _ hk' d₂ l hl hd' rfl ho rfl hc]
  exact isFusion_fuseBlocks _ _

/-- **An exchange of the right premise, away from the cut formula, passes below the cut.** -/
theorem staticBlocks_exchR {L₁ L : List Formula} (d₁ : GDeriv L₁) (k : Nat) (hk : k < L₁.length)
    (d₂ : GDeriv L) (i : Nat) (hi : i + 1 < L.length) (l : Nat)
    (hl : l < (Coxeter.swapAt i L).length) (hli : l ≠ i ∧ l ≠ i + 1)
    (hd : (Coxeter.swapAt i L)[l] = L₁[k].dual) (hl' : l < L.length) (hd' : L[l] = L₁[k].dual)
    (h : Coxeter.swapAt ((L₁.eraseIdx k).length + (if i < l then i else i - 1))
        (L₁.eraseIdx k ++ L.eraseIdx l) = L₁.eraseIdx k ++ (Coxeter.swapAt i L).eraseIdx l) :
    BlocksPresEquiv (GDeriv.cutAt d₁ k hk (d₂.exchAt i) l hl hd).staticBlocks
      (((GDeriv.cutAt d₁ k hk d₂ l hl' hd').exchAt
        ((L₁.eraseIdx k).length + (if i < l then i else i - 1))).cast h).staticBlocks := by
  obtain ⟨o, ho⟩ : ∃ o, L₁.length = o + 1 := ⟨L₁.length - 1, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, o + L.length = c + 1 := ⟨o + L.length - 1, by omega⟩
  have he : (L₁.eraseIdx k).length = o := by rw [List.length_eraseIdx_of_lt hk]; omega
  have hlen : (L₁.eraseIdx k ++ L.eraseIdx l).length = c := by
    rw [List.length_append, List.length_eraseIdx_of_lt hk, List.length_eraseIdx_of_lt hl']
    omega
  rw [GDeriv.staticBlocks_cast, GDeriv.staticBlocks_exchAt' _ (by rw [hlen, he]; split <;> omega),
    he]
  have hin := isFusion_cutAt_push d₁ k hk d₂ l hl' hd' (A := L₁[k]) (o := o)
    (n₂ := L.length) (c := c) rfl ho rfl hc (σ := blockAddr (o + (if i < l then i else i - 1)) 1 1)
    (ρ := blockAddr (o + (if i < l then i else i - 1)) 1 1) (fun u v _ _ e => blockAddr_injective e)
    (fun _ _ => rfl)
  rw [cutWires_map_roots (c := c) (fun π => blockAddr_ge (by split <;> omega))
      (fun π => blockAddr_ge (by split <;> omega)),
    map_move_agree (fun u hu => ho ▸ GDeriv.staticBlocks_hold_lt d₁ u hu)
      (exchR_d₁ o L.length c k l i (by omega) hi hli hl' hc),
    map_move_agree (GDeriv.staticBlocks_hold_lt d₂)
      (exchR_d₂ o L.length c l i hi hli hc)] at hin
  refine presEquiv_cutAt d₁ k hk (d₂.exchAt i) l hl hd (A := L₁[k]) (o := o)
    (n₂ := L.length) (c := c) rfl ho (Coxeter.length_swapAt i L) hc ?_
  rw [GDeriv.staticBlocks_exchAt' _ hi, map_move_map_move]
  exact hin

/-- **An exchange of the right premise moving the cut formula: the cut at its other position.** -/
theorem staticBlocks_exchRCut {L₁ L : List Formula} (d₁ : GDeriv L₁) (k : Nat) (hk : k < L₁.length)
    (d₂ : GDeriv L) (i : Nat) (hi : i + 1 < L.length) (l : Nat)
    (hl : l < (Coxeter.swapAt i L).length) (hli : l = i ∨ l = i + 1)
    (hd : (Coxeter.swapAt i L)[l] = L₁[k].dual) (hl' : (if l = i then i + 1 else i) < L.length)
    (hd' : L[if l = i then i + 1 else i] = L₁[k].dual)
    (h : L₁.eraseIdx k ++ L.eraseIdx (if l = i then i + 1 else i) =
      L₁.eraseIdx k ++ (Coxeter.swapAt i L).eraseIdx l) :
    BlocksPresEquiv (GDeriv.cutAt d₁ k hk (d₂.exchAt i) l hl hd).staticBlocks
      ((GDeriv.cutAt d₁ k hk d₂ (if l = i then i + 1 else i) hl' hd').cast h).staticBlocks := by
  obtain ⟨o, ho⟩ : ∃ o, L₁.length = o + 1 := ⟨L₁.length - 1, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, o + L.length = c + 1 := ⟨o + L.length - 1, by omega⟩
  rw [GDeriv.staticBlocks_cast]
  refine presEquiv_cutAt d₁ k hk (d₂.exchAt i) l hl hd (A := L₁[k]) (o := o)
    (n₂ := L.length) (c := c) rfl ho (Coxeter.length_swapAt i L) hc ?_
  rw [GDeriv.staticBlocks_exchAt' _ hi, map_move_map_move,
    map_move_agree (GDeriv.staticBlocks_hold_lt d₂) (exchRCut_d₂ o L.length c l i hi hli),
    staticBlocks_cutAt_eq d₁ k hk d₂ _ hl' hd' rfl ho rfl hc]
  exact isFusion_fuseBlocks _ _

/-- **A `⅋` of the right premise passes below the cut**, at its position (`GDeriv.parAt`): F3 with
the front word, `parAddr` and the back word, which send the inner interface to the redex's. -/
theorem staticBlocks_parR {C D : Formula} {L₁ Θ : List Formula} (d₁ : GDeriv L₁) (k : Nat)
    (hk : k < L₁.length) (d₂ : GDeriv (C :: D :: Θ)) (l : Nat)
    (hl : l + 1 < (Formula.par C D :: Θ).length) (hd : (Formula.par C D :: Θ)[l + 1] = L₁[k].dual)
    (hl' : l + 2 < (C :: D :: Θ).length) (hd' : (C :: D :: Θ)[l + 2] = L₁[k].dual) :
    BlocksPresEquiv (GDeriv.cutAt d₁ k hk (.par d₂) (l + 1) hl hd).staticBlocks
      (GDeriv.parAt (L₁.eraseIdx k) (GDeriv.cutAt d₁ k hk d₂ (l + 2) hl' hd')).staticBlocks := by
  obtain ⟨o, ho⟩ : ∃ o, L₁.length = o + 1 := ⟨L₁.length - 1, by omega⟩
  have hθ : l < Θ.length := by simp only [List.length_cons] at hl; omega
  have he : (L₁.eraseIdx k).length = o := by rw [List.length_eraseIdx_of_lt hk]; omega
  have ep := GDeriv.staticBlocks_parAt (L₁.eraseIdx k) (A := C) (B := D) (Y := Θ.eraseIdx l)
    (GDeriv.cutAt d₁ k hk d₂ (l + 2) hl' hd')
  rw [ep, he]
  have hin := isFusion_cutAt_push d₁ k hk d₂ (l + 2) hl' hd' (A := L₁[k]) (o := o)
    (n₂ := Θ.length + 2) (c := o + Θ.length + 1) rfl ho rfl (by omega)
    (σ := fun u => blockAddr 0 1 o (parAddr (blockAddr 0 o 2 u)))
    (ρ := fun u => blockAddr 0 1 o (parAddr (blockAddr 0 o 2 u)))
    (fun u v _ _ e => blockAddr_injective (parAddr_injective (blockAddr_injective e)))
    (fun _ _ => rfl)
  rw [cutWires_map_roots (c := o + Θ.length) (parR_wire o Θ.length (by omega) _ (.inl rfl))
      (parR_wire o Θ.length (by omega) _ (.inr rfl)),
    map_move_agree (fun u hu => ho ▸ GDeriv.staticBlocks_hold_lt d₁ u hu)
      (parR_d₁ o Θ.length k (by omega) (by omega)),
    map_move_agree (GDeriv.staticBlocks_hold_lt d₂) (parR_d₂ o Θ.length l)] at hin
  refine presEquiv_cutAt d₁ k hk (.par d₂) (l + 1) hl hd (A := L₁[k]) (o := o)
    (n₂ := Θ.length + 1) (c := o + Θ.length) rfl ho rfl (by omega) ?_
  show IsFusion _ (_ ++ (d₂.staticBlocks.map (Block.move parAddr)).map _) _
  rw [map_move_map_move]
  exact hin

/-- **A `⊗` of the right premise passes below the cut, the cut formula in its right premise**, at
its position (`GDeriv.tensorAtR`): F3 with the front word, `tensorAddrR` and the back word; F4 for
the left premise. -/
theorem staticBlocks_tensorRR {C D : Formula} {L₁ Θa Θb : List Formula} (d₁ : GDeriv L₁) (k : Nat)
    (hk : k < L₁.length) (d₂a : GDeriv (C :: Θa)) (d₂b : GDeriv (D :: Θb)) (l : Nat)
    (hla : Θa.length ≤ l) (hl : l + 1 < (Formula.tensor C D :: (Θa ++ Θb)).length)
    (hd : (Formula.tensor C D :: (Θa ++ Θb))[l + 1] = L₁[k].dual)
    (hl' : l - Θa.length + 1 < (D :: Θb).length)
    (hd' : (D :: Θb)[l - Θa.length + 1] = L₁[k].dual)
    (h : L₁.eraseIdx k ++ Formula.tensor C D :: (Θa ++ Θb.eraseIdx (l - Θa.length)) =
      L₁.eraseIdx k ++ (Formula.tensor C D :: (Θa ++ Θb)).eraseIdx (l + 1)) :
    BlocksPresEquiv (GDeriv.cutAt d₁ k hk (.tensor d₂a d₂b) (l + 1) hl hd).staticBlocks
      ((GDeriv.tensorAtR (L₁.eraseIdx k) d₂a
        (GDeriv.cutAt d₁ k hk d₂b (l - Θa.length + 1) hl' hd')).cast h).staticBlocks := by
  obtain ⟨o, ho⟩ : ∃ o, L₁.length = o + 1 := ⟨L₁.length - 1, by omega⟩
  have hl₀ : l < Θa.length + Θb.length := by
    simp only [List.length_cons, List.length_append] at hl; omega
  have he : (L₁.eraseIdx k).length = o := by rw [List.length_eraseIdx_of_lt hk]; omega
  have ep := GDeriv.staticBlocks_tensorAtR (L₁.eraseIdx k) (A := C) (B := D) (Y := Θa)
    (Z := Θb.eraseIdx (l - Θa.length)) d₂a (GDeriv.cutAt d₁ k hk d₂b (l - Θa.length + 1) hl' hd')
  rw [GDeriv.staticBlocks_cast, ep, he]
  have hin := isFusion_cutAt_push d₁ k hk d₂b (l - Θa.length + 1) hl' hd' (A := L₁[k])
    (o := o) (n₂ := Θb.length + 1) (c := o + Θb.length) rfl ho rfl (by omega)
    (σ := fun u => blockAddr 0 (Θa.length + 1) o (tensorAddrR Θa.length (blockAddr 0 o 1 u)))
    (ρ := fun u => blockAddr 0 (Θa.length + 1) o (tensorAddrR Θa.length (blockAddr 0 o 1 u)))
    (fun u v _ _ e => blockAddr_injective (tensorAddrR_injective (blockAddr_injective e)))
    (fun _ _ => rfl)
  rw [cutWires_map_roots (c := o + Θa.length + Θb.length)
      (by simpa using tensorRR_wire o Θa.length Θb.length (by omega) 0 (.inl rfl))
      (tensorRR_wire o Θa.length Θb.length (by omega) 1 (.inr rfl)),
    map_move_agree (fun u hu => ho ▸ GDeriv.staticBlocks_hold_lt d₁ u hu)
      (tensorRR_d₁ o Θa.length Θb.length k (by omega) (by omega)),
    map_move_agree (GDeriv.staticBlocks_hold_lt d₂b)
      (tensorRR_b o Θa.length Θb.length l hla)] at hin
  have h₄ := fusionLaws.inert _ _ _ (d₂a.staticBlocks.map (Block.move fun u =>
      cutRightAddr o (l + 1) (Θa.length + Θb.length + 1) (o + Θa.length + Θb.length)
        (tensorAddrL u)))
    (forall_mem_map_move (P := fun u => ¬ AtEnd (cutWires L₁[k] (o + Θa.length + Θb.length, [])
      (o + Θa.length + Θb.length + 1, [])) u) fun v hv => not_atEnd_of_lt
      (tensorRR_lt o Θa.length Θb.length l hla hl₀ v (GDeriv.staticBlocks_hold_lt d₂a v hv))) hin
  rw [map_move_agree (GDeriv.staticBlocks_hold_lt d₂a) (tensorRR_a o Θa.length Θb.length l hla)]
  refine fusionLaws.presEquiv_trans _ _ _ ?_ (BlocksPresEquiv.of_perm List.perm_append_comm)
  refine presEquiv_cutAt d₁ k hk (.tensor d₂a d₂b) (l + 1) hl hd (A := L₁[k]) (o := o)
    (n₂ := Θa.length + Θb.length + 1) (c := o + Θa.length + Θb.length) rfl ho
    (by simp only [List.length_cons, List.length_append]) (by omega) ?_
  show IsFusion _ (_ ++ (d₂a.staticBlocks.map (Block.move tensorAddrL) ++
    d₂b.staticBlocks.map (Block.move (tensorAddrR Θa.length))).map _) _
  rw [List.map_append, map_move_map_move, map_move_map_move]
  refine fusionLaws.perm _ _ _ _ ?_ h₄
  rw [List.append_assoc]
  exact List.perm_append_comm.append_left _

/-- **A `⊗` of the left premise passes below the cut, the cut formula in its left premise**: the
inner cut is pushed under the tensor's naming and the exchange word, its interface sent straight to
the redex's (F3, freshened, since the right premise's roots meet the inner index); F4 for the right
premise. -/
theorem staticBlocks_tensorLL {A B : Formula} {Γa Γb L₂ : List Formula} (d₁a : GDeriv (A :: Γa))
    (d₁b : GDeriv (B :: Γb)) (k : Nat) (hka : k < Γa.length)
    (hk : k + 1 < (Formula.tensor A B :: (Γa ++ Γb)).length) (d₂ : GDeriv L₂) (l : Nat)
    (hl : l < L₂.length) (hd : L₂[l] = (Formula.tensor A B :: (Γa ++ Γb))[k + 1].dual)
    (hk' : k + 1 < (A :: Γa).length) (hd' : L₂[l] = (A :: Γa)[k + 1].dual)
    (h : Coxeter.swapWord
        (Coxeter.blockWord ((Γa.eraseIdx k).length + 1) (L₂.eraseIdx l).length Γb.length)
        (Formula.tensor A B :: ((Γa.eraseIdx k ++ L₂.eraseIdx l) ++ Γb)) =
      (Formula.tensor A B :: (Γa ++ Γb)).eraseIdx (k + 1) ++ L₂.eraseIdx l) :
    BlocksPresEquiv (GDeriv.cutAt (.tensor d₁a d₁b) (k + 1) hk d₂ l hl hd).staticBlocks
      (((GDeriv.tensor (GDeriv.cutAt d₁a (k + 1) hk' d₂ l hl hd') d₁b).exchWord
        (Coxeter.blockWord ((Γa.eraseIdx k).length + 1)
          (L₂.eraseIdx l).length Γb.length)).cast h).staticBlocks := by
  obtain ⟨c, hc⟩ : ∃ c, Γa.length + Γb.length + L₂.length = c + 1 :=
    ⟨Γa.length + Γb.length + L₂.length - 1, by omega⟩
  have e₁ : (Γa.eraseIdx k).length = Γa.length - 1 := List.length_eraseIdx_of_lt hka
  have e₂ : (L₂.eraseIdx l).length = L₂.length - 1 := List.length_eraseIdx_of_lt hl
  have hV : (Γa.eraseIdx k).length + 1 + (L₂.eraseIdx l).length + Γb.length ≤
      (Formula.tensor A B :: ((Γa.eraseIdx k ++ L₂.eraseIdx l) ++ Γb)).length := by
    simp only [List.length_cons, List.length_append]
    omega
  have e₃ : (Γa.eraseIdx k ++ L₂.eraseIdx l).length = Γa.length - 1 + (L₂.length - 1) := by
    rw [List.length_append, e₁, e₂]
  rw [GDeriv.staticBlocks_cast, GDeriv.staticBlocks_exchWord_blockWord _ hV, e₁, e₂]
  show (_ ++ d₁b.staticBlocks.map (Block.move (tensorAddrR (Γa.eraseIdx k
    ++ L₂.eraseIdx l).length))).map
    _ |> BlocksPresEquiv _
  rw [e₃, List.map_append, map_move_map_move, map_move_map_move,
    map_move_agree (GDeriv.staticBlocks_hold_lt d₁b)
      (tensorLL_b Γa.length Γb.length L₂.length c k hka (by omega) hc)]
  -- the inner cut, under the tensor's naming and the word, its interface sent to the redex's
  have hin := isFusion_cutAt_push d₁a (k + 1) hk' d₂ l hl hd'
    (A := (Formula.tensor A B :: (Γa ++ Γb))[k + 1]) (o := Γa.length) (n₂ := L₂.length)
    (c := c - Γb.length) (by simp only [List.getElem_cons_succ, List.getElem_append_left hka])
    rfl rfl (by omega)
    (σ := freshen (fun u => blockAddr (Γa.length - 1 + 1) (L₂.length - 1) Γb.length (tensorAddrL u))
      (c - Γb.length) c [])
    (ρ := fun u => blockAddr (Γa.length - 1 + 1) (L₂.length - 1) Γb.length (tensorAddrL u))
    (freshen_injBelow
      (fun u v _ _ e => tensorAddrL_injective (blockAddr_injective e))
      (tensorLL_avoid Γa.length Γb.length L₂.length c (by omega) (by omega) hc))
    (fun u hu => freshen_lt hu)
  rw [cutWires_map_freshen,
    map_move_agree (GDeriv.staticBlocks_hold_lt d₁a)
      (tensorLL_a Γa.length Γb.length L₂.length c k hka (by omega) hc),
    map_move_agree (GDeriv.staticBlocks_hold_lt d₂)
      (tensorLL_d Γa.length Γb.length L₂.length c l (by omega) hl hc)] at hin
  -- the right premise is inert for the wires (F4)
  have h₄ := fusionLaws.inert _ _ _ (d₁b.staticBlocks.map (Block.move fun u =>
      cutLeftAddr (k + 1) (Γa.length + Γb.length + 1) c (tensorAddrR Γa.length u)))
    (forall_mem_map_move (P := fun u => ¬ AtEnd (cutWires (Formula.tensor A B :: (Γa ++ Γb))[k + 1]
      (c, []) (c + 1, [])) u) fun v hv => not_atEnd_of_lt
      (tensorLL_lt Γa.length Γb.length L₂.length c k hka (by omega) hc v
        (GDeriv.staticBlocks_hold_lt d₁b v hv))) hin
  refine presEquiv_cutAt (.tensor d₁a d₁b) (k + 1) hk d₂ l hl hd
    (A := (Formula.tensor A B :: (Γa ++ Γb))[k + 1]) (o := Γa.length + Γb.length)
    (n₂ := L₂.length) (c := c) rfl (by simp only [List.length_cons, List.length_append]) rfl hc ?_
  show IsFusion _ ((d₁a.staticBlocks.map (Block.move tensorAddrL) ++
    d₁b.staticBlocks.map (Block.move (tensorAddrR Γa.length))).map _ ++ _) _
  rw [List.map_append, map_move_map_move, map_move_map_move]
  refine fusionLaws.perm _ _ _ _ ?_ h₄
  rw [List.append_assoc, List.append_assoc]
  exact List.perm_append_comm.append_left _

/-- **A `⊗` of the right premise passes below the cut, the cut formula in its left premise**, at its
position (`GDeriv.tensorAtL`): the inner cut is pushed under the front word, the tensor's naming and
the back word, its interface sent straight to the redex's (F3, freshened); F4 for the right premise.
-/
theorem staticBlocks_tensorRL {C D : Formula} {L₁ Θa Θb : List Formula} (d₁ : GDeriv L₁) (k : Nat)
    (hk : k < L₁.length) (d₂a : GDeriv (C :: Θa)) (d₂b : GDeriv (D :: Θb)) (l : Nat)
    (hla : l < Θa.length) (hl : l + 1 < (Formula.tensor C D :: (Θa ++ Θb)).length)
    (hd : (Formula.tensor C D :: (Θa ++ Θb))[l + 1] = L₁[k].dual)
    (hl' : l + 1 < (C :: Θa).length) (hd' : (C :: Θa)[l + 1] = L₁[k].dual)
    (h : L₁.eraseIdx k ++ Formula.tensor C D :: (Θa.eraseIdx l ++ Θb) =
      L₁.eraseIdx k ++ (Formula.tensor C D :: (Θa ++ Θb)).eraseIdx (l + 1)) :
    BlocksPresEquiv (GDeriv.cutAt d₁ k hk (.tensor d₂a d₂b) (l + 1) hl hd).staticBlocks
      ((GDeriv.tensorAtL (L₁.eraseIdx k) (GDeriv.cutAt d₁ k hk d₂a (l + 1) hl' hd') d₂b).cast
        h).staticBlocks := by
  obtain ⟨o, ho⟩ : ∃ o, L₁.length = o + 1 := ⟨L₁.length - 1, by omega⟩
  have he : (L₁.eraseIdx k).length = o := by rw [List.length_eraseIdx_of_lt hk]; omega
  have he' : (L₁.eraseIdx k ++ Θa.eraseIdx l).length = o + (Θa.length - 1) := by
    rw [List.length_append, he, List.length_eraseIdx_of_lt hla]
  have ep := GDeriv.staticBlocks_tensorAtL (L₁.eraseIdx k) (A := C) (B := D) (Y := Θa.eraseIdx l)
    (Z := Θb) (GDeriv.cutAt d₁ k hk d₂a (l + 1) hl' hd') d₂b
  rw [GDeriv.staticBlocks_cast, ep, he', he,
    map_move_agree (GDeriv.staticBlocks_hold_lt d₂b) (tensorRL_b o Θa.length Θb.length l hla)]
  have hin := isFusion_cutAt_push d₁ k hk d₂a (l + 1) hl' hd' (A := L₁[k]) (o := o)
    (n₂ := Θa.length + 1) (c := o + Θa.length) rfl ho rfl (by omega)
    (σ := freshen (fun u => blockAddr 0 1 o (tensorAddrL (blockAddr 0 o 1 u))) (o + Θa.length)
      (o + Θa.length + Θb.length) [])
    (ρ := fun u => blockAddr 0 1 o (tensorAddrL (blockAddr 0 o 1 u)))
    (freshen_injBelow
      (fun u v _ _ e => blockAddr_injective (tensorAddrL_injective (blockAddr_injective e)))
      (tensorRL_avoid o Θa.length Θb.length))
    (fun u hu => freshen_lt hu)
  rw [cutWires_map_freshen,
    map_move_agree (fun u hu => ho ▸ GDeriv.staticBlocks_hold_lt d₁ u hu)
      (tensorRL_d₁ o Θa.length Θb.length k (by omega) (by omega)),
    map_move_agree (GDeriv.staticBlocks_hold_lt d₂a)
      (tensorRL_a o Θa.length Θb.length l hla)] at hin
  have h₄ := fusionLaws.inert _ _ _ (d₂b.staticBlocks.map (Block.move fun u =>
      cutRightAddr o (l + 1) (Θa.length + Θb.length + 1) (o + Θa.length + Θb.length)
        (tensorAddrR Θa.length u)))
    (forall_mem_map_move (P := fun u => ¬ AtEnd (cutWires L₁[k] (o + Θa.length + Θb.length, [])
      (o + Θa.length + Θb.length + 1, [])) u) fun v hv => not_atEnd_of_lt
      (tensorRL_lt o Θa.length Θb.length l hla v (GDeriv.staticBlocks_hold_lt d₂b v hv))) hin
  refine presEquiv_cutAt d₁ k hk (.tensor d₂a d₂b) (l + 1) hl hd (A := L₁[k]) (o := o)
    (n₂ := Θa.length + Θb.length + 1) (c := o + Θa.length + Θb.length) rfl ho
    (by simp only [List.length_cons, List.length_append]) (by omega) ?_
  show IsFusion _ (_ ++ (d₂a.staticBlocks.map (Block.move tensorAddrL) ++
    d₂b.staticBlocks.map (Block.move (tensorAddrR Θa.length))).map _) _
  rw [List.map_append, map_move_map_move, map_move_map_move, ← List.append_assoc]
  exact h₄

end Commutations

/-! ## Preservation: every rule, in every context -/

section Preservation

/-- **A change of presentation of the blocks carries through a fusion** (F1′ and uniqueness). -/
theorem presEquiv_fuseBlocks_congr {W : List Wire} {bs bs' : List Block}
    (h : BlocksPresEquiv bs bs') : BlocksPresEquiv (fuseBlocks W bs) (fuseBlocks W bs') := by
  obtain ⟨out', h₁, h₂⟩ := fusionLaws.presEquiv W bs bs' _ h (isFusion_fuseBlocks W bs)
  exact fusionLaws.presEquiv_trans _ _ _ h₂ (fusionLaws.presEquiv_symm _ _
    (presEquiv_fuseBlocks h₁))

private theorem presEquiv_cast_right {L L' : List Formula} (h : L = L') {X : List Block}
    {d : GDeriv L} (e : BlocksPresEquiv X d.staticBlocks) : BlocksPresEquiv X
      (d.cast h).staticBlocks := by
  subst h
  exact e

/-- **Each of the thirteen rules keeps the static net**, up to presentation. -/
theorem GDeriv.CutRed.staticBlocks {L : List Formula} {D D' : GDeriv L} (h : GDeriv.CutRed D D') :
    BlocksPresEquiv D.staticBlocks D'.staticBlocks := by
  cases h with
  | exchL => exact staticBlocks_exchL _ _ ‹_› _ _ ‹_› _ _ _ _ _ _ _
  | exchLCut => exact staticBlocks_exchLCut _ _ ‹_› _ _ ‹_› _ _ _ _ _ _ _
  | parL => exact staticBlocks_parL _ _ _ _ _ _ _ _ _
  | tensorLL => exact staticBlocks_tensorLL _ _ _ ‹_› _ _ _ _ _ _ _ _
  | tensorLR => exact staticBlocks_tensorLR _ _ _ ‹_› _ _ _ _ _ _ _ _
  | exchR => exact staticBlocks_exchR _ _ _ _ _ ‹_› _ _ ‹_› _ _ _ _
  | exchRCut => exact staticBlocks_exchRCut _ _ _ _ _ ‹_› _ _ ‹_› _ _ _ _
  | parR => exact staticBlocks_parR _ _ _ _ _ _ _ _ _
  | tensorRL => exact staticBlocks_tensorRL _ _ _ _ _ _ ‹_› _ _ _ _ _
  | tensorRR => exact staticBlocks_tensorRR _ _ _ _ _ _ ‹_› _ _ _ _ _
  | tensorPar => exact presEquiv_cast_right _ (staticBlocks_tensorPar _ _ _ _ _ _ _ _ _ _ _ _)
  | parTensor => exact presEquiv_cast_right _ (staticBlocks_parTensor _ _ _ _ _ _ _ _ _ _ _ _)
  | axAx e₁ e₂ h₁ h₂ k l hk hl hd =>
      rw [GDeriv.staticBlocks_cast, GDeriv.staticBlocks_cutAt]
      exact fusionLaws.presEquiv_symm _ _ (axAx_staticBlocks h₁ h₂ hk hl hd)

/-- **One reduction step keeps the static net, in any context**: the static net is compositional
(F3 and append), and at a cut a change of presentation of an operand carries through the fusion
(F1′). -/
theorem GDeriv.Step.staticBlocks {L : List Formula} {D D' : GDeriv L} (h : GDeriv.Step D D') :
    BlocksPresEquiv D.staticBlocks D'.staticBlocks := by
  induction h with
  | root h => exact h.staticBlocks
  | par _ ih => exact ih.map_move parAddr
  | tensorL E _ ih => exact (ih.map_move _).append (fusionLaws.presEquiv_refl _)
  | tensorR D _ ih => exact (fusionLaws.presEquiv_refl _).append (ih.map_move _)
  | exch Γ _ ih => exact ih.map_move _
  | cutL E _ ih =>
      exact presEquiv_fuseBlocks_congr ((ih.map_move _).append (fusionLaws.presEquiv_refl _))
  | cutR D _ ih =>
      exact presEquiv_fuseBlocks_congr ((fusionLaws.presEquiv_refl _).append (ih.map_move _))
  | cast h _ ih =>
      rw [GDeriv.staticBlocks_cast, GDeriv.staticBlocks_cast]
      exact ih

/-- **Reduction sequences keep the static net.** -/
theorem GDeriv.Steps.staticBlocks {L : List Formula} {D D' : GDeriv L} (h : GDeriv.Steps D D') :
    BlocksPresEquiv D.staticBlocks D'.staticBlocks := by
  induction h with
  | refl => exact fusionLaws.presEquiv_refl _
  | tail _ h ih => exact fusionLaws.presEquiv_trans _ _ _ ih (h.staticBlocks)

end Preservation


/-! ## The normal forms -/

section NormalForms

/-- **S = C**: the net of a cut-free reduct of the cut-form presents the static fusion of the
operands' nets along the cut. -/
theorem steps_cutForm_net {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (h₂ : d₂.CutFree)
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) {d : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)}
    (hd : d.CutFree) (h : GDeriv.Steps (cutForm A d₂ d₁) d) :
    d.net.PresentationEquivalent (blockNet (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.blocks d₁.blocks)) := by
  have e := h.staticBlocks
  rw [GDeriv.staticBlocks_cutForm, GDeriv.staticBlocks_eq_blocks d₂ h₂,
    GDeriv.staticBlocks_eq_blocks d₁ h₁,
    GDeriv.staticBlocks_eq_blocks d hd] at e
  exact fusionLaws.bridge _ _ (fusionLaws.presEquiv_symm _ _ e)

end NormalForms

end TranscendentalSyntax.MLL.LocalisedStellar
