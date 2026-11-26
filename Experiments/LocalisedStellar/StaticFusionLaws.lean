import Experiments.LocalisedStellar.StaticFusion
import TranscendentalSyntax.MultiLeafTransport

/-!
# The localised stellar model: the laws of static fusion

**The laws of static fusion** (`fusionLaws : FusionLaws`): every field, with no hypothesis. The
bridge, the decoding, uniqueness and existence are in `LocalisedStellar.StaticFusion`; here:
- **(F1) Input permutation** (`IsFusion.perm`) reindexes the blocks; **(F1′) input variants**
  (`IsFusion.presEquiv`) renames each block's variables back
  (`StaticFusion.isFusion_of_blocksVariant`), with the same output.
- **(F2) Decomposition** (`IsFusion.append`), under `EndsNodup (W₁ ++ W₂)`: the composite component
  map and naming are `f₂ ∘ f₁` and `ν₂ (f₁ k, ν₁ (k, z))`. A `W₂`-end is not a `W₁`-end, so the
  entries at `W₂`-ends survive into the middle, and a `W₂`-link there pulls back to one in `bs`.
- **(F3) Naturality** (`IsFusion.natural`) and **(F7) bound ends** (`IsFusion.bound_iff`): an
  injective relocation keeps the wire links and moves the kept entries.
- **(F4) Inert blocks** (`IsFusion.inert`), **(F5) the atomic case** (`isFusion_blockMerge`) and
  **(F6) units** (`IsFusion.units`): explicit component maps and namings, then uniqueness for F6.
  F6 holds up to presentation only, since the naming of a fusion separates every global variable of
  a component.
- **The cut's wires**: `cutWires_tensor`, `cutWires_par`, `cutWires_dual`, and
  `endsNodup_cutWires` for ends at apart addresses.

No law needs correctness: F5 needs its two blocks to hold the ends once, and F6 needs the blocks to
hold each leaf of the interface once; the others need nothing beyond what is stated.

**Independence.** As in `LocalisedStellar.StaticFusion`: no derivation beyond the static net's
addresses, no cut reduction, no execution, no `hMGU` and no correctness. The module adds one
library import, `MultiLeafTransport`, for `Formula.leafRoutes_nodup`.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.StaticFusion` and the main library's `MultiLeafTransport`, through their
theorems.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryStaticFusion.lean` from F1 on, of branch `research/c3-v0-multiplicative` at
a415129, unchanged but for these:
- the names, as in `LocalisedStellar.StaticFusion`: `BlockWireLink` and the lemmas named after it,
  and the namespace `StaticFusion`;
- the probe's `FusionAux.atEnd_cutWires_iff` is `StaticFusion.atEnd_cutWires`, with the statement
  and proof of its copy `FusionClosure.atEnd_cutWires` (`Probe/PolycategoryFusionClosure.lean`),
  the kept copy of the two; the proofs that used the first use the second;
- `main`'s `CellNets.flatMap_congr_mem` for the probe's `FusionAux.flatMap_congr_mem`;
- not ported: `FusionAux.apart_below_of_root_ne`, `endsNodup_cutWires_of_root_ne` and
  `endsNodup_fuseCut_wires`, which nothing uses;
- two statements are rewrapped, and the header is new.

**Scope.** Combinatorics on blocks, as in `LocalisedStellar.StaticFusion`. No semantics is stated
here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar StaticFusion

/-! ## (F1) and (F1′): the inputs up to presentation -/

section Inputs

namespace StaticFusion

/-- **Reindexing the blocks**: when `bs'` lists the blocks of `bs` in the order `σ`, a fusion of
`bs` is a fusion of `bs'`. -/
theorem isFusion_reindex {W : List Wire} {bs bs' out : List Block} (σ σ' : Nat → Nat)
    (hlen : bs'.length = bs.length) (hσ : ∀ j < bs.length, σ j < bs.length)
    (hσ' : ∀ k < bs.length, σ' k < bs.length) (hσσ' : ∀ k < bs.length, σ (σ' k) = k)
    (hσ'σ : ∀ j < bs.length, σ' (σ j) = j)
    (hblk : ∀ j < bs.length, bs'.getD j [] = bs.getD (σ j) []) (h : IsFusion W bs out) :
    IsFusion W bs' out := by
  obtain ⟨f, ν, h₁, h₂, h₃, h₄, h₅⟩ := h
  have hholds : ∀ j u z, BlockHolds bs' j u z ↔ j < bs.length ∧ BlockHolds bs (σ j) u z := by
    intro j u z
    constructor
    · intro hb
      have hj : j < bs.length := hlen ▸ hb.lt
      obtain ⟨s, hs⟩ := hb
      exact ⟨hj, s, by rwa [hblk j hj] at hs⟩
    · rintro ⟨hj, s, hs⟩
      exact ⟨s, by rwa [hblk j hj]⟩
  have hWL : ∀ a c, BlockWireLink bs' W a c → BlockWireLink bs W (σ a.1, a.2) (σ c.1, c.2) := by
    intro a c hl
    obtain ⟨w, hw, ha, hc⟩ := blockWireLink_iff.1 hl
    exact blockWireLink_iff.2 ⟨w, hw, ((hholds _ _ _).1 ha).2, ((hholds _ _ _).1 hc).2⟩
  have hWL' : ∀ a c, BlockWireLink bs W a c → BlockWireLink bs' W (σ' a.1, a.2) (σ' c.1, c.2) := by
    intro a c hl
    obtain ⟨w, hw, ha, hc⟩ := blockWireLink_iff.1 hl
    have ha' := ha.lt
    have hc' := hc.lt
    refine blockWireLink_iff.2 ⟨w, hw, (hholds _ _ _).2 ⟨hσ' _ ha', ?_⟩,
      (hholds _ _ _).2 ⟨hσ' _ hc', ?_⟩⟩
    · rwa [hσσ' _ ha']
    · rwa [hσσ' _ hc']
  refine ⟨fun j => f (σ j), fun a => ν (σ a.1, a.2), ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact h₁ _ (hσ j (hlen ▸ hj))
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := h₂ i hi
    exact ⟨σ' k, hlen ▸ hσ' k hk, by show f (σ (σ' k)) = f k; rw [hσσ' k hk]⟩
  · intro j hj j' hj'
    rw [hlen] at hj hj'
    show f (σ j) = f (σ j') ↔ _
    rw [h₃ _ (hσ j hj) _ (hσ j' hj')]
    constructor
    · intro hb
      have := blockJoin_map (bs' := bs') (W' := W) σ'
        (fun k k' z z' hl => ⟨z, z', hWL' (k, z) (k', z') hl⟩) hb
      rwa [hσ'σ j hj, hσ'σ j' hj'] at this
    · exact blockJoin_map σ (fun k k' z z' hl => ⟨z, z', hWL (k, z) (k', z') hl⟩)
  · intro a c ha hc hf
    rw [hlen] at ha hc
    show ν (σ a.1, a.2) = ν (σ c.1, c.2) ↔ _
    rw [h₄ (σ a.1, a.2) (σ c.1, c.2) (hσ _ ha) (hσ _ hc) hf]
    constructor
    · intro he
      have := eqv_map (fun x : Nat × Nat => (σ' x.1, x.2)) hWL' he
      simp only [hσ'σ _ ha, hσ'σ _ hc] at this
      exact this
    · exact eqv_map (fun x : Nat × Nat => (σ x.1, x.2)) hWL
  · intro i hi
    refine (h₅ i hi).trans ?_
    rw [compEntries_eq, compEntries_eq, hlen]
    have hk : ∀ j ∈ (List.range bs.length).filter (fun j => f (σ j) == i),
        keptEntries bs' W (fun a => ν (σ a.1, a.2)) j = keptEntries bs W ν (σ j) := by
      intro j hj
      have hj' : j < bs.length := List.mem_range.1 (List.mem_filter.1 hj).1
      unfold keptEntries
      rw [hblk j hj']
    rw [CellNets.flatMap_congr_mem hk]
    have e : ((List.range bs.length).filter fun j => f (σ j) == i).flatMap
        (fun j => keptEntries bs W ν (σ j)) =
        (((List.range bs.length).map σ).filter fun k => f k == i).flatMap (keptEntries bs W ν) := by
      rw [List.filter_map, List.flatMap_map]
      rfl
    rw [e]
    have hperm := perm_range_of_bij σ hσ
      (fun j hj j' hj' he => by rw [← hσ'σ j hj, ← hσ'σ j' hj', he])
      (fun k hk => ⟨σ' k, hσ' k hk, hσσ' k hk⟩)
    exact ((hperm.filter _).flatMap_right _).symm

end StaticFusion

/-- **(F1) Input permutation.** -/
theorem IsFusion.perm {W : List Wire} {bs bs' out : List Block} (hp : bs.Perm bs')
    (h : IsFusion W bs out) : IsFusion W bs' out := by
  obtain ⟨π, hπ⟩ := hp.exists_indexBijection
  have hlen : bs.length = bs'.length := hp.length_eq
  refine isFusion_reindex (fun j => if hj : j < bs'.length then (π.backward ⟨j, hj⟩).val else j)
    (fun k => if hk : k < bs.length then (π.forward ⟨k, hk⟩).val else k) hlen.symm ?_ ?_ ?_ ?_ ?_ h
  · intro j hj
    simp only [dite_eq_left (hlen ▸ hj : j < bs'.length)]
    exact (π.backward _).isLt
  · intro k hk
    simp only [dite_eq_left hk]
    have := (π.forward ⟨k, hk⟩).isLt
    omega
  · intro k hk
    have h₁ : (π.forward ⟨k, hk⟩).val < bs'.length := (π.forward _).isLt
    simp only [dite_eq_left hk, dite_eq_left h₁, Fin.eta, π.leftInv]
  · intro j hj
    have hj' : j < bs'.length := hlen ▸ hj
    have h₁ : (π.backward ⟨j, hj'⟩).val < bs.length := (π.backward _).isLt
    simp only [dite_eq_left hj', dite_eq_left h₁, Fin.eta, π.rightInv]
  · intro j hj
    have hj' : j < bs'.length := hlen ▸ hj
    have h₁ : (π.backward ⟨j, hj'⟩).val < bs.length := (π.backward _).isLt
    simp only [dite_eq_left hj']
    rw [getD_eq_getElem_of_lt hj', getD_eq_getElem_of_lt h₁]
    have := hπ (π.backward ⟨j, hj'⟩)
    simp only [List.get_eq_getElem, π.rightInv] at this
    exact this.symm

namespace StaticFusion

/-- **Renaming each block's variables keeps the fusion**, its namings composed with the inverse
renamings. -/
theorem isFusion_of_blocksVariant {W : List Wire} {bs bs'' out : List Block}
    (hv : BlocksVariant bs bs'') (h : IsFusion W bs out) : IsFusion W bs'' out := by
  obtain ⟨φ, hφ⟩ := Classical.axiomOfChoice fun k => blocksVariant_getD hv k
  have hlen := blocksVariant_length_eq hv
  obtain ⟨f, ν, h₁, h₂, h₃, h₄, h₅⟩ := h
  have hholds : ∀ k u z, BlockHolds bs'' k u z ↔ BlockHolds bs k u ((φ k).backward z) := by
    intro k u z
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨c, hc, he⟩ := List.mem_map.1 ((hφ k).mem_iff.2 hs)
      obtain ⟨s', u', z'⟩ := c
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨s', by rwa [(φ k).leftInv]⟩
    · rintro ⟨s, hs⟩
      refine ⟨s, (hφ k).mem_iff.1 (List.mem_map.2 ⟨_, hs, ?_⟩)⟩
      simp only [(φ k).rightInv]
  have hWL : ∀ a c, BlockWireLink bs'' W a c ↔
      BlockWireLink bs W (a.1, (φ a.1).backward a.2) (c.1, (φ c.1).backward c.2) := by
    intro a c
    rw [blockWireLink_iff, blockWireLink_iff]
    simp only [hholds]
  have hWL' : ∀ a c, BlockWireLink bs W a c →
      BlockWireLink bs'' W (a.1, (φ a.1).forward a.2) (c.1, (φ c.1).forward c.2) := by
    intro a c hl
    rw [hWL]
    simp only [(φ _).leftInv]
    exact hl
  have hBJ : ∀ k k', BlockJoin bs'' W k k' ↔ BlockJoin bs W k k' := fun k k' =>
    eqvGen_congr fun j j' => ⟨fun ⟨z, z', hl⟩ => ⟨_, _, (hWL (j, z) (j', z')).1 hl⟩,
      fun ⟨z, z', hl⟩ => ⟨_, _, hWL' (j, z) (j', z') hl⟩⟩
  refine ⟨f, fun a => ν (a.1, (φ a.1).backward a.2), hlen ▸ h₁, fun i hi => ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, hk, hfk⟩ := h₂ i hi
    exact ⟨k, hlen ▸ hk, hfk⟩
  · intro k hk k' hk'
    rw [hBJ]
    exact h₃ k (hlen ▸ hk) k' (hlen ▸ hk')
  · intro a c ha hc hf
    show ν (a.1, (φ a.1).backward a.2) = ν (c.1, (φ c.1).backward c.2) ↔ _
    rw [h₄ (a.1, (φ a.1).backward a.2) (c.1, (φ c.1).backward c.2) (hlen ▸ ha) (hlen ▸ hc) hf]
    constructor
    · intro he
      have := eqv_map (fun x : Nat × Nat => (x.1, (φ x.1).forward x.2)) hWL' he
      simp only [(φ _).rightInv] at this
      exact this
    · exact eqv_map (fun x : Nat × Nat => (x.1, (φ x.1).backward x.2)) fun x y hl => (hWL x y).1 hl
  · intro i hi
    refine (h₅ i hi).trans ?_
    rw [compEntries_eq, compEntries_eq, ← hlen]
    refine perm_flatMap_congr fun k _ => ?_
    unfold keptEntries
    refine List.Perm.trans ?_ (((hφ k).filter _).map _)
    rw [List.filter_map, List.map_map]
    refine List.Perm.of_eq (List.map_congr_left fun c _ => ?_)
    simp only [Function.comp_apply, (φ k).leftInv]

end StaticFusion

/-- **(F1′) Input variants**: a presentation change of the inputs keeps the fusion, with the same
output. -/
theorem IsFusion.presEquiv {W : List Wire} {bs bs' out : List Block} (hp : BlocksPresEquiv bs bs')
    (h : IsFusion W bs out) : ∃ out', IsFusion W bs' out' ∧ BlocksPresEquiv out out' := by
  obtain ⟨bs'', hp', hv⟩ := hp
  exact ⟨out, (isFusion_of_blocksVariant hv h).perm hp', blocksPresEquiv_refl out⟩

end Inputs

/-! ## (F3) and (F7): relocations -/

section Relocation

variable {W : List Wire} {bs : List Block} {g : SequentVertex → SequentVertex}

namespace StaticFusion

theorem blocksHold_of_mem_getD {k : Nat} {c : Bool × SequentVertex × Nat} (hc : c ∈ bs.getD k []) :
    BlocksHold bs c.2.1 :=
  ⟨bs.getD k [], getD_mem (lt_of_mem_getD hc), c, hc, rfl⟩

theorem getD_move (k : Nat) : (bs.map (Block.move g)).getD k [] = Block.move g (bs.getD k []) :=
  getD_map_list (Block.move g) rfl k

/-- **An injective relocation keeps the holdings at the wire ends.** -/
theorem blockHolds_move_iff
    (hinj : ∀ u v, (BlocksHold bs u ∨ AtEnd W u) → (BlocksHold bs v ∨ AtEnd W v) →
      g u = g v → u = v)
    {k : Nat} {u : SequentVertex} (hu : AtEnd W u) {z : Nat} :
    BlockHolds (bs.map (Block.move g)) k (g u) z ↔ BlockHolds bs k u z := by
  unfold BlockHolds
  rw [getD_move]
  unfold Block.move
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨c, hc, he⟩ := List.mem_map.1 hs
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, hgu, rfl⟩ := he
    have := hinj _ _ (.inl (blocksHold_of_mem_getD hc)) (.inr hu) hgu
    exact ⟨c.1, by rw [← this]; exact hc⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, List.mem_map.2 ⟨_, hs, rfl⟩⟩

theorem atEnd_map_iff
    (hinj : ∀ u v, (BlocksHold bs u ∨ AtEnd W u) → (BlocksHold bs v ∨ AtEnd W v) →
      g u = g v → u = v)
    {u : SequentVertex} (hu : BlocksHold bs u) :
    AtEnd (W.map (Prod.map g g)) (g u) ↔ AtEnd W u := by
  unfold AtEnd
  constructor
  · rintro ⟨w', hw', he⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
    refine ⟨w, hw, ?_⟩
    rcases he with he | he
    · exact .inl (hinj _ _ (.inr ⟨w, hw, .inl rfl⟩) (.inl hu) he)
    · exact .inr (hinj _ _ (.inr ⟨w, hw, .inr rfl⟩) (.inl hu) he)
  · rintro ⟨w, hw, he⟩
    refine ⟨Prod.map g g w, List.mem_map.2 ⟨w, hw, rfl⟩, ?_⟩
    rcases he with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

theorem blockWireLink_move_iff
    (hinj : ∀ u v, (BlocksHold bs u ∨ AtEnd W u) → (BlocksHold bs v ∨ AtEnd W v) →
      g u = g v → u = v)
    (a c : Nat × Nat) :
    BlockWireLink (bs.map (Block.move g)) (W.map (Prod.map g g)) a c ↔ BlockWireLink bs W a c := by
  rw [blockWireLink_iff, blockWireLink_iff]
  constructor
  · rintro ⟨w', hw', ha, hc⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hw'
    exact ⟨w, hw, (blockHolds_move_iff hinj ⟨w, hw, .inl rfl⟩).1 ha,
      (blockHolds_move_iff hinj ⟨w, hw, .inr rfl⟩).1 hc⟩
  · rintro ⟨w, hw, ha, hc⟩
    exact ⟨Prod.map g g w, List.mem_map.2 ⟨w, hw, rfl⟩,
      (blockHolds_move_iff hinj ⟨w, hw, .inl rfl⟩).2 ha,
      (blockHolds_move_iff hinj ⟨w, hw, .inr rfl⟩).2 hc⟩

theorem move_flatMap {α : Type} (l : List α) (F : α → Block) :
    Block.move g (l.flatMap F) = l.flatMap fun a => Block.move g (F a) :=
  List.map_flatMap

theorem keptEntries_move
    (hinj : ∀ u v, (BlocksHold bs u ∨ AtEnd W u) → (BlocksHold bs v ∨ AtEnd W v) →
      g u = g v → u = v)
    (ν : Nat × Nat → Nat) (k : Nat) :
    keptEntries (bs.map (Block.move g)) (W.map (Prod.map g g)) ν k =
      Block.move g (keptEntries bs W ν k) := by
  unfold keptEntries
  rw [getD_move]
  unfold Block.move
  rw [List.filter_map, List.map_map, List.map_map]
  have hf : ((bs.getD k []).filter ((fun c => !decide (AtEnd (W.map (Prod.map g g)) c.2.1)) ∘
      fun c => (c.1, g c.2.1, c.2.2))) =
      (bs.getD k []).filter fun c => !decide (AtEnd W c.2.1) := by
    refine List.filter_congr fun c hc => ?_
    simp only [Function.comp_apply]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    exact not_congr (atEnd_map_iff hinj (blocksHold_of_mem_getD hc))
  rw [hf]
  rfl

theorem compEntries_move
    (hinj : ∀ u v, (BlocksHold bs u ∨ AtEnd W u) → (BlocksHold bs v ∨ AtEnd W v) →
      g u = g v → u = v)
    (f : Nat → Nat) (ν : Nat × Nat → Nat) (i : Nat) :
    compEntries (bs.map (Block.move g)) (W.map (Prod.map g g)) f ν i =
      Block.move g (compEntries bs W f ν i) := by
  rw [compEntries_eq, compEntries_eq, List.length_map, move_flatMap]
  exact CellNets.flatMap_congr_mem fun k _ => keptEntries_move hinj ν k

end StaticFusion

/-- **(F3) Naturality**: a relocation injective on the addresses of the blocks and the wire ends
moves the fusion. -/
theorem IsFusion.natural {out : List Block}
    (hinj : ∀ u v, (BlocksHold bs u ∨ AtEnd W u) → (BlocksHold bs v ∨ AtEnd W v) →
      g u = g v → u = v)
    (h : IsFusion W bs out) :
    IsFusion (W.map (Prod.map g g)) (bs.map (Block.move g)) (out.map (Block.move g)) := by
  obtain ⟨f, ν, h₁, h₂, h₃, h₄, h₅⟩ := h
  have hE : ∀ a c, EqvGen' (BlockWireLink (bs.map (Block.move g)) (W.map (Prod.map g g))) a c ↔
      EqvGen' (BlockWireLink bs W) a c := fun a c => eqvGen_congr (blockWireLink_move_iff hinj)
  have hBJ : ∀ k k', BlockJoin (bs.map (Block.move g)) (W.map (Prod.map g g)) k k' ↔
      BlockJoin bs W k k' := fun k k' => eqvGen_congr fun j j' =>
    ⟨fun ⟨z, z', hl⟩ => ⟨z, z', (blockWireLink_move_iff hinj _ _).1 hl⟩,
      fun ⟨z, z', hl⟩ => ⟨z, z', (blockWireLink_move_iff hinj _ _).2 hl⟩⟩
  refine ⟨f, ν, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h₁
  · simpa using h₂
  · simpa [hBJ] using h₃
  · simpa [hE] using h₄
  · intro i hi
    rw [compEntries_move hinj]
    simp only [List.getElem_map]
    exact (h₅ i (by simpa using hi)).map _

namespace StaticFusion

/-- **The entries a fusion keeps are fixed** by a relocation fixing the kept addresses. -/
theorem compEntries_move_eq_of_fix
    (hinj : ∀ u v, (BlocksHold bs u ∨ AtEnd W u) → (BlocksHold bs v ∨ AtEnd W v) →
      g u = g v → u = v)
    (hfix : ∀ u, BlocksHold bs u → ¬ AtEnd W u → g u = u) (f : Nat → Nat) (ν : Nat × Nat → Nat)
    (i : Nat) :
    compEntries (bs.map (Block.move g)) (W.map (Prod.map g g)) f ν i = compEntries bs W f ν i := by
  rw [compEntries_move hinj]
  unfold Block.move
  conv => rhs; rw [← List.map_id (compEntries bs W f ν i)]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨k, -, -, hx⟩ := mem_compEntries.1 hx
  obtain ⟨c, hc, hn, rfl⟩ := mem_keptEntries.1 hx
  simp only [id, hfix c.2.1 (blocksHold_of_mem_getD hc) hn]

end StaticFusion

/-- **(F7) Bound ends**: renaming the wire ends, injectively and as the identity on the other
addresses of the blocks, does not change the fusion. -/
theorem IsFusion.bound_iff {out : List Block}
    (hinj : ∀ u v, (BlocksHold bs u ∨ AtEnd W u) → (BlocksHold bs v ∨ AtEnd W v) →
      g u = g v → u = v)
    (hfix : ∀ u, BlocksHold bs u → ¬ AtEnd W u → g u = u) :
    IsFusion W bs out ↔ IsFusion (W.map (Prod.map g g)) (bs.map (Block.move g)) out := by
  have hE : ∀ a c, EqvGen' (BlockWireLink (bs.map (Block.move g)) (W.map (Prod.map g g))) a c ↔
      EqvGen' (BlockWireLink bs W) a c := fun a c => eqvGen_congr (blockWireLink_move_iff hinj)
  have hBJ : ∀ k k', BlockJoin (bs.map (Block.move g)) (W.map (Prod.map g g)) k k' ↔
      BlockJoin bs W k k' := fun k k' => eqvGen_congr fun j j' =>
    ⟨fun ⟨z, z', hl⟩ => ⟨z, z', (blockWireLink_move_iff hinj _ _).1 hl⟩,
      fun ⟨z, z', hl⟩ => ⟨z, z', (blockWireLink_move_iff hinj _ _).2 hl⟩⟩
  unfold IsFusion
  simp only [List.length_map, hBJ, hE, compEntries_move_eq_of_fix hinj hfix]

end Relocation

/-! ## (F4) Inert blocks -/

section Inert

/-- **(F4) Inert blocks**: blocks with no entry at a wire end are their own components, and are
kept as they are. -/
theorem IsFusion.inert {W : List Wire} {bs out Z : List Block}
    (hZ : ∀ b ∈ Z, ∀ c ∈ b, ¬ AtEnd W c.2.1) (h : IsFusion W bs out) :
    IsFusion W (bs ++ Z) (out ++ Z) := by
  obtain ⟨f, ν, h₁, h₂, h₃, h₄, h₅⟩ := h
  have hholds : ∀ k u z, AtEnd W u → (BlockHolds (bs ++ Z) k u z ↔ BlockHolds bs k u z) := by
    intro k u z hu
    unfold BlockHolds
    by_cases hk : k < bs.length
    · rw [getD_append_left hk]
    · rw [getD_append_right (by omega)]
      constructor
      · rintro ⟨s, hs⟩
        exact absurd hu (hZ _ (getD_mem (lt_of_mem_getD hs)) _ hs)
      · rintro ⟨s, hs⟩
        rw [getD_eq_nil_of_le (by omega)] at hs
        exact absurd hs List.not_mem_nil
  have hWL : ∀ a c, BlockWireLink (bs ++ Z) W a c ↔ BlockWireLink bs W a c := by
    intro a c
    rw [blockWireLink_iff, blockWireLink_iff]
    constructor
    · rintro ⟨w, hw, ha, hc⟩
      exact ⟨w, hw, (hholds _ _ _ ⟨w, hw, .inl rfl⟩).1 ha, (hholds _ _ _ ⟨w, hw, .inr rfl⟩).1 hc⟩
    · rintro ⟨w, hw, ha, hc⟩
      exact ⟨w, hw, (hholds _ _ _ ⟨w, hw, .inl rfl⟩).2 ha, (hholds _ _ _ ⟨w, hw, .inr rfl⟩).2 hc⟩
  have hE : ∀ a c, EqvGen' (BlockWireLink (bs ++ Z) W) a c ↔ EqvGen' (BlockWireLink bs W) a c :=
    fun a c => eqvGen_congr hWL
  have hBJ : ∀ k k', BlockJoin (bs ++ Z) W k k' ↔ BlockJoin bs W k k' := fun k k' =>
    eqvGen_congr fun j j' => ⟨fun ⟨z, z', hl⟩ => ⟨z, z', (hWL _ _).1 hl⟩,
      fun ⟨z, z', hl⟩ => ⟨z, z', (hWL _ _).2 hl⟩⟩
  have hlen : (bs ++ Z).length = bs.length + Z.length := List.length_append
  have hkept : ∀ k < bs.length, keptEntries (bs ++ Z) W
      (fun a => if a.1 < bs.length then ν a else a.2) k = keptEntries bs W ν k := by
    intro k hk
    unfold keptEntries
    rw [getD_append_left hk]
    exact List.map_congr_left fun c _ => by simp [hk]
  have hkeptZ : ∀ t < Z.length, keptEntries (bs ++ Z) W
      (fun a => if a.1 < bs.length then ν a else a.2) (bs.length + t) = Z.getD t [] := by
    intro t ht
    unfold keptEntries
    rw [getD_append_right (by omega), show bs.length + t - bs.length = t by omega,
      List.filter_eq_self.2 fun c hc => by
        simpa using hZ _ (getD_mem (lt_of_mem_getD hc)) c hc]
    conv => rhs; rw [← List.map_id (Z.getD t [])]
    exact List.map_congr_left fun c _ => by simp [show ¬ (bs.length + t < bs.length) by omega]
  refine ⟨fun j => if j < bs.length then f j else out.length + (j - bs.length),
    fun a => if a.1 < bs.length then ν a else a.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hlen] at hj
    simp only [List.length_append]
    by_cases hjn : j < bs.length
    · simp only [hjn, ite_true]
      have := h₁ j hjn
      omega
    · simp only [hjn, ite_false]
      omega
  · intro i hi
    simp only [List.length_append] at hi
    by_cases him : i < out.length
    · obtain ⟨k, hk, hfk⟩ := h₂ i him
      exact ⟨k, by rw [hlen]; omega, by simp [hk, hfk]⟩
    · refine ⟨bs.length + (i - out.length), by rw [hlen]; omega, ?_⟩
      simp only [show ¬ (bs.length + (i - out.length) < bs.length) by omega, ite_false]
      omega
  · intro j hj j' hj'
    rw [hBJ]
    rw [hlen] at hj hj'
    by_cases hjn : j < bs.length <;> by_cases hj'n : j' < bs.length
    · simp only [hjn, hj'n, ite_true]
      exact h₃ j hjn j' hj'n
    · simp only [hjn, hj'n, ite_true, ite_false]
      have := h₁ j hjn
      constructor
      · intro he
        omega
      · intro hb
        rcases blockJoin_eq_or_lt hb with rfl | ⟨_, h'⟩ <;> omega
    · simp only [hjn, hj'n, ite_true, ite_false]
      have := h₁ j' hj'n
      constructor
      · intro he
        omega
      · intro hb
        rcases blockJoin_eq_or_lt hb with rfl | ⟨h', _⟩ <;> omega
    · simp only [hjn, hj'n, ite_false]
      constructor
      · intro he
        have : j = j' := by omega
        subst this
        exact .refl _
      · intro hb
        rcases blockJoin_eq_or_lt hb with rfl | ⟨h', _⟩
        · rfl
        · omega
  · intro a c ha hc hf
    rw [hE]
    rw [hlen] at ha hc
    by_cases han : a.1 < bs.length <;> by_cases hcn : c.1 < bs.length
    · simp only [han, hcn, ite_true] at hf ⊢
      exact h₄ a c han hcn hf
    · simp only [han, hcn, ite_true, ite_false] at hf
      have := h₁ a.1 han
      omega
    · simp only [han, hcn, ite_true, ite_false] at hf
      have := h₁ c.1 hcn
      omega
    · simp only [han, hcn, ite_false] at hf ⊢
      have h1 : a.1 = c.1 := by omega
      constructor
      · intro h2
        have : a = c := Prod.ext h1 h2
        subst this
        exact .refl _
      · intro he
        rcases eqv_eq_or_lt he with rfl | ⟨h', _⟩
        · rfl
        · exact absurd h' han
  · intro i hi
    simp only [List.length_append] at hi
    rw [compEntries_eq, hlen, List.range_add, List.filter_append, List.flatMap_append]
    by_cases him : i < out.length
    · rw [List.getElem_append_left him]
      refine (h₅ i him).trans (List.Perm.of_eq ?_)
      have e₂ : ((List.range Z.length).map (fun x => bs.length + x)).filter
          (fun j => (if j < bs.length then f j else out.length + (j - bs.length)) == i) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 hj
        simp only [show ¬ (bs.length + t < bs.length) by omega, ite_false, beq_iff_eq]
        omega
      have e₁ : (List.range bs.length).filter
          (fun j => (if j < bs.length then f j else out.length + (j - bs.length)) == i) =
          (List.range bs.length).filter fun j => f j == i :=
        List.filter_congr fun j hj => by simp [List.mem_range.1 hj]
      rw [e₂, List.flatMap_nil, List.append_nil, compEntries_eq, e₁]
      exact CellNets.flatMap_congr_mem fun k hk =>
        (hkept k (List.mem_range.1 (List.mem_filter.1 hk).1)).symm
    · rw [List.getElem_append_right (as := out) (i := i) (by omega)]
      have e₁ : (List.range bs.length).filter
          (fun j => (if j < bs.length then f j else out.length + (j - bs.length)) == i) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        have hj' := List.mem_range.1 hj
        simp only [hj', ite_true, beq_iff_eq]
        have := h₁ j hj'
        omega
      have e₂ : ((List.range Z.length).map (fun x => bs.length + x)).filter
          (fun j => (if j < bs.length then f j else out.length + (j - bs.length)) == i) =
            [bs.length + (i - out.length)] := by
        rw [List.filter_map, filter_range_eq_singleton (x := i - out.length) _ (N := Z.length)
          (by omega) fun t ht => by
          simp only [Function.comp_apply, show ¬ (bs.length + t < bs.length) by omega, ite_false,
            beq_iff_eq]
          omega]
        rfl
      rw [e₁, e₂, List.flatMap_nil, List.nil_append, List.flatMap_singleton,
        hkeptZ _ (by omega), getD_eq_getElem_of_lt (by omega)]

end Inert

/-! ## (F5) The atomic case -/

section Atomic

namespace StaticFusion

theorem varAt_eq_of_countP {b : Block} {u : SequentVertex}
    (h : b.countP (fun c => c.2.1 = u) = 1) {c : Bool × SequentVertex × Nat} (hc : c ∈ b)
    (hu : c.2.1 = u) : c.2.2 = b.varAt u := by
  have hs : (b.find? fun c => decide (c.2.1 = u)).isSome :=
    List.find?_isSome.2 ⟨c, hc, by simpa using hu⟩
  obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.1 hs
  have h₀ := List.mem_of_find?_eq_some hc₀
  have hp₀ := List.find?_some hc₀
  have := eq_of_countP_le_one (l := b) (p := fun c => decide (c.2.1 = u)) (by omega) hc h₀
    (by simpa using hu) hp₀
  unfold Block.varAt
  rw [hc₀, this]
  rfl

theorem atEnd_single {u₁ u₂ x : SequentVertex} : AtEnd [(u₁, u₂)] x ↔ x = u₁ ∨ x = u₂ := by
  unfold AtEnd
  simp only [List.mem_singleton, exists_eq_left]
  constructor
  · rintro (h | h)
    · exact .inl h.symm
    · exact .inr h.symm
  · rintro (h | h)
    · exact .inl h.symm
    · exact .inr h.symm

end StaticFusion

/-- **(F5) The atomic case**: one wire between two blocks, each holding its end once and the other
end not at all, fuses them into `blockMerge`. -/
theorem isFusion_blockMerge {u₁ u₂ : SequentVertex} {b₁ b₂ : Block}
    (h₁ : b₁.countP (fun c => c.2.1 = u₁) = 1) (h₁' : ∀ c ∈ b₂, c.2.1 ≠ u₁)
    (h₂ : b₂.countP (fun c => c.2.1 = u₂) = 1) (h₂' : ∀ c ∈ b₁, c.2.1 ≠ u₂) :
    IsFusion [(u₁, u₂)] [b₁, b₂] [blockMerge u₁ u₂ b₁ b₂] := by
  obtain ⟨e₁, he₁, hu₁⟩ : ∃ c ∈ b₁, c.2.1 = u₁ := by
    obtain ⟨c, hc, hp⟩ := List.countP_pos_iff.1
      (show 0 < b₁.countP (fun c => decide (c.2.1 = u₁)) by omega)
    exact ⟨c, hc, by simpa using hp⟩
  obtain ⟨e₂, he₂, hu₂⟩ : ∃ c ∈ b₂, c.2.1 = u₂ := by
    obtain ⟨c, hc, hp⟩ := List.countP_pos_iff.1
      (show 0 < b₂.countP (fun c => decide (c.2.1 = u₂)) by omega)
    exact ⟨c, hc, by simpa using hp⟩
  -- the wire links
  have hWL : ∀ a c, BlockWireLink [b₁, b₂] [(u₁, u₂)] a c ↔
      a = (0, b₁.varAt u₁) ∧ c = (1, b₂.varAt u₂) := by
    intro a c
    rw [blockWireLink_iff]
    simp only [List.mem_singleton, exists_eq_left]
    obtain ⟨k, z⟩ := a
    obtain ⟨k', z'⟩ := c
    constructor
    · rintro ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩
      have hk : k = 0 := by
        rcases k with _ | _ | k
        · rfl
        · exact absurd rfl (h₁' _ (by simpa using hs))
        · simp at hs
      have hk' : k' = 1 := by
        rcases k' with _ | _ | k'
        · exact absurd rfl (h₂' _ (by simpa using hs'))
        · rfl
        · simp at hs'
      subst hk hk'
      have hz := varAt_eq_of_countP h₁ (c := (s, u₁, z)) (by simpa using hs) rfl
      have hz' := varAt_eq_of_countP h₂ (c := (s', u₂, z')) (by simpa using hs') rfl
      simp only at hz hz'
      rw [hz, hz']
      exact ⟨rfl, rfl⟩
    · rintro ⟨ha, hc⟩
      simp only [Prod.mk.injEq] at ha hc
      obtain ⟨rfl, rfl⟩ := ha
      obtain ⟨rfl, rfl⟩ := hc
      refine ⟨⟨e₁.1, ?_⟩, ⟨e₂.1, ?_⟩⟩
      · have hv := varAt_eq_of_countP h₁ he₁ hu₁
        show (e₁.1, u₁, b₁.varAt u₁) ∈ b₁
        rw [← hv, ← hu₁]
        exact he₁
      · have hv := varAt_eq_of_countP h₂ he₂ hu₂
        show (e₂.1, u₂, b₂.varAt u₂) ∈ b₂
        rw [← hv, ← hu₂]
        exact he₂
  -- the classes
  let κ : Nat × Nat → Nat × Nat := fun a =>
    if a.1 = 1 ∧ a.2 = b₂.varAt u₂ then (0, b₁.varAt u₁) else a
  have hE : ∀ a c, a.1 < 2 → c.1 < 2 →
      (EqvGen' (BlockWireLink [b₁, b₂] [(u₁, u₂)]) a c ↔ κ a = κ c) := by
    intro a c ha hc
    refine eqvGen_iff_eq_of (fun x : Nat × Nat => x.1 < 2) κ (fun x y hl => ?_) (fun x _ => ?_)
      ha hc
    · obtain ⟨rfl, rfl⟩ := (hWL x y).1 hl
      simp [κ]
    · by_cases hx : x.1 = 1 ∧ x.2 = b₂.varAt u₂
      · have : κ x = (0, b₁.varAt u₁) := by simp only [κ, hx, and_self, ite_true]
        rw [this]
        refine .symm (.rel ((hWL _ _).2 ⟨rfl, ?_⟩))
        obtain ⟨k, z⟩ := x
        simp only at hx
        rw [hx.1, hx.2]
      · have : κ x = x := by simp only [κ, hx, ite_false]
        rw [this]
        exact .refl _
  refine ⟨fun _ => 0, fun a => if a.1 = 0 then 2 * a.2 else
      if a.2 = b₂.varAt u₂ then 2 * b₁.varAt u₁ else 2 * a.2 + 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    simp
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    exact ⟨0, by simp, show 0 = i by omega⟩
  · intro k hk k' hk'
    simp only [true_iff]
    have h01 : BlockJoin [b₁, b₂] [(u₁, u₂)] 0 1 :=
      .rel ⟨_, _, (hWL (0, b₁.varAt u₁) (1, b₂.varAt u₂)).2 ⟨rfl, rfl⟩⟩
    have hk2 : k < 2 := by simpa using hk
    have hk2' : k' < 2 := by simpa using hk'
    rcases k with _ | _ | k <;> rcases k' with _ | _ | k'
    · exact .refl _
    · exact h01
    · omega
    · exact h01.symm
    · exact .refl _
    all_goals omega
  · intro a c ha hc _
    have ha2 : a.1 < 2 := by simpa using ha
    have hc2 : c.1 < 2 := by simpa using hc
    rw [hE a c ha2 hc2]
    obtain ⟨k, z⟩ := a
    obtain ⟨k', z'⟩ := c
    simp only at ha2 hc2
    simp only [κ]
    rcases k with _ | _ | k <;> rcases k' with _ | _ | k'
    all_goals first
      | omega
      | (by_cases hz : z = b₂.varAt u₂ <;> by_cases hz' : z' = b₂.varAt u₂ <;>
          simp [hz, hz'] <;> omega)
  · intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    refine List.Perm.of_eq ?_
    show blockMerge u₁ u₂ b₁ b₂ = compEntries [b₁, b₂] [(u₁, u₂)] (fun _ => 0) _ 0
    rw [compEntries_eq]
    show _ = [0, 1].flatMap _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    unfold blockMerge keptEntries
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    · rw [List.filter_congr fun c hc => ?_]
      · exact List.map_congr_left fun c _ => by simp
      · have := h₂' c hc
        rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not,
          atEnd_single]
        exact ⟨fun h1 h2 => h2.elim h1 this, fun h1 h2 => h1 (.inl h2)⟩
    · rw [List.filter_congr fun c hc => ?_]
      · exact List.map_congr_left fun c _ => by simp
      · have := h₁' c hc
        rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not,
          atEnd_single]
        exact ⟨fun h1 h2 => h2.elim this h1, fun h1 h2 => h1 (.inr h2)⟩

end Atomic

/-! ## (F2) Decomposition -/

section Append

namespace StaticFusion

theorem atEnd_iff_mem_ends {W : List Wire} {u : SequentVertex} :
    AtEnd W u ↔ u ∈ W.flatMap fun w => [w.1, w.2] := by
  unfold AtEnd
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, h.elim (fun h => .inl h.symm) (fun h => .inr h.symm)⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, h.elim (fun h => .inl h.symm) (fun h => .inr h.symm)⟩

theorem atEnd_append {W₁ W₂ : List Wire} {u : SequentVertex} :
    AtEnd (W₁ ++ W₂) u ↔ AtEnd W₁ u ∨ AtEnd W₂ u := by
  unfold AtEnd
  constructor
  · rintro ⟨w, hw, h⟩
    exact (List.mem_append.1 hw).elim (fun hw => .inl ⟨w, hw, h⟩) (fun hw => .inr ⟨w, hw, h⟩)
  · rintro (⟨w, hw, h⟩ | ⟨w, hw, h⟩)
    · exact ⟨w, List.mem_append_left _ hw, h⟩
    · exact ⟨w, List.mem_append_right _ hw, h⟩

/-- **With distinct ends, a `W₂`-end is not a `W₁`-end.** -/
theorem not_atEnd_of_endsNodup_append {W₁ W₂ : List Wire} (hW : EndsNodup (W₁ ++ W₂))
    {u : SequentVertex} (h₂ : AtEnd W₂ u) : ¬ AtEnd W₁ u := by
  intro h₁
  unfold EndsNodup at hW
  rw [List.flatMap_append, List.nodup_append] at hW
  exact hW.2.2 u (atEnd_iff_mem_ends.1 h₁) u (atEnd_iff_mem_ends.1 h₂) rfl

theorem blockWireLink_append_left {bs : List Block} {W₁ W₂ : List Wire} {a c : Nat × Nat}
    (h : BlockWireLink bs W₁ a c) : BlockWireLink bs (W₁ ++ W₂) a c :=
  let ⟨w, hw, rest⟩ := h
  ⟨w, List.mem_append_left _ hw, rest⟩

theorem blockWireLink_append_right {bs : List Block} {W₁ W₂ : List Wire} {a c : Nat × Nat}
    (h : BlockWireLink bs W₂ a c) : BlockWireLink bs (W₁ ++ W₂) a c :=
  let ⟨w, hw, rest⟩ := h
  ⟨w, List.mem_append_right _ hw, rest⟩

theorem blockWireLink_append_cases {bs : List Block} {W₁ W₂ : List Wire} {a c : Nat × Nat}
    (h : BlockWireLink bs (W₁ ++ W₂) a c) : BlockWireLink bs W₁ a c ∨ BlockWireLink bs W₂ a c :=
  let ⟨w, hw, rest⟩ := h
  (List.mem_append.1 hw).elim (fun h => .inl ⟨w, h, rest⟩) (fun h => .inr ⟨w, h, rest⟩)

theorem blockJoin_append_left {bs : List Block} {W₁ W₂ : List Wire} {k k' : Nat}
    (h : BlockJoin bs W₁ k k') : BlockJoin bs (W₁ ++ W₂) k k' :=
  blockJoin_map id (fun _ _ z z' hl => ⟨z, z', blockWireLink_append_left hl⟩) h

/-- **A fusion's blocks, looked up totally**: past the components both sides are empty. -/
theorem getD_perm_compEntries {W : List Wire} {bs out : List Block} {f : Nat → Nat}
    {ν : Nat × Nat → Nat} (h₁ : ∀ k < bs.length, f k < out.length)
    (h₅ : ∀ (i : Nat) (h : i < out.length), (out[i]).Perm (compEntries bs W f ν i)) (j : Nat) :
    (out.getD j []).Perm (compEntries bs W f ν j) := by
  by_cases hj : j < out.length
  · rw [getD_eq_getElem_of_lt hj]
    exact h₅ j hj
  · rw [getD_eq_nil_of_le (by omega), compEntries_eq_nil fun k hk => by have := h₁ k hk; omega]

/-- **The kept entries of an intermediate block**, along the second wires: those of its blocks,
along both. -/
theorem keptEntries_mid_perm {W₁ W₂ : List Wire} {bs mid : List Block} {f₁ : Nat → Nat}
    {ν₁ : Nat × Nat → Nat} (ν₂ : Nat × Nat → Nat) {j : Nat}
    (hp : (mid.getD j []).Perm (compEntries bs W₁ f₁ ν₁ j)) :
    (keptEntries mid W₂ ν₂ j).Perm (((List.range bs.length).filter fun k => f₁ k == j).flatMap
      (keptEntries bs (W₁ ++ W₂) fun a => ν₂ (f₁ a.1, ν₁ a))) := by
  unfold keptEntries
  refine ((hp.filter _).map _).trans (List.Perm.of_eq ?_)
  rw [compEntries_eq, List.filter_flatMap, List.map_flatMap]
  refine CellNets.flatMap_congr_mem fun k hk => ?_
  have hfk : f₁ k = j := by simpa using (List.mem_filter.1 hk).2
  unfold keptEntries
  rw [List.filter_map, List.map_map, List.filter_filter]
  congr 1
  · funext c
    simp [hfk]
  · refine List.filter_congr fun c _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_apply, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      atEnd_append]
    exact ⟨fun ⟨h1, h2⟩ h => h.elim h2 h1, fun h => ⟨fun h' => h (.inr h'), fun h' => h (.inl h')⟩⟩

end StaticFusion

/-- **(F2) Decomposition**: fusing along `W₁`, then along `W₂`, is fusing along both, when the
wire ends are distinct. The composite component map is `f₂ ∘ f₁` and the composite naming
`ν₂ (f₁ k, ν₁ (k, z))`. -/
theorem IsFusion.append {W₁ W₂ : List Wire} {bs mid out : List Block}
    (hW : EndsNodup (W₁ ++ W₂)) (hf₁ : IsFusion W₁ bs mid) (hf₂ : IsFusion W₂ mid out) :
    IsFusion (W₁ ++ W₂) bs out := by
  obtain ⟨f₁, ν₁, a₁, b₁, c₁, d₁, e₁⟩ := hf₁
  obtain ⟨f₂, ν₂, a₂, b₂, c₂, d₂, e₂⟩ := hf₂
  have hends : ∀ u, AtEnd W₂ u → ¬ AtEnd W₁ u := fun u h => not_atEnd_of_endsNodup_append hW h
  have hholdsMid : ∀ j u y, BlockHolds mid j u y ↔
      ∃ k < bs.length, f₁ k = j ∧ ∃ z, BlockHolds bs k u z ∧ ¬ AtEnd W₁ u ∧ y = ν₁ (k, z) := by
    intro j u y
    unfold BlockHolds
    simp only [(getD_perm_compEntries a₁ e₁ j).mem_iff, mem_compEntries, mem_keptEntries]
    constructor
    · rintro ⟨s, k, hk, hfk, c, hc, hn, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨k, hk, hfk, c.2.2, ⟨c.1, hc⟩, hn, rfl⟩
    · rintro ⟨k, hk, hfk, z, ⟨s, hs⟩, hn, rfl⟩
      exact ⟨s, k, hk, hfk, (s, u, z), hs, hn, rfl⟩
  have hpush : ∀ a c, BlockWireLink bs W₂ a c →
      BlockWireLink mid W₂ (f₁ a.1, ν₁ a) (f₁ c.1, ν₁ c) := by
    intro a c hl
    obtain ⟨w, hw, ha, hc⟩ := blockWireLink_iff.1 hl
    exact blockWireLink_iff.2 ⟨w, hw,
      (hholdsMid _ _ _).2 ⟨a.1, ha.lt, rfl, a.2, ha, hends _ ⟨w, hw, .inl rfl⟩, rfl⟩,
      (hholdsMid _ _ _).2 ⟨c.1, hc.lt, rfl, c.2, hc, hends _ ⟨w, hw, .inr rfl⟩, rfl⟩⟩
  have hpull : ∀ x y, BlockWireLink mid W₂ x y → ∃ a c, a.1 < bs.length ∧ c.1 < bs.length ∧
      BlockWireLink bs W₂ a c ∧ (f₁ a.1, ν₁ a) = x ∧ (f₁ c.1, ν₁ c) = y := by
    intro x y hl
    obtain ⟨w, hw, hx, hy⟩ := blockWireLink_iff.1 hl
    obtain ⟨k, hk, hfk, z, hz, -, hxz⟩ := (hholdsMid _ _ _).1 hx
    obtain ⟨k', hk', hfk', z', hz', -, hyz⟩ := (hholdsMid _ _ _).1 hy
    exact ⟨(k, z), (k', z'), hk, hk', blockWireLink_iff.2 ⟨w, hw, hz, hz'⟩, Prod.ext hfk hxz.symm,
      Prod.ext hfk' hyz.symm⟩
  have hΨ : ∀ a c, a.1 < bs.length → c.1 < bs.length → f₁ a.1 = f₁ c.1 → ν₁ a = ν₁ c →
      EqvGen' (BlockWireLink bs (W₁ ++ W₂)) a c := fun a c ha hc hf hν =>
    eqvGen_mono (fun _ _ => blockWireLink_append_left) ((d₁ a c ha hc hf).1 hν)
  refine ⟨fun k => f₂ (f₁ k), fun a => ν₂ (f₁ a.1, ν₁ a), fun k hk => a₂ _ (a₁ k hk), ?_, ?_, ?_,
    ?_⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := b₂ i hi
    obtain ⟨k, hk, rfl⟩ := b₁ j hj
    exact ⟨k, hk, rfl⟩
  · intro k hk k' hk'
    show f₂ (f₁ k) = f₂ (f₁ k') ↔ _
    rw [c₂ _ (a₁ k hk) _ (a₁ k' hk')]
    constructor
    · intro hb
      have key : ∀ j j', BlockJoin mid W₂ j j' → ∀ k < bs.length, ∀ k' < bs.length,
          f₁ k = j → f₁ k' = j' → BlockJoin bs (W₁ ++ W₂) k k' := by
        intro j j' hjj'
        induction hjj' with
        | rel hr =>
            intro k hk k' hk' hkj hk'j
            obtain ⟨y, y', hl⟩ := hr
            obtain ⟨a, c, ha, hc, hac, hax, hcy⟩ := hpull _ _ hl
            have hax1 := congrArg Prod.fst hax
            have hcy1 := congrArg Prod.fst hcy
            simp only at hax1 hcy1
            have hka : BlockJoin bs (W₁ ++ W₂) k a.1 :=
              blockJoin_append_left ((c₁ k hk a.1 ha).1 (hkj.trans hax1.symm))
            have hac' : BlockJoin bs (W₁ ++ W₂) a.1 c.1 :=
              .rel ⟨a.2, c.2, blockWireLink_append_right hac⟩
            have hck : BlockJoin bs (W₁ ++ W₂) c.1 k' :=
              blockJoin_append_left ((c₁ c.1 hc k' hk').1 (hcy1.trans hk'j.symm))
            exact (hka.trans hac').trans hck
        | refl j =>
            intro k hk k' hk' hkj hk'j
            exact blockJoin_append_left ((c₁ k hk k' hk').1 (hkj.trans hk'j.symm))
        | symm _ ih =>
            intro k hk k' hk' hkj hk'j
            exact (ih k' hk' k hk hk'j hkj).symm
        | trans h₁₂ _ ih₁ ih₂ =>
            intro k hk k' hk' hkj hk'j
            have hj'' := (eqvGen_iff_of (· < mid.length)
              (fun _ _ ⟨_, _, hl⟩ => blockWireLink_lt hl) h₁₂).1
              (hkj ▸ a₁ k hk)
            obtain ⟨k'', hk'', hfk''⟩ := b₁ _ hj''
            exact (ih₁ k hk k'' hk'' hkj hfk'').trans (ih₂ k'' hk'' k' hk' hfk'' hk'j)
      exact key _ _ hb k hk k' hk' rfl rfl
    · intro hb
      show EqvGen' (fun j j' => ∃ y y', BlockWireLink mid W₂ (j, y) (j', y')) (f₁ k) (f₁ k')
      refine eqvGen_lift_of hb f₁ fun a b ⟨z, z', hl⟩ => ?_
      rcases blockWireLink_append_cases hl with hl | hl
      · rw [(c₁ a (blockWireLink_lt hl).1 b (blockWireLink_lt hl).2).2 (.rel ⟨z, z', hl⟩)]
        exact .refl _
      · exact .rel ⟨_, _, hpush (a, z) (b, z') hl⟩
  · intro a c ha hc hf
    show ν₂ (f₁ a.1, ν₁ a) = ν₂ (f₁ c.1, ν₁ c) ↔ _
    rw [d₂ (f₁ a.1, ν₁ a) (f₁ c.1, ν₁ c) (a₁ _ ha) (a₁ _ hc) hf]
    constructor
    · intro he
      have key : ∀ x y, EqvGen' (BlockWireLink mid W₂) x y → ∀ a c, a.1 < bs.length →
          c.1 < bs.length → (f₁ a.1, ν₁ a) = x → (f₁ c.1, ν₁ c) = y →
          EqvGen' (BlockWireLink bs (W₁ ++ W₂)) a c := by
        intro x y hxy
        induction hxy with
        | rel hr =>
            intro a c ha hc hax hcy
            obtain ⟨a', c', ha', hc', hl, hax', hcy'⟩ := hpull _ _ hr
            have e₁ := hax.trans hax'.symm
            have e₃ := hcy'.trans hcy.symm
            have h1 := hΨ a a' ha ha' (congrArg Prod.fst e₁) (congrArg Prod.snd e₁)
            have h3 := hΨ c' c hc' hc (congrArg Prod.fst e₃) (congrArg Prod.snd e₃)
            exact (h1.trans (.rel (blockWireLink_append_right hl))).trans h3
        | refl x =>
            intro a c ha hc hax hcx
            have e := hax.trans hcx.symm
            exact hΨ a c ha hc (congrArg Prod.fst e) (congrArg Prod.snd e)
        | symm _ ih =>
            intro a c ha hc hax hcy
            exact (ih c a hc ha hcy hax).symm
        | trans hxy _ ih₁ ih₂ =>
            intro a c ha hc hax hcz
            have hy := (eqvGen_iff_of
              (fun t => ∃ b : Nat × Nat, b.1 < bs.length ∧ (f₁ b.1, ν₁ b) = t)
              (fun s t hl => let ⟨a', c', ha', hc', _, hs, ht⟩ := hpull s t hl
                ⟨⟨a', ha', hs⟩, ⟨c', hc', ht⟩⟩) hxy).1 ⟨a, ha, hax⟩
            obtain ⟨b, hb, hby⟩ := hy
            exact (ih₁ a b ha hb hax hby).trans (ih₂ b c hb hc hby hcz)
      exact key _ _ he a c ha hc rfl rfl
    · intro he
      refine eqvGen_lift_of he (fun x : Nat × Nat => (f₁ x.1, ν₁ x)) fun x y hl => ?_
      rcases blockWireLink_append_cases hl with hl | hl
      · have hfx : f₁ x.1 = f₁ y.1 :=
          (c₁ _ (blockWireLink_lt hl).1 _ (blockWireLink_lt hl).2).2 (.rel ⟨x.2, y.2, hl⟩)
        have hνx : ν₁ x = ν₁ y :=
          (d₁ x y (blockWireLink_lt hl).1 (blockWireLink_lt hl).2 hfx).2 (.rel hl)
        show EqvGen' _ (f₁ x.1, ν₁ x) (f₁ y.1, ν₁ y)
        rw [hfx, hνx]
        exact .refl _
      · exact .rel (hpush x y hl)
  · intro i hi
    refine (e₂ i hi).trans ?_
    rw [compEntries_eq, compEntries_eq]
    have hJ : ((List.range mid.length).filter fun j => f₂ j == i).Nodup :=
      List.Pairwise.filter _ List.nodup_range
    have step₁ : (((List.range mid.length).filter fun j => f₂ j == i).flatMap
        (keptEntries mid W₂ ν₂)).Perm (((List.range mid.length).filter fun j => f₂ j == i).flatMap
          fun j => ((List.range bs.length).filter fun k => f₁ k == j).flatMap
            (keptEntries bs (W₁ ++ W₂) fun a => ν₂ (f₁ a.1, ν₁ a))) :=
      perm_flatMap_congr fun j _ => keptEntries_mid_perm ν₂ (getD_perm_compEntries a₁ e₁ j)
    refine step₁.trans ((perm_flatMap_group (List.range bs.length) f₁ hJ _).trans
      (List.Perm.of_eq ?_))
    congr 1
    refine List.filter_congr fun k hk => ?_
    have hk' := List.mem_range.1 hk
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, List.mem_filter, List.mem_range,
      beq_iff_eq]
    exact ⟨fun h => h.2, fun h => ⟨a₁ k hk', h⟩⟩

end Append

/-! ## (F6) Units -/

section Units

namespace StaticFusion

/-- **The component map of a unit fusion**: each of the first `n` blocks is its own component;
the η-block of the leaf `t` joins the block `hol t` holding `w·π_t`. -/
def etaFusionComp (n : Nat) (hol : Nat → Nat) (j : Nat) : Nat := if j < n then j else hol (j - n)

/-- **The class map of a unit fusion**: the variable `0` of the η-block of the leaf `t` is sent
to the variable `zt t` of `w·π_t` in its block; every other global variable is its own class. -/
def etaFusionClass (n : Nat) (hol zt : Nat → Nat) (a : Nat × Nat) : Nat × Nat :=
  if a.1 < n then a else if a.2 = 0 then (hol (a.1 - n), zt (a.1 - n)) else a

/-- **The naming of a unit fusion**: a class of a variable of the first `n` blocks named by the
double of the variable; the other classes, of the η-blocks, by odd names. -/
def etaFusionName (n ℓ : Nat) (hol zt : Nat → Nat) (a : Nat × Nat) : Nat :=
  if (etaFusionClass n hol zt a).1 < n then 2 * (etaFusionClass n hol zt a).2
  else 2 * (ℓ * (etaFusionClass n hol zt a).2 + ((etaFusionClass n hol zt a).1 - n)) + 1

theorem atEnd_cutWires {A : Formula} {w v u : SequentVertex} :
    AtEnd (cutWires A w v) u ↔ ∃ π ∈ A.leafRoutes, u = (w.1, w.2 ++ π) ∨ u = (v.1, v.2 ++ π) := by
  simp only [AtEnd, cutWires, List.mem_map]
  constructor
  · rintro ⟨_, ⟨π, hπ, rfl⟩, h⟩
    exact ⟨π, hπ, h.imp Eq.symm Eq.symm⟩
  · rintro ⟨π, hπ, h⟩
    exact ⟨_, ⟨π, hπ, rfl⟩, h.imp Eq.symm Eq.symm⟩

theorem not_atEnd_cutWires_of_root {A : Formula} {w u x : SequentVertex} (hw : x.1 ≠ w.1)
    (hu : x.1 ≠ u.1) : ¬ AtEnd (cutWires A w u) x := by
  rw [atEnd_cutWires]
  rintro ⟨π, -, h | h⟩
  · exact hw (by rw [h])
  · exact hu (by rw [h])

theorem getD_map_of_lt {α β : Type} {l : List (List α)} (F : List α → List β) {t : Nat}
    (ht : t < l.length) : (l.map F).getD t [] = F (l.getD t []) := by
  rw [getD_eq_getElem_of_lt (by simpa using ht), getD_eq_getElem_of_lt ht, List.getElem_map]

theorem etaBlocks_length {A : Formula} {u u' : SequentVertex} {σ τ : List Branch → Bool} :
    (etaBlocks A u u' σ τ).length = A.leafRoutes.length := List.length_map _

theorem etaBlocks_getD {A : Formula} {u u' : SequentVertex} {σ τ : List Branch → Bool} {t : Nat}
    (ht : t < A.leafRoutes.length) :
    (etaBlocks A u u' σ τ).getD t [] =
      [(σ (A.leafRoutes.getD t []), (u.1, u.2 ++ A.leafRoutes.getD t []), 0),
        (τ (A.leafRoutes.getD t []), (u'.1, u'.2 ++ A.leafRoutes.getD t []), 0)] :=
  getD_map_of_lt _ ht

theorem leafRoutes_getD_inj {A : Formula} {t t' : Nat} (ht : t < A.leafRoutes.length)
    (ht' : t' < A.leafRoutes.length) (h : A.leafRoutes.getD t [] = A.leafRoutes.getD t' []) :
    t = t' := by
  rw [getD_eq_getElem_of_lt ht, getD_eq_getElem_of_lt ht'] at h
  exact (List.Nodup.getElem_inj (Formula.leafRoutes_nodup A)).1 h

theorem leafRoutes_exists_getD {A : Formula} {π : List Branch} (hπ : π ∈ A.leafRoutes) :
    ∃ t < A.leafRoutes.length, A.leafRoutes.getD t [] = π := by
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hπ
  exact ⟨t, ht, getD_eq_getElem_of_lt ht⟩

theorem leaf_route_inj {v : SequentVertex} {π π' : List Branch}
    (h : ((v.1, v.2 ++ π) : SequentVertex) = (v.1, v.2 ++ π')) : π = π' :=
  List.append_cancel_left (congrArg Prod.snd h)

/-- **The wire links of a unit fusion**: the variable of `w·π_t` in its block, with the variable
`0` of the η-block of the leaf `t`. -/
theorem blockWireLink_eta_iff {A : Formula} {w u u' : SequentVertex} {σ τ : List Branch → Bool}
    {bs : List Block} {hol : Nat → Nat} {ent : Nat → Bool × SequentVertex × Nat}
    (hwu : w.1 ≠ u.1) (hwu' : w.1 ≠ u'.1) (huu' : u.1 ≠ u'.1)
    (hu : ∀ π ∈ A.leafRoutes, ¬ BlocksHold bs (u.1, u.2 ++ π))
    (hhol : ∀ t < A.leafRoutes.length, ent t ∈ bs.getD (hol t) [] ∧
      (ent t).2.1 = (w.1, w.2 ++ A.leafRoutes.getD t []))
    (huniq : ∀ t < A.leafRoutes.length, ∀ k c, c ∈ bs.getD k [] →
      c.2.1 = (w.1, w.2 ++ A.leafRoutes.getD t []) → k = hol t ∧ c = ent t)
    (a c : Nat × Nat) :
    BlockWireLink (bs ++ etaBlocks A u u' σ τ) (cutWires A w u) a c ↔
      ∃ t < A.leafRoutes.length, a = (hol t, (ent t).2.2) ∧ c = (bs.length + t, 0) := by
  rw [blockWireLink_iff]
  constructor
  · rintro ⟨wr, hwr, ⟨s, hs⟩, ⟨s', hs'⟩⟩
    obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hwr
    obtain ⟨t, ht, rfl⟩ := leafRoutes_exists_getD hπ
    refine ⟨t, ht, ?_, ?_⟩
    · by_cases ha : a.1 < bs.length
      · rw [getD_append_left ha] at hs
        obtain ⟨h1, h2⟩ := huniq t ht a.1 _ hs rfl
        obtain ⟨k, z⟩ := a
        simp only at h1 h2 ⊢
        rw [h1, ← h2]
      · rw [getD_append_right (by omega)] at hs
        exfalso
        by_cases ht' : a.1 - bs.length < A.leafRoutes.length
        · rw [etaBlocks_getD ht'] at hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with he | he
          · exact hwu (congrArg (fun x => x.2.1.1) he)
          · exact hwu' (congrArg (fun x => x.2.1.1) he)
        · rw [getD_eq_nil_of_le (by rw [etaBlocks_length]; omega)] at hs
          exact List.not_mem_nil hs
    · by_cases hc : c.1 < bs.length
      · rw [getD_append_left hc] at hs'
        exact absurd ⟨_, getD_mem hc, _, hs', rfl⟩ (hu _ hπ)
      · rw [getD_append_right (by omega)] at hs'
        by_cases ht' : c.1 - bs.length < A.leafRoutes.length
        · rw [etaBlocks_getD ht'] at hs'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
          rcases hs' with he | he
          · have h2 : ((u.1, u.2 ++ A.leafRoutes.getD t []) : SequentVertex) =
                (u.1, u.2 ++ A.leafRoutes.getD (c.1 - bs.length) []) := congrArg (fun x => x.2.1) he
            have h3 : c.2 = 0 := congrArg (fun x => x.2.2) he
            have := leafRoutes_getD_inj ht ht' (leaf_route_inj h2)
            exact Prod.ext (by simp only; omega) h3
          · exact absurd (congrArg (fun x => x.2.1.1) he) huu'
        · rw [getD_eq_nil_of_le (by rw [etaBlocks_length]; omega)] at hs'
          exact absurd hs' List.not_mem_nil
  · rintro ⟨t, ht, rfl, rfl⟩
    refine ⟨((w.1, w.2 ++ A.leafRoutes.getD t []), (u.1, u.2 ++ A.leafRoutes.getD t [])),
      List.mem_map.2 ⟨_, getD_mem ht, rfl⟩, ⟨(ent t).1, ?_⟩, ⟨σ (A.leafRoutes.getD t []), ?_⟩⟩
    · obtain ⟨h1, h2⟩ := hhol t ht
      rw [getD_append_left (lt_of_mem_getD h1)]
      show ((ent t).1, (w.1, w.2 ++ A.leafRoutes.getD t []), (ent t).2.2) ∈ bs.getD (hol t) []
      rw [← h2]
      exact h1
    · show (σ _, _, 0) ∈ (bs ++ etaBlocks A u u' σ τ).getD (bs.length + t) []
      rw [getD_append_right (by omega), show bs.length + t - bs.length = t by omega,
        etaBlocks_getD ht]
      exact List.mem_cons_self

/-- **The naming of a unit fusion separates classes within a component.** -/
theorem etaFusionName_eq_iff {n ℓ : Nat} {hol zt : Nat → Nat} (hhol : ∀ t < ℓ, hol t < n)
    {a c : Nat × Nat} (ha : a.1 < n + ℓ) (hc : c.1 < n + ℓ)
    (hf : etaFusionComp n hol a.1 = etaFusionComp n hol c.1) :
    etaFusionName n ℓ hol zt a = etaFusionName n ℓ hol zt c ↔
      etaFusionClass n hol zt a = etaFusionClass n hol zt c := by
  have fst_lt : ∀ x : Nat × Nat, x.1 < n + ℓ → (etaFusionClass n hol zt x).1 < n →
      (etaFusionClass n hol zt x).1 = etaFusionComp n hol x.1 := by
    intro x _ h
    unfold etaFusionClass etaFusionComp at *
    by_cases hx : x.1 < n
    · simp [hx]
    · by_cases h0 : x.2 = 0
      · simp [hx, h0]
      · simp only [hx, h0, ite_false] at h
  have of_not_lt : ∀ x : Nat × Nat, x.1 < n + ℓ → ¬ (etaFusionClass n hol zt x).1 < n →
      etaFusionClass n hol zt x = x := by
    intro x hx h
    unfold etaFusionClass at *
    by_cases hx' : x.1 < n
    · simp [hx'] at h
    · by_cases h0 : x.2 = 0
      · simp only [hx', h0, ite_false, ite_true] at h
        exact absurd (hhol _ (by omega)) h
      · simp [hx', h0]
  have ga := of_not_lt a ha
  have gc := of_not_lt c hc
  have fa := fst_lt a ha
  have fc := fst_lt c hc
  unfold etaFusionName
  generalize etaFusionClass n hol zt a = κa at *
  generalize etaFusionClass n hol zt c = κc at *
  by_cases h1 : κa.1 < n <;> by_cases h2 : κc.1 < n
  · simp only [h1, h2, ite_true]
    constructor
    · intro h
      exact Prod.ext ((fa h1).trans (hf.trans (fc h2).symm)) (by omega)
    · rintro rfl
      rfl
  · simp only [h1, h2, ite_true, ite_false]
    constructor
    · intro h
      omega
    · intro h
      rw [h] at h1
      exact absurd h1 h2
  · simp only [h1, h2, ite_true, ite_false]
    constructor
    · intro h
      omega
    · intro h
      rw [h] at h1
      exact absurd h2 h1
  · simp only [h1, h2, ite_false]
    have ea := ga h1
    have ec := gc h2
    subst ea ec
    constructor
    · intro h
      have := mul_add_inj (n := ℓ) (by omega : κa.1 - n < ℓ) (by omega : κc.1 - n < ℓ)
        (by omega : ℓ * κa.2 + (κa.1 - n) = ℓ * κc.2 + (κc.1 - n))
      exact Prod.ext (by omega) this.1
    · rintro rfl
      rfl

/-- **The fusion of blocks with η-blocks**, explicitly. -/
theorem isFusion_eta {A : Formula} {w u u' : SequentVertex} {σ τ : List Branch → Bool}
    {bs : List Block} {hol : Nat → Nat} {ent : Nat → Bool × SequentVertex × Nat}
    (hwu : w.1 ≠ u.1) (hwu' : w.1 ≠ u'.1) (huu' : u.1 ≠ u'.1)
    (hu : ∀ π ∈ A.leafRoutes, ¬ BlocksHold bs (u.1, u.2 ++ π))
    (hhol : ∀ t < A.leafRoutes.length, ent t ∈ bs.getD (hol t) [] ∧
      (ent t).2.1 = (w.1, w.2 ++ A.leafRoutes.getD t []))
    (huniq : ∀ t < A.leafRoutes.length, ∀ k c, c ∈ bs.getD k [] →
      c.2.1 = (w.1, w.2 ++ A.leafRoutes.getD t []) → k = hol t ∧ c = ent t) :
    IsFusion (cutWires A w u) (bs ++ etaBlocks A u u' σ τ)
      ((List.range bs.length).map (compEntries (bs ++ etaBlocks A u u' σ τ) (cutWires A w u)
        (etaFusionComp bs.length hol)
        (etaFusionName bs.length A.leafRoutes.length hol fun t => (ent t).2.2))) := by
  have hWL := blockWireLink_eta_iff (σ := σ) (τ := τ) hwu hwu' huu' hu hhol huniq
  have hholn : ∀ t < A.leafRoutes.length, hol t < bs.length :=
    fun t ht => lt_of_mem_getD (hhol t ht).1
  have hlen : (bs ++ etaBlocks A u u' σ τ).length = bs.length + A.leafRoutes.length := by
    rw [List.length_append, etaBlocks_length]
  have hgen : ∀ j j', (∃ z z', BlockWireLink (bs ++ etaBlocks A u u' σ τ) (cutWires A w u) (j, z)
      (j', z')) ↔ ∃ t < A.leafRoutes.length, j = hol t ∧ j' = bs.length + t := by
    intro j j'
    constructor
    · rintro ⟨z, z', hl⟩
      obtain ⟨t, ht, h1, h2⟩ := (hWL _ _).1 hl
      exact ⟨t, ht, congrArg Prod.fst h1, congrArg Prod.fst h2⟩
    · rintro ⟨t, ht, rfl, rfl⟩
      exact ⟨_, _, (hWL _ _).2 ⟨t, ht, rfl, rfl⟩⟩
  refine ⟨etaFusionComp bs.length hol,
    etaFusionName bs.length A.leafRoutes.length hol fun t => (ent t).2.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hlen] at hj
    simp only [List.length_map, List.length_range]
    unfold etaFusionComp
    split
    · assumption
    · exact hholn _ (by omega)
  · intro i hi
    simp only [List.length_map, List.length_range] at hi
    exact ⟨i, by rw [hlen]; omega, by simp [etaFusionComp, hi]⟩
  · intro j hj j' hj'
    rw [hlen] at hj hj'
    have hrep : ∀ j < bs.length + A.leafRoutes.length,
        BlockJoin (bs ++ etaBlocks A u u' σ τ) (cutWires A w u) j
          (etaFusionComp bs.length hol j) := by
      intro j hj
      unfold etaFusionComp
      split
      · exact .refl _
      · exact .symm (.rel ((hgen _ _).2 ⟨j - bs.length, by omega, rfl, by omega⟩))
    constructor
    · intro he
      exact (hrep j hj).trans (he ▸ (hrep j' hj').symm)
    · intro hb
      refine eqvGen_eq_of (etaFusionComp bs.length hol) (fun a b hab => ?_) hb
      obtain ⟨t, ht, rfl, rfl⟩ := (hgen a b).1 hab
      simp [etaFusionComp, hholn t ht, show ¬ (bs.length + t < bs.length) by omega]
  · intro a c ha hc hf
    rw [hlen] at ha hc
    rw [etaFusionName_eq_iff hholn ha hc hf]
    refine (eqvGen_iff_eq_of (fun x : Nat × Nat => x.1 < bs.length + A.leafRoutes.length)
      (etaFusionClass bs.length hol fun t => (ent t).2.2) (fun x y hl => ?_) (fun x hx => ?_)
      ha hc).symm
    · obtain ⟨t, ht, rfl, rfl⟩ := (hWL x y).1 hl
      simp [etaFusionClass, hholn t ht, show ¬ (bs.length + t < bs.length) by omega]
    · unfold etaFusionClass
      by_cases hxn : x.1 < bs.length
      · simp only [hxn, ite_true]
        exact .refl _
      · by_cases hx0 : x.2 = 0
        · simp only [hxn, hx0, ite_false, ite_true]
          refine .symm (.rel ((hWL _ _).2 ⟨x.1 - bs.length, by omega, rfl, ?_⟩))
          obtain ⟨k, z⟩ := x
          simp only at hxn hx0 ⊢
          rw [hx0]
          congr 1
          omega
        · simp only [hxn, hx0, ite_false]
          exact .refl _
  · intro i hi
    simp only [List.getElem_map, List.getElem_range]
    exact List.Perm.refl _

/-- **A block with its η-blocks, fused, is the block with its leaves moved**, up to a
renaming and a reordering. -/
theorem blockVariant_eta {A : Formula} {w u u' : SequentVertex} {σ τ : List Branch → Bool}
    {bs : List Block} {g : SequentVertex → SequentVertex} {hol : Nat → Nat}
    {ent : Nat → Bool × SequentVertex × Nat} (hwu' : w.1 ≠ u'.1) (huu' : u.1 ≠ u'.1)
    (hcount : ∀ π ∈ A.leafRoutes, bs.flatten.countP (fun c => c.2.1 = (w.1, w.2 ++ π)) = 1)
    (hsign : ∀ π ∈ A.leafRoutes, ∀ c ∈ bs.flatten, c.2.1 = (w.1, w.2 ++ π) → c.1 = τ π)
    (hu : ∀ π ∈ A.leafRoutes, ¬ BlocksHold bs (u.1, u.2 ++ π))
    (hg : ∀ π ∈ A.leafRoutes, g (w.1, w.2 ++ π) = (u'.1, u'.2 ++ π))
    (hgfix : ∀ c ∈ bs.flatten, (∀ π ∈ A.leafRoutes, c.2.1 ≠ (w.1, w.2 ++ π)) → g c.2.1 = c.2.1)
    (hhol : ∀ t < A.leafRoutes.length, ent t ∈ bs.getD (hol t) [] ∧
      (ent t).2.1 = (w.1, w.2 ++ A.leafRoutes.getD t []))
    (huniq : ∀ t < A.leafRoutes.length, ∀ k c, c ∈ bs.getD k [] →
      c.2.1 = (w.1, w.2 ++ A.leafRoutes.getD t []) → k = hol t ∧ c = ent t)
    {k : Nat} (hk : k < bs.length) :
    BlockVariant (compEntries (bs ++ etaBlocks A u u' σ τ) (cutWires A w u)
        (etaFusionComp bs.length hol)
        (etaFusionName bs.length A.leafRoutes.length hol fun t => (ent t).2.2) k)
      (Block.move g (bs.getD k [])) := by
  have hholn : ∀ t < A.leafRoutes.length, hol t < bs.length :=
    fun t ht => lt_of_mem_getD (hhol t ht).1
  have hflat : ∀ {c : Bool × SequentVertex × Nat}, c ∈ bs.getD k [] → c ∈ bs.flatten :=
    fun hc => List.mem_flatten.2 ⟨_, getD_mem hk, hc⟩
  -- the entries of the component of `k`
  have hcomp : compEntries (bs ++ etaBlocks A u u' σ τ) (cutWires A w u)
      (etaFusionComp bs.length hol)
      (etaFusionName bs.length A.leafRoutes.length hol fun t => (ent t).2.2) k =
      ((bs.getD k []).filter fun c => !decide (AtEnd (cutWires A w u) c.2.1)).map
          (fun c => (c.1, c.2.1, 2 * c.2.2)) ++
        ((List.range A.leafRoutes.length).filter fun t => hol t == k).map fun t =>
          (τ (A.leafRoutes.getD t []), (u'.1, u'.2 ++ A.leafRoutes.getD t []),
            2 * (ent t).2.2) := by
    rw [compEntries_eq, List.length_append, etaBlocks_length, List.range_add, List.filter_append,
      List.flatMap_append]
    congr 1
    · rw [filter_range_eq_singleton (x := k) _ hk fun t ht => by
        simp [etaFusionComp, ht], List.flatMap_singleton]
      unfold keptEntries
      rw [getD_append_left hk]
      refine List.map_congr_left fun c _ => ?_
      simp [etaFusionName, etaFusionClass, hk]
    · rw [List.filter_map, List.flatMap_map, List.map_eq_flatMap]
      have e : ((List.range A.leafRoutes.length).filter
          ((fun j => etaFusionComp bs.length hol j == k) ∘ fun x => bs.length + x)) =
          (List.range A.leafRoutes.length).filter fun t => hol t == k :=
        List.filter_congr fun t _ => by
          simp [etaFusionComp, show ¬ (bs.length + t < bs.length) by omega]
      rw [e]
      refine CellNets.flatMap_congr_mem fun t ht => ?_
      have ht' : t < A.leafRoutes.length := List.mem_range.1 (List.mem_filter.1 ht).1
      unfold keptEntries
      rw [getD_append_right (by omega), show bs.length + t - bs.length = t by omega,
        etaBlocks_getD ht']
      have h1 : (!decide (AtEnd (cutWires A w u) (u.1, u.2 ++ A.leafRoutes.getD t []))) =
          false := by
        simp only [Bool.not_eq_false', decide_eq_true_iff]
        exact atEnd_cutWires.2 ⟨_, getD_mem ht', .inr rfl⟩
      have h2 : (!decide (AtEnd (cutWires A w u) (u'.1, u'.2 ++ A.leafRoutes.getD t []))) =
          true := by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact not_atEnd_cutWires_of_root (Ne.symm hwu') (Ne.symm huu')
      simp only [List.filter_cons, h1, h2, List.filter_nil, List.map_cons, List.map_nil,
        Bool.false_eq_true, ite_false, ite_true]
      simp [etaFusionName, etaFusionClass, hholn t ht',
        show ¬ (bs.length + t < bs.length) by omega]
  -- the renaming back
  obtain ⟨φ, hφ⟩ := VariablePermutation.exists_extending
    ((bs.getD k []).map fun c => (2 * c.2.2, c.2.2)) (by
      intro p hp q hq
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hp
      obtain ⟨c', -, rfl⟩ := List.mem_map.1 hq
      simp only
      omega)
  refine ⟨φ, ?_⟩
  rw [hcomp, List.map_append, List.map_map, List.map_map]
  have eA : ((bs.getD k []).filter fun c => !decide (AtEnd (cutWires A w u) c.2.1)).map
      ((fun c => (c.1, c.2.1, φ.forward c.2.2)) ∘ fun c => (c.1, c.2.1, 2 * c.2.2)) =
      (bs.getD k []).filter fun c => !decide (AtEnd (cutWires A w u) c.2.1) := by
    conv => rhs; rw [← List.map_id ((bs.getD k []).filter _)]
    refine List.map_congr_left fun c hc => ?_
    have := hφ (2 * c.2.2, c.2.2) (List.mem_map.2 ⟨c, (List.mem_filter.1 hc).1, rfl⟩)
    simp only [Function.comp_apply, id] at this ⊢
    rw [this]
  have eB : ((List.range A.leafRoutes.length).filter fun t => hol t == k).map
      ((fun c => (c.1, c.2.1, φ.forward c.2.2)) ∘ fun t =>
        (τ (A.leafRoutes.getD t []), (u'.1, u'.2 ++ A.leafRoutes.getD t []), 2 * (ent t).2.2)) =
      ((List.range A.leafRoutes.length).filter fun t => hol t == k).map fun t =>
        (τ (A.leafRoutes.getD t []), (u'.1, u'.2 ++ A.leafRoutes.getD t []), (ent t).2.2) := by
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨ht1, ht2⟩ := List.mem_filter.1 ht
    have hkt : hol t = k := by simpa using ht2
    have ht' := List.mem_range.1 ht1
    have := hφ (2 * (ent t).2.2, (ent t).2.2)
      (List.mem_map.2 ⟨ent t, hkt ▸ (hhol t ht').1, rfl⟩)
    simp only [Function.comp_apply] at this ⊢
    rw [this]
  rw [eA, eB]
  -- the block, split at the wire ends
  have eF : ((bs.getD k []).filter fun c => !decide (AtEnd (cutWires A w u) c.2.1)).map
      (fun c => (c.1, g c.2.1, c.2.2)) =
      (bs.getD k []).filter fun c => !decide (AtEnd (cutWires A w u) c.2.1) := by
    conv => rhs; rw [← List.map_id ((bs.getD k []).filter _)]
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨hc1, hc2⟩ := List.mem_filter.1 hc
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc2
    rw [hgfix c (hflat hc1) fun π hπ he => hc2 (atEnd_cutWires.2 ⟨π, hπ, .inl he⟩)]
    rfl
  have hB : (((bs.getD k []).filter fun c =>
      !(!decide (AtEnd (cutWires A w u) c.2.1))).map (fun c => (c.1, g c.2.1, c.2.2))).Perm
      (((List.range A.leafRoutes.length).filter fun t => hol t == k).map fun t =>
        (τ (A.leafRoutes.getD t []), (u'.1, u'.2 ++ A.leafRoutes.getD t []), (ent t).2.2)) := by
    -- an entry at a wire end of the block is at some `w·π_t`
    have hend : ∀ c ∈ bs.getD k [], AtEnd (cutWires A w u) c.2.1 →
        ∃ t < A.leafRoutes.length, c.2.1 = (w.1, w.2 ++ A.leafRoutes.getD t []) := by
      intro c hc he
      obtain ⟨π, hπ, h | h⟩ := atEnd_cutWires.1 he
      · obtain ⟨t, ht, rfl⟩ := leafRoutes_exists_getD hπ
        exact ⟨t, ht, h⟩
      · exact absurd ⟨_, getD_mem hk, c, hc, h⟩ (hu π hπ)
    refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun x => ?_
    · refine nodup_map_of_injOn ?_ fun c hc c' hc' he => ?_
      · refine nodup_filter_of_countP_key (fun c => c.2.1) fun c hc hq => ?_
        simp only [Bool.not_not, decide_eq_true_iff] at hq
        obtain ⟨t, ht, hct⟩ := hend c hc hq
        rw [hct]
        calc (bs.getD k []).countP (fun y => decide (y.2.1 = (w.1, w.2 ++ A.leafRoutes.getD t [])))
            ≤ bs.flatten.countP (fun y => decide (y.2.1 = (w.1, w.2 ++ A.leafRoutes.getD t []))) :=
              (List.sublist_flatten_of_mem (getD_mem hk)).countP_le
          _ = 1 := hcount _ (getD_mem ht)
      · obtain ⟨hc1, hc2⟩ := List.mem_filter.1 hc
        obtain ⟨hc1', hc2'⟩ := List.mem_filter.1 hc'
        simp only [Bool.not_not, decide_eq_true_iff] at hc2 hc2'
        obtain ⟨t, ht, hct⟩ := hend c hc1 hc2
        obtain ⟨t', ht', hct'⟩ := hend c' hc1' hc2'
        simp only [Prod.mk.injEq] at he
        obtain ⟨e1, e2, e3⟩ := he
        rw [hct, hct', hg _ (getD_mem ht), hg _ (getD_mem ht')] at e2
        have := leafRoutes_getD_inj ht ht' (leaf_route_inj e2)
        subst this
        exact Prod.ext e1 (Prod.ext (hct.trans hct'.symm) e3)
    · refine nodup_map_of_injOn (List.Pairwise.filter _ List.nodup_range) fun t ht t' ht' he => ?_
      have he' : u'.2 ++ A.leafRoutes.getD t [] = u'.2 ++ A.leafRoutes.getD t' [] :=
        congrArg (fun x => x.2.1.2) he
      exact leafRoutes_getD_inj (List.mem_range.1 (List.mem_filter.1 ht).1)
        (List.mem_range.1 (List.mem_filter.1 ht').1) (List.append_cancel_left he')
    · simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.not_not, decide_eq_true_iff,
        beq_iff_eq]
      constructor
      · rintro ⟨c, ⟨hc, he⟩, rfl⟩
        obtain ⟨t, ht, hct⟩ := hend c hc he
        obtain ⟨hkt, rfl⟩ := huniq t ht k c hc hct
        refine ⟨t, ⟨ht, hkt.symm⟩, ?_⟩
        rw [hct, hg _ (getD_mem ht), hsign _ (getD_mem ht) _ (hflat hc) hct]
      · rintro ⟨t, ⟨ht, hkt⟩, rfl⟩
        obtain ⟨h1, h2⟩ := hhol t ht
        rw [hkt] at h1
        refine ⟨ent t, ⟨h1, atEnd_cutWires.2 ⟨_, getD_mem ht, .inl h2⟩⟩, ?_⟩
        rw [h2, hg _ (getD_mem ht), hsign _ (getD_mem ht) _ (hflat h1) h2]
  refine List.Perm.trans ?_ ((List.filter_append_perm
    (fun c => !decide (AtEnd (cutWires A w u) c.2.1)) (bs.getD k [])).map _)
  rw [List.map_append, eF]
  exact List.Perm.append_left _ hB.symm

end StaticFusion

/-- **(F6) Units**: when `bs` holds each leaf `w·π` of `A` once, with the sign `τ π`, and no
`u·π`, every fusion along the cut wires with the η-blocks between `u` and `u'` is `bs` with each
`w·π` moved to `u'·π`, up to presentation. -/
theorem IsFusion.units {A : Formula} {w u u' : SequentVertex} {σ τ : List Branch → Bool}
    {bs : List Block} {g : SequentVertex → SequentVertex} {out : List Block}
    (hwu : w.1 ≠ u.1) (hwu' : w.1 ≠ u'.1) (huu' : u.1 ≠ u'.1)
    (hcount : ∀ π ∈ A.leafRoutes, bs.flatten.countP (fun c => c.2.1 = (w.1, w.2 ++ π)) = 1)
    (hsign : ∀ π ∈ A.leafRoutes, ∀ c ∈ bs.flatten, c.2.1 = (w.1, w.2 ++ π) → c.1 = τ π)
    (hu : ∀ π ∈ A.leafRoutes, ¬ BlocksHold bs (u.1, u.2 ++ π))
    (hg : ∀ π ∈ A.leafRoutes, g (w.1, w.2 ++ π) = (u'.1, u'.2 ++ π))
    (hgfix : ∀ c ∈ bs.flatten, (∀ π ∈ A.leafRoutes, c.2.1 ≠ (w.1, w.2 ++ π)) → g c.2.1 = c.2.1)
    (h : IsFusion (cutWires A w u) (bs ++ etaBlocks A u u' σ τ) out) :
    BlocksPresEquiv out (bs.map (Block.move g)) := by
  have hex : ∀ t, ∃ p : Nat × (Bool × SequentVertex × Nat), t < A.leafRoutes.length →
      p.2 ∈ bs.getD p.1 [] ∧ p.2.2.1 = (w.1, w.2 ++ A.leafRoutes.getD t []) := by
    intro t
    by_cases ht : t < A.leafRoutes.length
    · obtain ⟨k, -, c, hc, hp⟩ := flatten_countP_eq_one_exists (hcount _ (getD_mem ht))
      exact ⟨(k, c), fun _ => ⟨hc, by simpa using hp⟩⟩
    · exact ⟨(0, (true, (0, []), 0)), fun h => absurd h ht⟩
  obtain ⟨P, hP⟩ := Classical.axiomOfChoice hex
  have huniq : ∀ t < A.leafRoutes.length, ∀ k c, c ∈ bs.getD k [] →
      c.2.1 = (w.1, w.2 ++ A.leafRoutes.getD t []) → k = (P t).1 ∧ c = (P t).2 := by
    intro t ht k c hc hcw
    obtain ⟨hc', hcw'⟩ := hP t ht
    exact flatten_countP_eq_one_unique (hcount _ (getD_mem ht)) hc (by simpa using hcw) hc'
      (by simpa using hcw')
  have h₀ := isFusion_eta (σ := σ) (τ := τ) (hol := fun t => (P t).1) (ent := fun t => (P t).2)
    hwu hwu' huu' hu hP huniq
  refine blocksPresEquiv_trans (h.unique h₀) ⟨bs.map (Block.move g), List.Perm.refl _, ?_⟩
  refine blocksVariant_of_getElem (by simp) fun k h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range]
  have hk : k < bs.length := by simpa using h₁
  rw [← getD_eq_getElem_of_lt hk]
  exact blockVariant_eta hwu' huu' hcount hsign hu hg hgfix hP huniq hk

end Units

/-! ## The cut's wires -/

section CutWires

/-- **The wires of a cut along `B ⊗ C`** are those along `B`, then those along `C`, at the
children. -/
theorem cutWires_tensor (B C : Formula) (w v : SequentVertex) :
    cutWires (.tensor B C) w v =
      cutWires B (child w .left) (child v .left) ++
        cutWires C (child w .right) (child v .right) := by
  simp only [cutWires, Formula.leafRoutes, child, List.map_append, List.map_map, Function.comp_def,
    List.append_assoc, List.cons_append, List.nil_append]

/-- **The wires of a cut along `B ⅋ C`** are those along `B`, then those along `C`, at the
children. -/
theorem cutWires_par (B C : Formula) (w v : SequentVertex) :
    cutWires (.par B C) w v =
      cutWires B (child w .left) (child v .left) ++
        cutWires C (child w .right) (child v .right) := by
  simp only [cutWires, Formula.leafRoutes, child, List.map_append, List.map_map, Function.comp_def,
    List.append_assoc, List.cons_append, List.nil_append]

/-- **A formula and its dual have the same cut wires** (`Formula.leafRoutes_dual`). -/
theorem cutWires_dual (A : Formula) (w v : SequentVertex) :
    cutWires A.dual w v = cutWires A w v := by
  simp only [cutWires, Formula.leafRoutes_dual]

/-- **The ends of a cut's wires are distinct** when its two addresses are apart: the leaf routes
are distinct (`Formula.leafRoutes_nodup`), and no address is below both. -/
theorem endsNodup_cutWires (A : Formula) {w v : SequentVertex} (h : Apart (Below w) (Below v)) :
    EndsNodup (cutWires A w v) := by
  have hwv : ∀ π π' : List Branch, ((w.1, w.2 ++ π) : SequentVertex) ≠ (v.1, v.2 ++ π') :=
    fun π π' he => h _ ⟨π, rfl⟩ ⟨π', congrArg StableSite.address he⟩
  have key : ∀ R : List (List Branch), R.Nodup →
      (R.flatMap fun π => [((w.1, w.2 ++ π) : SequentVertex), (v.1, v.2 ++ π)]).Nodup := by
    intro R hR
    induction R with
    | nil => exact List.nodup_nil
    | cons π R ih =>
        rw [List.nodup_cons] at hR
        rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append,
          List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, ih hR.2⟩
        · rw [List.mem_cons]
          rintro (he | he)
          · exact hwv π π he
          · obtain ⟨π', hπ', he'⟩ := List.mem_flatMap.1 he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
            rcases he' with he' | he'
            · exact hR.1 (leaf_route_inj he' ▸ hπ')
            · exact hwv π π' he'
        · intro he
          obtain ⟨π', hπ', he'⟩ := List.mem_flatMap.1 he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
          rcases he' with he' | he'
          · exact hwv π' π he'.symm
          · exact hR.1 (leaf_route_inj he' ▸ hπ')
  unfold EndsNodup cutWires
  rw [List.flatMap_map]
  exact key _ (Formula.leafRoutes_nodup A)

end CutWires

/-! ## The laws -/

/-- **The laws of static fusion** (`FusionLaws`), every field, with no hypothesis. -/
theorem fusionLaws : FusionLaws where
  bridge _ _ h := h.presentationEquivalent
  decode _ _ h := BlocksPresEquiv.of_presentationEquivalent h
  presEquiv_refl := blocksPresEquiv_refl
  presEquiv_symm _ _ h := blocksPresEquiv_symm h
  presEquiv_trans _ _ _ h h' := blocksPresEquiv_trans h h'
  unique _ _ _ _ h h' := h.unique h'
  exists_fusion := IsFusion.exists_fusion
  perm _ _ _ _ hp h := h.perm hp
  presEquiv _ _ _ _ hp h := h.presEquiv hp
  append _ _ _ _ _ hW h₁ h₂ := IsFusion.append hW h₁ h₂
  natural _ _ _ _ hinj h := h.natural hinj
  inert _ _ _ _ hZ h := h.inert hZ
  atomic _ _ _ _ h₁ h₁' h₂ h₂' := isFusion_blockMerge h₁ h₁' h₂ h₂'
  units _ _ _ _ _ _ _ _ _ hwu hwu' huu' hcount hsign hu hg hgfix h :=
    h.units hwu hwu' huu' hcount hsign hu hg hgfix
  bound _ _ _ _ hinj hfix := IsFusion.bound_iff hinj hfix

end TranscendentalSyntax.MLL.LocalisedStellar
