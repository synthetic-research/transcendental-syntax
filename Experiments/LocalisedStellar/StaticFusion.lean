import Experiments.LocalisedStellar.GDerivationBlocks
import Experiments.LocalisedStellar.CutNamings
import TranscendentalSyntax.LocatedComposition
import TranscendentalSyntax.CellNetDesequentialisation
import TranscendentalSyntax.SwitchingTestObservation

/-!
# The localised stellar model: static fusion of blocks

**Static fusion** (`IsFusion`, `fuseBlocks`): the blocks of nets joined along wires, as a
specification on blocks, addresses and variables, with no derivation, no cut elimination, no
execution and no unification.
- A wire joins two addresses (`Wire`). An entry is at a wire end (`AtEnd`), and the wire ends of a
  list are distinct (`EndsNodup`).
- Global variables are pairs (block index, variable), linked across each wire when one end is in the
  first block with the first variable and the other end in the second block with the second
  (`BlockWireLink`). Blocks are joined when some of their variables are (`BlockJoin`). `EqvGen'` is
  the equivalence a relation generates; core Lean has none.
- `IsFusion W bs out`: `out` has one block per component of the blocks and the wires, holding its
  blocks' entries off the wire ends (`compEntries`), with the variables named so that two of one
  component get one name exactly when they are linked. A set of variable-to-variable equations is
  solved by its quotient, so no most general unifier is needed. `fuseBlocks W bs` chooses a fusion.

**Presentation, on blocks.** `BlockVariant` renames a block's variables by a permutation, then
reorders its entries; `BlocksVariant` does so position by position; `BlocksPresEquiv` also reorders
the blocks. `blockNet` is the constellation with one star per block (`netBlockStar`).
- **(F0) The bridge** (`BlocksPresEquiv.presentationEquivalent`) and **(F0′) the decoding**
  (`BlocksPresEquiv.of_presentationEquivalent`): `BlocksPresEquiv` is exactly the equivalence of
  presentations of the block nets. A renaming then a reordering of a block is a variant map of its
  star, and a site ray determines its entry (`siteRay_inj`), so a variant map of block stars is a
  renaming then a reordering. On blocks the decoding needs no covering hypothesis: a block records
  an entry's sign, address and variable, and no atom index.
- `blocksPresEquiv_refl`, `blocksPresEquiv_symm` and `blocksPresEquiv_trans`: it is an equivalence.

**Uniqueness and existence.**
- **Uniqueness** up to presentation (`IsFusion.unique`): two component maps induce a bijection of
  the outputs; on each component the two namings have the same kernel, so one is a permutation of
  the other (`VariablePermutation.exists_extending`) on the finitely many names that occur.
- **Existence** (`IsFusion.exists_fusion`), along any wires: the components are indexed by induction
  on the number of blocks (`StaticFusion.exists_index_of_equivalence`), and a class of global
  variables is named by a representative chosen from the class itself (`StaticFusion.eqvRep`). The
  chosen fusion is a fusion (`isFusion_fuseBlocks`).

**The cut, statically.** `cutWires A w v` joins each leaf of `A` at `w` to the same leaf of `A^⊥`
at `v`. `fuseCut` fuses the operands' blocks along the cut's wires, placed exactly as `repComp`
places its operands: `f` named by `leftNames`, `g` by `rightNames`, and the cut at `cutIdx` and
`cutIdx + 1` (`isFusion_fuseCut`).

**The laws** are bundled in `FusionLaws`. The laws F1–F7 and their record, `fusionLaws`, which
takes no hypothesis, are in `LocalisedStellar.StaticFusionLaws`.

**The namings constrain phantoms.** `IsFusion` asks the naming to separate every global variable
`(k, z)` of a component, also when `z` occurs in no entry of block `k`. This lets the decomposition
(F2) use the composite naming directly, and it is why the units (F6) hold up to presentation only.

**Independence.** No definition or proof here uses a derivation beyond the static net's addresses,
a cut reduction, execution, `hMGU` or correctness. At the level of imports, the module imports the
static net (`LocalisedStellar.GDerivationBlocks`), the namings of a composite's entries
(`LocalisedStellar.CutNamings`), and three library modules: `LocatedComposition` for the leaf
routes of a formula, `CellNetDesequentialisation` for a lemma on lists, and
`SwitchingTestObservation` for two lemmas on stars. It imports no module of the localised model's
execution layer; the library's execution infrastructure comes in through `LocalisedStellar.Core`
and `SwitchingTestObservation`.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library. Fusion as a specification on blocks is not in the
sources.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.GDerivationBlocks` and `LocalisedStellar.CutNamings`, and the main library's
`LocatedComposition`, `CellNetDesequentialisation` and `SwitchingTestObservation`, through their
definitions and theorems.

**Changes from the research proofs.** The statements and proofs of the probes
`Probe/PolycategoryStaticFusionDefs.lean` and `Probe/PolycategoryStaticFusion.lean` (up to F1), of
branch `research/c3-v0-multiplicative` at a415129, unchanged but for these:
- the names: `WireLink` is `BlockWireLink`, since `MLL.WireLink` is another notion and is visible
  here, and the lemmas named after it follow (`wireLink_iff` and `wireLink_lt` are
  `StaticFusion.blockWireLink_iff` and `StaticFusion.blockWireLink_lt`); the probes' namespace
  `FusionAux`, of the generic lemmas and of the lemmas about the specification, is `StaticFusion`,
  after the modules;
- the probe's `FusionAux.flatMap_congr_mem` is `main`'s `CellNets.flatMap_congr_mem`, with the same
  statement, and is not ported;
- not ported here: the static net of a derivation with cuts (`GDeriv.sblocks`, `GDeriv.snet`),
  which is package 8's PR 8D, and `FusionAux.blockJoin_of_eqv`, which nothing uses;
- two docstrings no longer name research labels, and use `main`'s `repComp` for the probes'
  `compRep`; two statements are rewrapped, and the header is new.

**Scope.** Combinatorics on blocks: lists of entries (sign, address, variable) and wires between
addresses. No semantics is stated here; the agreement of fusion with execution is package 8's PR
8H.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Wires, and the specification of fusion -/

section Specification

/-- **A wire**: two addresses to be joined. -/
abbrev Wire : Type := SequentVertex × SequentVertex

/-- **An address is at an end of a wire of `W`.** -/
def AtEnd (W : List Wire) (u : SequentVertex) : Prop := ∃ w ∈ W, w.1 = u ∨ w.2 = u

instance (W : List Wire) (u : SequentVertex) : Decidable (AtEnd W u) :=
  inferInstanceAs (Decidable (∃ w ∈ W, w.1 = u ∨ w.2 = u))

/-- **The wire ends of `W` are pairwise distinct.** -/
def EndsNodup (W : List Wire) : Prop := (W.flatMap fun w => [w.1, w.2]).Nodup

/-- **Some entry of some block of `bs` is at the address `u`.** -/
def BlocksHold (bs : List Block) (u : SequentVertex) : Prop := ∃ b ∈ bs, ∃ c ∈ b, c.2.1 = u

/-- **Global variables `(block index, variable)` linked across a wire of `W`**: the wire's first
end is in the first block with the first variable, its second end in the second block with the
second variable. -/
def BlockWireLink (bs : List Block) (W : List Wire) (a c : Nat × Nat) : Prop :=
  ∃ w ∈ W, ∃ (b₁ b₂ : Bool) (h₁ : a.1 < bs.length) (h₂ : c.1 < bs.length),
    (b₁, w.1, a.2) ∈ bs[a.1] ∧ (b₂, w.2, c.2) ∈ bs[c.1]

/-- **The equivalence that a relation generates** (core Lean has none). -/
inductive EqvGen' {α : Type} (r : α → α → Prop) : α → α → Prop
  | rel {a b : α} : r a b → EqvGen' r a b
  | refl (a : α) : EqvGen' r a a
  | symm {a b : α} : EqvGen' r a b → EqvGen' r b a
  | trans {a b c : α} : EqvGen' r a b → EqvGen' r b c → EqvGen' r a c

/-- **Blocks joined through wires**: the equivalence generated by a link between their
variables. -/
def BlockJoin (bs : List Block) (W : List Wire) : Nat → Nat → Prop :=
  EqvGen' fun k k' => ∃ z z', BlockWireLink bs W (k, z) (k', z')

/-- **The entries of the blocks of component `i`**, in the order of the blocks: those off the wire
ends, each variable named by `ν` from its global variable. The blocks of component `i` are those
`k` with `f k = i`. -/
def compEntries (bs : List Block) (W : List Wire) (f : Nat → Nat) (ν : Nat × Nat → Nat)
    (i : Nat) : Block :=
  ((List.range bs.length).filter fun k => f k == i).flatMap fun k =>
    ((bs.getD k []).filter fun c => !decide (AtEnd W c.2.1)).map fun c => (c.1, c.2.1, ν (k, c.2.2))

/-- **`out` is a fusion of `bs` along `W`**: one block per component of the blocks and the wires
(`f` maps the blocks onto the components), holding its blocks' entries off the wire ends, with the
variables of a component named by `ν` so that two get one name exactly when they are linked. -/
def IsFusion (W : List Wire) (bs out : List Block) : Prop :=
  ∃ (f : Nat → Nat) (ν : Nat × Nat → Nat),
    (∀ k < bs.length, f k < out.length) ∧ (∀ i < out.length, ∃ k < bs.length, f k = i) ∧
    (∀ k < bs.length, ∀ k' < bs.length, f k = f k' ↔ BlockJoin bs W k k') ∧
    (∀ a c, a.1 < bs.length → c.1 < bs.length → f a.1 = f c.1 →
      (ν a = ν c ↔ EqvGen' (BlockWireLink bs W) a c)) ∧
    ∀ (i : Nat) (h : i < out.length), (out[i]).Perm (compEntries bs W f ν i)

open Classical in
/-- **A chosen fusion** of `bs` along `W` (`bs` itself if there were none; existence is the law
`FusionLaws.exists_fusion`). -/
noncomputable def fuseBlocks (W : List Wire) (bs : List Block) : List Block :=
  if h : ∃ out, IsFusion W bs out then h.choose else bs

end Specification

/-! ## Presentation, on blocks -/

section Presentation

/-- **A block is a variant of another**: its variables renamed by a permutation, then its entries
reordered. -/
def BlockVariant (b b' : Block) : Prop :=
  ∃ φ : VariablePermutation, (b.map fun c => (c.1, c.2.1, φ.forward c.2.2)).Perm b'

/-- **Block lists that are variants, position by position** (`List.Forall₂` is not in core
Lean). -/
inductive BlocksVariant : List Block → List Block → Prop
  | nil : BlocksVariant [] []
  | cons {b b' : Block} {bs bs' : List Block} :
      BlockVariant b b' → BlocksVariant bs bs' → BlocksVariant (b :: bs) (b' :: bs')

/-- **Two block lists present one net**: the second, reordered, is a variant of the first,
position by position. -/
def BlocksPresEquiv (bs bs' : List Block) : Prop := ∃ bs'', bs''.Perm bs' ∧ BlocksVariant bs bs''

/-- **The net of a block list**: one star per block, the site ray of each entry at its
address. -/
def blockNet (bs : List Block) : RawConstellation signature :=
  RawConstellation.ofList (bs.map netBlockStar)

end Presentation

/-! ## The cut, statically -/

section Cut

/-- **The wires of a cut along `A`**: each leaf of `A` at `w` to the same leaf of `A^⊥` at `v`
(`A` and `A^⊥` have the same leaf routes, `Formula.leafRoutes_dual`). -/
def cutWires (A : Formula) (w v : SequentVertex) : List Wire :=
  A.leafRoutes.map fun π => ((w.1, w.2 ++ π), (v.1, v.2 ++ π))

/-- **The static composite** of `f` over `Δ₁, A, Δ₂` and `g` over `Ψ₁, A^⊥, Ψ₂`, placed exactly
as `repComp` places its operands: `f` named by `leftNames`, `g` by `rightNames`, then fused along
the wires of the cut between the roots `cutIdx` and `cutIdx + 1`. -/
noncomputable def fuseCut (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) (g f : List Block) :
    List Block :=
  fuseBlocks (cutWires A (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []))
    (f.map (Block.move (permAddr (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂))) ++
      g.map (Block.move (permAddr (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂))))

end Cut

/-! ## The laws -/

section Laws

/-- **The variable of the first entry of `b` at `u`** (`0` when there is none). -/
def Block.varAt (b : Block) (u : SequentVertex) : Nat :=
  ((b.find? fun c => c.2.1 = u).map fun c => c.2.2).getD 0

/-- **The merge of two blocks along the wire `(u₁, u₂)`**: both blocks without the entries at the
ends, the variables of `b₁` doubled, the end variable of `b₂` sent to the double of the end variable
of `b₁`, the other variables of `b₂` to odd numbers. -/
def blockMerge (u₁ u₂ : SequentVertex) (b₁ b₂ : Block) : Block :=
  (b₁.filter fun c => c.2.1 ≠ u₁).map (fun c => (c.1, c.2.1, 2 * c.2.2)) ++
    (b₂.filter fun c => c.2.1 ≠ u₂).map fun c =>
      (c.1, c.2.1, if c.2.2 = b₂.varAt u₂ then 2 * b₁.varAt u₁ else 2 * c.2.2 + 1)

/-- **The η-blocks of `A` between `u` and `u'`**: for each leaf route `π` of `A`, a block with an
entry at `u·π` and an entry at `u'·π`, of signs `σ π` and `τ π`, and one variable. -/
def etaBlocks (A : Formula) (u u' : SequentVertex) (σ τ : List Branch → Bool) : List Block :=
  A.leafRoutes.map fun π => [(σ π, (u.1, u.2 ++ π), 0), (τ π, (u'.1, u'.2 ++ π), 0)]

/-- **The laws of static fusion**, bundled: F0 and F0′, `BlocksPresEquiv` an equivalence,
uniqueness and existence, and F1–F7. `fusionLaws` proves them all, with no hypothesis. -/
structure FusionLaws : Prop where
  /-- (F0) **The bridge**: presentation-equivalent block lists present one net. -/
  bridge : ∀ bs bs' : List Block, BlocksPresEquiv bs bs' →
    (blockNet bs).PresentationEquivalent (blockNet bs')
  /-- (F0′) **The decoding**: block lists presenting one net are presentation-equivalent. -/
  decode : ∀ bs bs' : List Block, (blockNet bs).PresentationEquivalent (blockNet bs') →
    BlocksPresEquiv bs bs'
  presEquiv_refl : ∀ bs : List Block, BlocksPresEquiv bs bs
  presEquiv_symm : ∀ bs bs' : List Block, BlocksPresEquiv bs bs' → BlocksPresEquiv bs' bs
  presEquiv_trans : ∀ bs bs' bs'' : List Block, BlocksPresEquiv bs bs' → BlocksPresEquiv bs' bs'' →
    BlocksPresEquiv bs bs''
  /-- **Uniqueness** up to presentation. -/
  unique : ∀ (W : List Wire) (bs out out' : List Block), IsFusion W bs out → IsFusion W bs out' →
    BlocksPresEquiv out out'
  /-- **Existence**, along any wires. -/
  exists_fusion : ∀ (W : List Wire) (bs : List Block), ∃ out, IsFusion W bs out
  /-- (F1) **Input permutation.** -/
  perm : ∀ (W : List Wire) (bs bs' out : List Block), bs.Perm bs' → IsFusion W bs out →
    IsFusion W bs' out
  /-- (F1′) **Input variants.** -/
  presEquiv : ∀ (W : List Wire) (bs bs' out : List Block), BlocksPresEquiv bs bs' →
    IsFusion W bs out → ∃ out', IsFusion W bs' out' ∧ BlocksPresEquiv out out'
  /-- (F2) **Decomposition**: fusing along `W₁`, then along `W₂`, is fusing along both, when the
  wire ends are distinct. -/
  append : ∀ (W₁ W₂ : List Wire) (bs mid out : List Block), EndsNodup (W₁ ++ W₂) →
    IsFusion W₁ bs mid → IsFusion W₂ mid out → IsFusion (W₁ ++ W₂) bs out
  /-- (F3) **Naturality**: a relocation injective on the addresses of the blocks and the wire
  ends moves the fusion. -/
  natural : ∀ (W : List Wire) (bs out : List Block) (f : SequentVertex → SequentVertex),
    (∀ u v, (BlocksHold bs u ∨ AtEnd W u) → (BlocksHold bs v ∨ AtEnd W v) → f u = f v → u = v) →
    IsFusion W bs out →
    IsFusion (W.map (Prod.map f f)) (bs.map (Block.move f)) (out.map (Block.move f))
  /-- (F4) **Inert blocks**: blocks with no entry at a wire end are their own components. -/
  inert : ∀ (W : List Wire) (bs out Z : List Block), (∀ b ∈ Z, ∀ c ∈ b, ¬ AtEnd W c.2.1) →
    IsFusion W bs out → IsFusion W (bs ++ Z) (out ++ Z)
  /-- (F5) **The atomic case**: one wire between two blocks, each holding its end once and the
  other end not at all. -/
  atomic : ∀ (u₁ u₂ : SequentVertex) (b₁ b₂ : Block),
    b₁.countP (fun c => c.2.1 = u₁) = 1 → (∀ c ∈ b₂, c.2.1 ≠ u₁) →
    b₂.countP (fun c => c.2.1 = u₂) = 1 → (∀ c ∈ b₁, c.2.1 ≠ u₂) →
    IsFusion [(u₁, u₂)] [b₁, b₂] [blockMerge u₁ u₂ b₁ b₂]
  /-- (F6) **Units**: when `bs` holds each leaf `w·π` of `A` once, with the sign `τ π`, and no
  `u·π`, every fusion along the cut wires with the η-blocks between `u` and `u'` is `bs` with
  each `w·π` moved to `u'·π`, up to presentation. -/
  units : ∀ (A : Formula) (w u u' : SequentVertex) (σ τ : List Branch → Bool) (bs : List Block)
      (g : SequentVertex → SequentVertex) (out : List Block),
    w.1 ≠ u.1 → w.1 ≠ u'.1 → u.1 ≠ u'.1 →
    (∀ π ∈ A.leafRoutes, bs.flatten.countP (fun c => c.2.1 = (w.1, w.2 ++ π)) = 1) →
    (∀ π ∈ A.leafRoutes, ∀ c ∈ bs.flatten, c.2.1 = (w.1, w.2 ++ π) → c.1 = τ π) →
    (∀ π ∈ A.leafRoutes, ¬ BlocksHold bs (u.1, u.2 ++ π)) →
    (∀ π ∈ A.leafRoutes, g (w.1, w.2 ++ π) = (u'.1, u'.2 ++ π)) →
    (∀ c ∈ bs.flatten, (∀ π ∈ A.leafRoutes, c.2.1 ≠ (w.1, w.2 ++ π)) → g c.2.1 = c.2.1) →
    IsFusion (cutWires A w u) (bs ++ etaBlocks A u u' σ τ) out →
    BlocksPresEquiv out (bs.map (Block.move g))
  /-- (F7) **Bound ends**: renaming the wire ends, injectively and as the identity on the other
  addresses of the blocks, does not change the fusion. -/
  bound : ∀ (W : List Wire) (bs out : List Block) (f : SequentVertex → SequentVertex),
    (∀ u v, (BlocksHold bs u ∨ AtEnd W u) → (BlocksHold bs v ∨ AtEnd W v) → f u = f v → u = v) →
    (∀ u, BlocksHold bs u → ¬ AtEnd W u → f u = u) →
    (IsFusion W bs out ↔ IsFusion (W.map (Prod.map f f)) (bs.map (Block.move f)) out)

end Laws

/-! ## Generic lemmas: relations, lists and counts -/

namespace StaticFusion

section Relations

variable {α β : Type}

/-- **The equivalence generated by a relation, along a map** sending each step into the target
equivalence. -/
theorem eqvGen_lift {r : α → α → Prop} {s : β → β → Prop} (g : α → β)
    (h : ∀ a b, r a b → EqvGen' s (g a) (g b)) {a b : α} (hab : EqvGen' r a b) :
    EqvGen' s (g a) (g b) := by
  induction hab with
  | rel hr => exact h _ _ hr
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- `eqvGen_lift`, with the hypothesis first, for elaboration. -/
theorem eqvGen_lift_of {r : α → α → Prop} {s : β → β → Prop} {a b : α} (hab : EqvGen' r a b)
    (g : α → β) (h : ∀ a b, r a b → EqvGen' s (g a) (g b)) : EqvGen' s (g a) (g b) :=
  eqvGen_lift g h hab

theorem eqvGen_mono {r s : α → α → Prop} (h : ∀ a b, r a b → s a b) {a b : α}
    (hab : EqvGen' r a b) : EqvGen' s a b :=
  eqvGen_lift id (fun a b hr => .rel (h a b hr)) hab

theorem eqvGen_congr {r s : α → α → Prop} (h : ∀ a b, r a b ↔ s a b) {a b : α} :
    EqvGen' r a b ↔ EqvGen' s a b :=
  ⟨eqvGen_mono fun a b => (h a b).1, eqvGen_mono fun a b => (h a b).2⟩

/-- **A map constant on each step is constant on the generated equivalence.** -/
theorem eqvGen_eq_of {r : α → α → Prop} (g : α → β) (h : ∀ a b, r a b → g a = g b) {a b : α}
    (hab : EqvGen' r a b) : g a = g b := by
  induction hab with
  | rel hr => exact h _ _ hr
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **A predicate holding at both ends of each step** holds at both ends of the generated
equivalence or at neither. -/
theorem eqvGen_iff_of {r : α → α → Prop} (P : α → Prop) (h : ∀ a b, r a b → P a ∧ P b) {a b : α}
    (hab : EqvGen' r a b) : P a ↔ P b := by
  induction hab with
  | rel hr => exact ⟨fun _ => (h _ _ hr).2, fun _ => (h _ _ hr).1⟩
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Off the steps' ends, the generated equivalence is equality.** -/
theorem eqvGen_eq_or {r : α → α → Prop} (P : α → Prop) (h : ∀ a b, r a b → P a ∧ P b) {a b : α}
    (hab : EqvGen' r a b) : a = b ∨ (P a ∧ P b) := by
  induction hab with
  | rel hr => exact .inr (h _ _ hr)
  | refl => exact .inl rfl
  | symm _ ih =>
      rcases ih with rfl | ⟨h₁, h₂⟩
      · exact .inl rfl
      · exact .inr ⟨h₂, h₁⟩
  | trans _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨h₁, h₂⟩ <;> rcases ih₂ with rfl | ⟨h₃, h₄⟩
      · exact .inl rfl
      · exact .inr ⟨h₃, h₄⟩
      · exact .inr ⟨h₁, h₂⟩
      · exact .inr ⟨h₁, h₄⟩

/-- **A canonical class map**: when each step is constant under `κ` and each point of `P` is
related to its image, the generated equivalence on `P` is the kernel of `κ`. -/
theorem eqvGen_iff_eq_of {r : α → α → Prop} (P : α → Prop) (κ : α → α)
    (hstep : ∀ a b, r a b → κ a = κ b) (hrep : ∀ a, P a → EqvGen' r a (κ a)) {a b : α}
    (ha : P a) (hb : P b) : EqvGen' r a b ↔ κ a = κ b :=
  ⟨eqvGen_eq_of κ hstep, fun h => (hrep a ha).trans (h ▸ (hrep b hb).symm)⟩

theorem choose_congr_of_eq {p q : α → Prop} (h : p = q) (hp : ∃ x, p x) (hq : ∃ x, q x) :
    Classical.choose hp = Classical.choose hq := by
  subst h
  rfl

/-- **A representative of a class**, chosen from the class itself: two points have one
representative exactly when they are related (`eqvRep_eq_iff`). -/
noncomputable def eqvRep (r : α → α → Prop) (a : α) : α :=
  Classical.choose (⟨a, .refl a⟩ : ∃ c, EqvGen' r a c)

theorem eqvRep_spec (r : α → α → Prop) (a : α) : EqvGen' r a (eqvRep r a) :=
  Classical.choose_spec (⟨a, .refl a⟩ : ∃ c, EqvGen' r a c)

theorem eqvRep_eq_iff (r : α → α → Prop) (a c : α) : eqvRep r a = eqvRep r c ↔ EqvGen' r a c := by
  constructor
  · intro h
    exact (eqvRep_spec r a).trans (h ▸ (eqvRep_spec r c).symm)
  · intro h
    exact choose_congr_of_eq
      (funext fun x => propext ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩) _ _

end Relations

section Index

/-- **The classes of an equivalence on `{0, …, n − 1}` are indexed onto `{0, …, m − 1}`**, by
induction on `n`: a new point joins the class of an earlier one, or opens a new index. -/
theorem exists_index_of_equivalence (R : Nat → Nat → Prop) : ∀ n : Nat,
    (∀ a < n, R a a) → (∀ a < n, ∀ b < n, R a b → R b a) →
    (∀ a < n, ∀ b < n, ∀ c < n, R a b → R b c → R a c) →
    ∃ (f : Nat → Nat) (m : Nat), (∀ k < n, f k < m) ∧ (∀ i < m, ∃ k < n, f k = i) ∧
      (∀ k < n, ∀ k' < n, (f k = f k' ↔ R k k'))
  | 0, _, _, _ => ⟨id, 0, fun _ hk => absurd hk (Nat.not_lt_zero _),
      fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | n + 1, hr, hs, ht => by
      classical
      obtain ⟨f, m, h₁, h₂, h₃⟩ := exists_index_of_equivalence R n
        (fun a ha => hr a (by omega)) (fun a ha b hb => hs a (by omega) b (by omega))
        (fun a ha b hb c hc => ht a (by omega) b (by omega) c (by omega))
      by_cases hex : ∃ k₀ < n, R k₀ n
      · obtain ⟨k₀, hk₀, hR⟩ := hex
        have hR' : R n k₀ := hs k₀ (by omega) n (by omega) hR
        refine ⟨fun j => if j = n then f k₀ else f j, m, ?_, ?_, ?_⟩
        · intro k hk
          by_cases hkn : k = n
          · simp only [hkn, ite_true]
            exact h₁ k₀ hk₀
          · simp only [hkn, ite_false]
            exact h₁ k (by omega)
        · intro i hi
          obtain ⟨k, hk, rfl⟩ := h₂ i hi
          exact ⟨k, by omega, by simp [show k ≠ n by omega]⟩
        · intro k hk k' hk'
          by_cases hkn : k = n <;> by_cases hk'n : k' = n
          · subst hkn hk'n
            simp only [ite_true, true_iff]
            exact hr _ (by omega)
          · subst hkn
            simp only [ite_true, hk'n, ite_false]
            rw [h₃ k₀ hk₀ k' (by omega)]
            exact ⟨fun h => ht k (by omega) k₀ (by omega) k' (by omega) hR' h,
              fun h => ht k₀ (by omega) k (by omega) k' (by omega) hR h⟩
          · subst hk'n
            simp only [hkn, ite_false, ite_true]
            rw [h₃ k (by omega) k₀ hk₀]
            exact ⟨fun h => ht k (by omega) k₀ (by omega) k' (by omega) h hR,
              fun h => ht k (by omega) k' (by omega) k₀ (by omega) h hR'⟩
          · simp only [hkn, hk'n, ite_false]
            exact h₃ k (by omega) k' (by omega)
      · have hnot : ∀ k < n, ¬ R k n := fun k hk h => hex ⟨k, hk, h⟩
        refine ⟨fun j => if j = n then m else f j, m + 1, ?_, ?_, ?_⟩
        · intro k hk
          by_cases hkn : k = n
          · simp [hkn]
          · simp only [hkn, ite_false]
            exact Nat.lt_succ_of_lt (h₁ k (by omega))
        · intro i hi
          by_cases him : i = m
          · exact ⟨n, by omega, by simp [him]⟩
          · obtain ⟨k, hk, rfl⟩ := h₂ i (by omega)
            exact ⟨k, by omega, by simp [show k ≠ n by omega]⟩
        · intro k hk k' hk'
          by_cases hkn : k = n <;> by_cases hk'n : k' = n
          · subst hkn hk'n
            simp only [ite_true, true_iff]
            exact hr _ (by omega)
          · subst hkn
            simp only [ite_true, hk'n, ite_false]
            have := h₁ k' (by omega)
            exact ⟨fun h => absurd h (by omega),
              fun h => absurd (hs k (by omega) k' (by omega) h) (hnot k' (by omega))⟩
          · subst hk'n
            simp only [hkn, ite_false, ite_true]
            have := h₁ k (by omega)
            exact ⟨fun h => absurd h (by omega), fun h => absurd h (hnot k (by omega))⟩
          · simp only [hkn, hk'n, ite_false]
            exact h₃ k (by omega) k' (by omega)

/-- **`n * z + k` determines `z` and `k < n`.** -/
theorem mul_add_inj {n z z' k k' : Nat} (hk : k < n) (hk' : k' < n)
    (h : n * z + k = n * z' + k') : z = z' ∧ k = k' := by
  have hn : 0 < n := by omega
  have hd := congrArg (· / n) h
  have hm := congrArg (· % n) h
  simp only [Nat.mul_add_div hn, Nat.div_eq_of_lt hk, Nat.div_eq_of_lt hk', Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at hd hm
  exact ⟨hd, hm⟩

end Index

section Lists

variable {α β : Type}

theorem perm_flatMap_congr {l : List α} {F G : α → List β} (h : ∀ a ∈ l, (F a).Perm (G a)) :
    (l.flatMap F).Perm (l.flatMap G) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
      simp only [List.flatMap_cons]
      exact (h a List.mem_cons_self).append (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem perm_flatMap_append (l : List α) (F G : α → List β) :
    (l.flatMap fun a => F a ++ G a).Perm (l.flatMap F ++ l.flatMap G) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
      simp only [List.flatMap_cons, List.append_assoc]
      exact List.Perm.append_left (F a) ((List.Perm.append_left (G a) ih).trans
        (List.perm_append_comm_assoc _ _ _))

theorem flatMap_nil_fun (l : List α) : (l.flatMap fun _ => ([] : List β)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.nil_append, ih]

/-- **Collecting by the value of `g`**, over a list of distinct values. -/
theorem flatMap_ite_eq {J : List Nat} (hJ : J.Nodup) (x : Nat) (A : List β) :
    (J.flatMap fun j => if x = j then A else []) = if x ∈ J then A else [] := by
  induction J with
  | nil => simp
  | cons j J ih =>
      rw [List.nodup_cons] at hJ
      simp only [List.flatMap_cons, ih hJ.2, List.mem_cons]
      by_cases hxj : x = j
      · subst hxj
        simp [hJ.1]
      · simp [hxj]

/-- **Grouping a flattening by the value of `g`**: over distinct values `J`, the groups of
`L` with value `j`, in the order of `J`, reorder the members of `L` whose value is in `J`. -/
theorem perm_flatMap_group (L : List Nat) (g : Nat → Nat) {J : List Nat} (hJ : J.Nodup)
    (G : Nat → List β) :
    (J.flatMap fun j => (L.filter fun k => g k == j).flatMap G).Perm
      ((L.filter fun k => decide (g k ∈ J)).flatMap G) := by
  induction L with
  | nil => simp only [List.filter_nil, List.flatMap_nil, flatMap_nil_fun]; exact .nil
  | cons k₀ L ih =>
      have e : ∀ j, ((k₀ :: L).filter fun k => g k == j).flatMap G =
          (if g k₀ = j then G k₀ else []) ++ (L.filter fun k => g k == j).flatMap G := by
        intro j
        by_cases h : g k₀ = j
        · simp [h]
        · simp [h]
      rw [show (J.flatMap fun j => ((k₀ :: L).filter fun k => g k == j).flatMap G) =
          J.flatMap fun j => (if g k₀ = j then G k₀ else []) ++
            (L.filter fun k => g k == j).flatMap G from CellNets.flatMap_congr_mem fun j _ => e j]
      refine (perm_flatMap_append _ _ _).trans ?_
      rw [flatMap_ite_eq hJ]
      by_cases hk : g k₀ ∈ J
      · simp only [hk, ite_true, List.filter_cons, decide_true, List.flatMap_cons]
        exact List.Perm.append_left _ ih
      · simp only [hk, ite_false, List.filter_cons, decide_false, List.nil_append]
        exact ih

/-- **A filter of the range keeping exactly one index.** -/
theorem filter_range_eq_singleton {x : Nat} (p : Nat → Bool) : ∀ {N : Nat}, x < N →
    (∀ t < N, (p t = true ↔ t = x)) → (List.range N).filter p = [x]
  | 0, hx, _ => absurd hx (Nat.not_lt_zero _)
  | N + 1, hx, hp => by
      rw [List.range_succ, List.filter_append]
      by_cases hxN : x < N
      · rw [filter_range_eq_singleton p hxN fun t ht => hp t (by omega)]
        have : p N = false := by
          rw [← Bool.not_eq_true, hp N (by omega)]
          omega
        simp [this]
      · have hxN' : x = N := by omega
        subst hxN'
        rw [List.filter_eq_nil_iff.2 fun t ht => by
          rw [hp t (by have := List.mem_range.1 ht; omega)]
          have := List.mem_range.1 ht
          omega]
        have : p x = true := (hp x (by omega)).2 rfl
        simp [this]

theorem nodup_map_of_injOn {f : α → β} {l : List α} (hl : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact hl.imp_of_mem fun ha hb hne he => hne (h _ ha _ hb he)

/-- **An index map bijective from `{0, …, n − 1}` onto `{0, …, m − 1}`** reorders the range. -/
theorem perm_range_of_bij {n m : Nat} (τ : Nat → Nat) (hlt : ∀ i < n, τ i < m)
    (hinj : ∀ i < n, ∀ j < n, τ i = τ j → i = j) (hsurj : ∀ j < m, ∃ i < n, τ i = j) :
    ((List.range n).map τ).Perm (List.range m) := by
  refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).2 fun x => ?_
  · exact nodup_map_of_injOn List.nodup_range fun a ha b hb h =>
      hinj a (List.mem_range.1 ha) b (List.mem_range.1 hb) h
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hlt i hi
    · intro hx
      exact hsurj x hx

theorem getD_eq_getElem_of_lt {l : List (List α)} {k : Nat} (h : k < l.length) :
    l.getD k [] = l[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_eq_nil_of_le {l : List (List α)} {k : Nat} (h : l.length ≤ k) : l.getD k [] = [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h, Option.getD_none]

theorem lt_of_mem_getD {l : List (List α)} {k : Nat} {x : α} (h : x ∈ l.getD k []) :
    k < l.length := by
  refine Classical.byContradiction fun hk => ?_
  rw [getD_eq_nil_of_le (by omega)] at h
  exact List.not_mem_nil h

theorem getD_mem {l : List (List α)} {k : Nat} (h : k < l.length) : l.getD k [] ∈ l := by
  rw [getD_eq_getElem_of_lt h]
  exact List.getElem_mem h

theorem getD_append_left {l l' : List (List α)} {k : Nat} (h : k < l.length) :
    (l ++ l').getD k [] = l.getD k [] := by
  rw [getD_eq_getElem_of_lt h, getD_eq_getElem_of_lt (by simp; omega),
    List.getElem_append_left h]

theorem getD_append_right {l l' : List (List α)} {k : Nat} (h : l.length ≤ k) :
    (l ++ l').getD k [] = l'.getD (k - l.length) [] := by
  by_cases hk : k < l.length + l'.length
  · rw [getD_eq_getElem_of_lt (by simp; omega), getD_eq_getElem_of_lt (by omega),
      List.getElem_append_right h]
  · rw [getD_eq_nil_of_le (by simp; omega), getD_eq_nil_of_le (by omega)]

theorem getD_map_list {l : List (List α)} (F : List α → List β) (hF : F [] = []) (k : Nat) :
    (l.map F).getD k [] = F (l.getD k []) := by
  by_cases hk : k < l.length
  · rw [getD_eq_getElem_of_lt (by simpa using hk), getD_eq_getElem_of_lt hk, List.getElem_map]
  · rw [getD_eq_nil_of_le (by simp; omega), getD_eq_nil_of_le (by omega), hF]

theorem map_getD_range (l : List (List α)) :
    (List.range l.length).map (fun j => l.getD j []) = l := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_range]
  exact getD_eq_getElem_of_lt h₂

end Lists

section Counts

variable {α : Type}

/-- **Two members satisfying `p`, distinct as values, count twice.** -/
theorem two_le_countP [BEq α] [LawfulBEq α] {p : α → Bool} {l : List α} {x y : α} (hx : x ∈ l)
    (hy : y ∈ l) (hxy : x ≠ y) (hpx : p x) (hpy : p y) : 2 ≤ l.countP p := by
  have hp := List.perm_cons_erase hx
  have hy' : y ∈ l.erase x := (List.mem_erase_of_ne (Ne.symm hxy)).2 hy
  have h₁ : 0 < (l.erase x).countP p := List.countP_pos_iff.2 ⟨y, hy', hpy⟩
  rw [hp.countP_eq, List.countP_cons, ite_eq_left hpx]
  omega

theorem eq_of_countP_le_one [BEq α] [LawfulBEq α] {p : α → Bool} {l : List α}
    (h : l.countP p ≤ 1) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hpx : p x) (hpy : p y) : x = y := by
  refine Classical.byContradiction fun hxy => ?_
  have := two_le_countP hx hy hxy hpx hpy
  omega

/-- **Counted once in the flattening**: the members satisfying `p` are one entry of one list. -/
theorem flatten_countP_eq_one_unique [BEq α] [LawfulBEq α] {p : α → Bool} :
    ∀ {bs : List (List α)}, bs.flatten.countP p = 1 → ∀ {k k' : Nat} {c c' : α},
      c ∈ bs.getD k [] → p c → c' ∈ bs.getD k' [] → p c' → k = k' ∧ c = c'
  | [], _, k, _, _, _, hc, _, _, _ => by simp at hc
  | b :: bs, h, k, k', c, c', hc, hpc, hc', hpc' => by
      rw [List.flatten_cons, List.countP_append] at h
      match k, k', hc, hc' with
      | 0, 0, hc, hc' =>
          exact ⟨rfl, eq_of_countP_le_one (l := b) (by omega) (by simpa using hc)
            (by simpa using hc') hpc hpc'⟩
      | 0, k' + 1, hc, hc' =>
          have h₁ : 0 < b.countP p := List.countP_pos_iff.2 ⟨c, by simpa using hc, hpc⟩
          have h₂ : 0 < bs.flatten.countP p := List.countP_pos_iff.2
            ⟨c', List.mem_flatten.2 ⟨_, getD_mem (lt_of_mem_getD (by simpa using hc')),
              by simpa using hc'⟩, hpc'⟩
          omega
      | k + 1, 0, hc, hc' =>
          have h₁ : 0 < b.countP p := List.countP_pos_iff.2 ⟨c', by simpa using hc', hpc'⟩
          have h₂ : 0 < bs.flatten.countP p := List.countP_pos_iff.2
            ⟨c, List.mem_flatten.2 ⟨_, getD_mem (lt_of_mem_getD (by simpa using hc)),
              by simpa using hc⟩, hpc⟩
          omega
      | k + 1, k' + 1, hc, hc' =>
          have h₂ : 0 < bs.flatten.countP p := List.countP_pos_iff.2
            ⟨c, List.mem_flatten.2 ⟨_, getD_mem (lt_of_mem_getD (by simpa using hc)),
              by simpa using hc⟩, hpc⟩
          have := flatten_countP_eq_one_unique (bs := bs) (by omega) (k := k) (k' := k')
            (by simpa using hc) hpc (by simpa using hc') hpc'
          exact ⟨by rw [this.1], this.2⟩

/-- **Counted once in the flattening**: some list holds a member satisfying `p`. -/
theorem flatten_countP_eq_one_exists {p : α → Bool} {bs : List (List α)}
    (h : bs.flatten.countP p = 1) : ∃ k < bs.length, ∃ c ∈ bs.getD k [], p c := by
  obtain ⟨c, hc, hpc⟩ := List.countP_pos_iff.1 (show 0 < bs.flatten.countP p by omega)
  obtain ⟨b, hb, hcb⟩ := List.mem_flatten.1 hc
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  exact ⟨k, hk, c, by rwa [getD_eq_getElem_of_lt hk], hpc⟩

/-- **A filter has no duplicate** when each kept member's key is counted at most once. -/
theorem nodup_filter_of_countP_key [BEq α] [LawfulBEq α] {β : Type} [DecidableEq β]
    {l : List α} {q : α → Bool} (key : α → β)
    (h : ∀ x ∈ l, q x → l.countP (fun y => key y = key x) ≤ 1) : (l.filter q).Nodup := by
  rw [List.nodup_iff_count]
  intro a
  by_cases ha : a ∈ l.filter q
  · obtain ⟨hal, hqa⟩ := List.mem_filter.1 ha
    calc (l.filter q).count a ≤ l.count a := (List.filter_sublist).count_le a
      _ = l.countP (fun x => x == a) := List.count_eq_countP
      _ ≤ l.countP (fun y => key y = key a) := List.countP_mono_left fun x _ hx => by
          rw [beq_iff_eq] at hx
          simp [hx]
      _ ≤ 1 := h a hal hqa
  · rw [List.count_eq_zero.2 ha]
    omega

end Counts

end StaticFusion

open StaticFusion

/-! ## Blocks and their stars: F0 and F0′ -/

section Presentation

namespace StaticFusion

/-- **The site ray of a block entry.** -/
def blockEntryRay (c : Bool × SequentVertex × Nat) : Term signature :=
  siteRay c.1 (.address c.2.1) (.var c.2.2)

theorem netBlockStar_eq (b : Block) : netBlockStar b = listStar (b.map blockEntryRay) := rfl

theorem blockEntryRay_injective {c c' : Bool × SequentVertex × Nat}
    (h : blockEntryRay c = blockEntryRay c') : c = c' := by
  obtain ⟨s, u, z⟩ := c
  obtain ⟨s', u', z'⟩ := c'
  obtain ⟨h₁, h₂, h₃⟩ := siteRay_inj h
  cases h₂
  cases h₃
  cases h₁
  rfl

open Classical in
/-- **The entry of a site ray**, a left inverse of `blockEntryRay`. -/
noncomputable def blockEntryDecode (t : Term signature) : Bool × SequentVertex × Nat :=
  if h : ∃ c, blockEntryRay c = t then h.choose else (true, (0, []), 0)

theorem blockEntryDecode_ray (c : Bool × SequentVertex × Nat) :
    blockEntryDecode (blockEntryRay c) = c := by
  have h : ∃ c', blockEntryRay c' = blockEntryRay c := ⟨c, rfl⟩
  unfold blockEntryDecode
  rw [dite_eq_left h]
  exact blockEntryRay_injective h.choose_spec

theorem map_blockEntryDecode (b : Block) : (b.map blockEntryRay).map blockEntryDecode = b := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id b]
  exact List.map_congr_left fun c _ => blockEntryDecode_ray c

/-- **Variant blocks have variant stars**: the renaming, then the reordering of the entries. -/
theorem blockVariant_variantMap {b b' : Block} (h : BlockVariant b b') :
    Nonempty ((netBlockStar b).VariantMap (netBlockStar b')) := by
  obtain ⟨φ, hp⟩ := h
  rw [netBlockStar_eq, netBlockStar_eq]
  let l := b.map blockEntryRay
  have hperm : (List.ofFn (renameRawStar φ (listStar l)).2).Perm
      (List.ofFn (listStar (b'.map blockEntryRay)).2) := by
    have e₁ : List.ofFn (renameRawStar φ (listStar l)).2 = l.map (Term.rename φ.forward) := by
      change List.ofFn (fun i => Term.rename φ.forward ((listStar l).2 i)) = _
      conv => rhs; rw [← List.ofFn_getElem (xs := l)]
      rw [List.map_ofFn]
      rfl
    have e₂ : l.map (Term.rename φ.forward) =
        (b.map fun c => (c.1, c.2.1, φ.forward c.2.2)).map blockEntryRay := by
      simp only [l, List.map_map]
      rfl
    have e₃ : List.ofFn (listStar (b'.map blockEntryRay)).2 = b'.map blockEntryRay :=
      List.ofFn_getElem
    rw [e₁, e₂, e₃]
    exact hp.map blockEntryRay
  obtain ⟨g⟩ := RawStar.nonempty_variantMap_of_perm hperm
  exact ⟨(RawStar.VariantMap.rename φ (listStar l)).trans g⟩

/-- **A variant map of list stars**: the second list reorders the first, renamed. -/
theorem perm_of_variantMap_listStar {l l' : List (Term signature)}
    (f : (listStar l).VariantMap (listStar l')) :
    l'.Perm (l.map (Term.rename f.permutation.forward)) := by
  have key : (List.ofFn ((listStar l').2 ∘ f.rays.forward)).Perm (List.ofFn (listStar l').2) :=
    List.ofFn_comp_perm f.rays _
  have e : List.ofFn ((listStar l').2 ∘ f.rays.forward) =
      l.map (Term.rename f.permutation.forward) := by
    apply List.ext_getElem (by simp [listStar])
    intro i h₁ h₂
    simp only [List.getElem_ofFn, Function.comp_apply, List.getElem_map]
    exact (f.maps ⟨i, by simpa [listStar] using h₁⟩).symm
  have e' : List.ofFn (listStar l').2 = l' := List.ofFn_getElem
  rw [e, e'] at key
  exact key.symm

/-- **Variant stars of blocks are variant blocks**: a site ray records its entry. -/
theorem blockVariant_of_variantMap {b b' : Block}
    (f : (netBlockStar b).VariantMap (netBlockStar b')) : BlockVariant b b' := by
  rw [netBlockStar_eq, netBlockStar_eq] at f
  refine ⟨f.permutation, ?_⟩
  have hb := perm_of_variantMap_listStar f
  have hr : (b.map blockEntryRay).map (Term.rename f.permutation.forward) =
      (b.map fun c => (c.1, c.2.1, f.permutation.forward c.2.2)).map blockEntryRay := by
    simp only [List.map_map]
    rfl
  rw [hr] at hb
  have := hb.map blockEntryDecode
  rw [map_blockEntryDecode, map_blockEntryDecode] at this
  exact this.symm

theorem blockVariant_refl (b : Block) : BlockVariant b b :=
  ⟨VariablePermutation.identity, by
    rw [show (b.map fun c => (c.1, c.2.1, VariablePermutation.identity.forward c.2.2)) = b from by
      conv => rhs; rw [← List.map_id b]
      rfl]⟩

theorem blocksVariant_of_getElem : ∀ {bs bs' : List Block}, bs.length = bs'.length →
    (∀ i (h₁ : i < bs.length) (h₂ : i < bs'.length), BlockVariant bs[i] bs'[i]) →
    BlocksVariant bs bs'
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hl, h =>
      .cons (h 0 (by simp) (by simp)) (blocksVariant_of_getElem (by simpa using hl)
        fun i h₁ h₂ => h (i + 1) (by simpa using h₁) (by simpa using h₂))
  | [], _ :: _, hl, _ => absurd hl (by simp)
  | _ :: _, [], hl, _ => absurd hl (by simp)

theorem blocksVariant_length_eq {bs bs' : List Block} (h : BlocksVariant bs bs') :
    bs.length = bs'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem blocksVariant_getD {bs bs' : List Block} (h : BlocksVariant bs bs') (k : Nat) :
    BlockVariant (bs.getD k []) (bs'.getD k []) := by
  induction h generalizing k with
  | nil => exact blockVariant_refl []
  | cons hb _ ih =>
      cases k with
      | zero => simpa using hb
      | succ k => simpa using ih k

/-- **Variant blocks, position by position, give presentation-equivalent nets.** -/
theorem blocksVariant_presentationEquivalent {bs bs'' : List Block} (h : BlocksVariant bs bs'') :
    (blockNet bs).PresentationEquivalent (blockNet bs'') := by
  induction h with
  | nil => exact ⟨.refl _⟩
  | @cons b b'' bs bs'' hb _ ih =>
      obtain ⟨f⟩ := blockVariant_variantMap hb
      obtain ⟨e⟩ := ih
      exact ⟨(RawConstellation.ofListAppend [netBlockStar b] (bs.map netBlockStar)).trans
        (((ofListSingle f).disjointUnion e).trans
          (RawConstellation.ofListAppend [netBlockStar b''] (bs''.map netBlockStar)).symm)⟩

end StaticFusion

/-- **(F0) The bridge**: presentation-equivalent block lists present one net. -/
theorem BlocksPresEquiv.presentationEquivalent {bs bs' : List Block} (h : BlocksPresEquiv bs bs') :
    (blockNet bs).PresentationEquivalent (blockNet bs') := by
  obtain ⟨bs'', hp, hv⟩ := h
  obtain ⟨e₁⟩ := blocksVariant_presentationEquivalent hv
  obtain ⟨e₂⟩ := RawConstellation.ofList_perm (hp.map netBlockStar)
  exact ⟨e₁.trans e₂⟩

namespace StaticFusion

/-- The occurrences of a list's constellation are the positions of the list. -/
def blockOccFin {σ : Signature} (L : List (RawStar σ)) :
    IndexBijection (RawConstellation.ofList L).Occurrence (Fin L.length) where
  forward o := ⟨o.val, RawConstellation.ofList_isSome_iff.mp o.property⟩
  backward i := ⟨i.val, RawConstellation.ofList_isSome_iff.mpr i.isLt⟩
  leftInv _ := rfl
  rightInv _ := rfl

end StaticFusion

/-- **(F0′) The decoding**: block lists presenting one net are presentation-equivalent. No
covering hypothesis is needed: a block entry is its site ray's sign, address and variable. -/
theorem BlocksPresEquiv.of_presentationEquivalent {bs bs' : List Block}
    (h : (blockNet bs).PresentationEquivalent (blockNet bs')) : BlocksPresEquiv bs bs' := by
  unfold blockNet at h
  obtain ⟨e⟩ := h
  let L := bs.map netBlockStar
  let L' := bs'.map netBlockStar
  let π : IndexBijection (Fin L.length) (Fin L'.length) :=
    (blockOccFin L).symm.trans (e.occurrence.trans (blockOccFin L'))
  have hL : L.length = bs.length := List.length_map _
  have hL' : L'.length = bs'.length := List.length_map _
  let g : Fin L'.length → Block := fun j => bs'[j.val]'(hL' ▸ j.isLt)
  have hg : List.ofFn g = bs' :=
    List.ext_getElem (by simp [hL']) fun i _ _ => by simp [g]
  refine ⟨List.ofFn (g ∘ π.forward), hg ▸ List.ofFn_comp_perm π g, ?_⟩
  refine blocksVariant_of_getElem (by simp [hL]) fun i h _ => ?_
  rw [List.getElem_ofFn]
  have hi : i < L.length := hL ▸ h
  let o : (RawConstellation.ofList L).Occurrence :=
    ⟨i, RawConstellation.ofList_isSome_iff.mpr hi⟩
  have hj : (e.occurrence.forward o).val < bs'.length :=
    hL' ▸ RawConstellation.ofList_isSome_iff.mp (e.occurrence.forward o).property
  have h₁ : (RawConstellation.ofList L).starAt o = netBlockStar bs[i] := by
    rw [RawConstellation.ofList_starAt]
    simp only [L, List.getElem_map]
    rfl
  have h₂ : (RawConstellation.ofList L').starAt (e.occurrence.forward o) =
      netBlockStar (bs'[(e.occurrence.forward o).val]'hj) := by
    rw [RawConstellation.ofList_starAt]
    simp only [L', List.getElem_map]
  exact blockVariant_of_variantMap
    ((RawStar.VariantMap.ofEq h₁.symm).trans ((e.star o).trans (RawStar.VariantMap.ofEq h₂)))

theorem blocksPresEquiv_refl (bs : List Block) : BlocksPresEquiv bs bs :=
  BlocksPresEquiv.of_presentationEquivalent ⟨.refl _⟩

theorem blocksPresEquiv_symm {bs bs' : List Block} (h : BlocksPresEquiv bs bs') :
    BlocksPresEquiv bs' bs :=
  BlocksPresEquiv.of_presentationEquivalent
    (let ⟨e⟩ := h.presentationEquivalent; ⟨e.symm⟩)

theorem blocksPresEquiv_trans {bs bs' bs'' : List Block} (h : BlocksPresEquiv bs bs')
    (h' : BlocksPresEquiv bs' bs'') : BlocksPresEquiv bs bs'' :=
  BlocksPresEquiv.of_presentationEquivalent
    (let ⟨e⟩ := h.presentationEquivalent; let ⟨e'⟩ := h'.presentationEquivalent; ⟨e.trans e'⟩)

end Presentation

/-! ## The specification: kept entries, holdings and links -/

section Structure

namespace StaticFusion

/-- **The entries of block `k` that a fusion keeps**: those off the wire ends, each variable
named by `ν` from its global variable. -/
def keptEntries (bs : List Block) (W : List Wire) (ν : Nat × Nat → Nat) (k : Nat) : Block :=
  ((bs.getD k []).filter fun c => !decide (AtEnd W c.2.1)).map fun c => (c.1, c.2.1, ν (k, c.2.2))

theorem compEntries_eq (bs : List Block) (W : List Wire) (f : Nat → Nat) (ν : Nat × Nat → Nat)
    (i : Nat) : compEntries bs W f ν i =
      ((List.range bs.length).filter fun k => f k == i).flatMap (keptEntries bs W ν) := rfl

theorem mem_keptEntries {bs : List Block} {W : List Wire} {ν : Nat × Nat → Nat} {k : Nat}
    {x : Bool × SequentVertex × Nat} :
    x ∈ keptEntries bs W ν k ↔
      ∃ c ∈ bs.getD k [], ¬ AtEnd W c.2.1 ∧ x = (c.1, c.2.1, ν (k, c.2.2)) := by
  unfold keptEntries
  simp only [List.mem_map, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨c, ⟨hc, hn⟩, rfl⟩
    exact ⟨c, hc, hn, rfl⟩
  · rintro ⟨c, hc, hn, rfl⟩
    exact ⟨c, ⟨hc, hn⟩, rfl⟩

theorem mem_compEntries {bs : List Block} {W : List Wire} {f : Nat → Nat} {ν : Nat × Nat → Nat}
    {i : Nat} {x : Bool × SequentVertex × Nat} :
    x ∈ compEntries bs W f ν i ↔ ∃ k < bs.length, f k = i ∧ x ∈ keptEntries bs W ν k := by
  rw [compEntries_eq]
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨k, ⟨hk, hf⟩, hx⟩
    exact ⟨k, hk, hf, hx⟩
  · rintro ⟨k, hk, hf, hx⟩
    exact ⟨k, ⟨hk, hf⟩, hx⟩

/-- **Past the components, there are no entries.** -/
theorem compEntries_eq_nil {bs : List Block} {W : List Wire} {f : Nat → Nat}
    {ν : Nat × Nat → Nat} {i : Nat} (h : ∀ k < bs.length, f k ≠ i) :
    compEntries bs W f ν i = [] := by
  rw [compEntries_eq, List.filter_eq_nil_iff.2, List.flatMap_nil]
  intro k hk
  simpa using h k (List.mem_range.1 hk)

/-- **Block `k` of `bs` holds an entry at `u` with the variable `z`.** -/
def BlockHolds (bs : List Block) (k : Nat) (u : SequentVertex) (z : Nat) : Prop :=
  ∃ s, (s, u, z) ∈ bs.getD k []

theorem BlockHolds.lt {bs : List Block} {k : Nat} {u : SequentVertex} {z : Nat}
    (h : BlockHolds bs k u z) : k < bs.length :=
  let ⟨_, hs⟩ := h
  lt_of_mem_getD hs

theorem blockWireLink_iff {bs : List Block} {W : List Wire} {a c : Nat × Nat} :
    BlockWireLink bs W a c ↔ ∃ w ∈ W, BlockHolds bs a.1 w.1 a.2 ∧ BlockHolds bs c.1 w.2 c.2 := by
  constructor
  · rintro ⟨w, hw, b₁, b₂, h₁, h₂, hb₁, hb₂⟩
    exact ⟨w, hw, ⟨b₁, by rwa [getD_eq_getElem_of_lt h₁]⟩, ⟨b₂, by rwa [getD_eq_getElem_of_lt h₂]⟩⟩
  · rintro ⟨w, hw, ⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩
    have h₁ := lt_of_mem_getD hb₁
    have h₂ := lt_of_mem_getD hb₂
    exact ⟨w, hw, b₁, b₂, h₁, h₂, by rwa [getD_eq_getElem_of_lt h₁] at hb₁,
      by rwa [getD_eq_getElem_of_lt h₂] at hb₂⟩

theorem blockWireLink_lt {bs : List Block} {W : List Wire} {a c : Nat × Nat}
    (h : BlockWireLink bs W a c) : a.1 < bs.length ∧ c.1 < bs.length :=
  let ⟨_, _, _, _, h₁, h₂, _⟩ := h
  ⟨h₁, h₂⟩

/-- **Block joins along a map of block indices** sending each wire link to a wire link. -/
theorem blockJoin_map {bs bs' : List Block} {W W' : List Wire} (σ : Nat → Nat)
    (h : ∀ k k' z z', BlockWireLink bs W (k, z) (k', z') →
      ∃ y y', BlockWireLink bs' W' (σ k, y) (σ k', y'))
    {k k' : Nat} (hb : BlockJoin bs W k k') : BlockJoin bs' W' (σ k) (σ k') := by
  show EqvGen' (fun k k' => ∃ z z', BlockWireLink bs' W' (k, z) (k', z')) (σ k) (σ k')
  exact eqvGen_lift_of hb σ (fun a b ⟨z, z', hl⟩ => .rel (h a b z z' hl))

/-- **Linked global variables along a map** sending each wire link to a wire link. -/
theorem eqv_map {bs bs' : List Block} {W W' : List Wire} (Φ : Nat × Nat → Nat × Nat)
    (h : ∀ a c, BlockWireLink bs W a c → BlockWireLink bs' W' (Φ a) (Φ c)) {a c : Nat × Nat}
    (he : EqvGen' (BlockWireLink bs W) a c) : EqvGen' (BlockWireLink bs' W') (Φ a) (Φ c) :=
  eqvGen_lift_of he Φ fun x y hl => .rel (h x y hl)

theorem eqv_eq_or_lt {bs : List Block} {W : List Wire} {a c : Nat × Nat}
    (h : EqvGen' (BlockWireLink bs W) a c) : a = c ∨ (a.1 < bs.length ∧ c.1 < bs.length) :=
  eqvGen_eq_or (fun x : Nat × Nat => x.1 < bs.length) (fun _ _ hl => blockWireLink_lt hl) h

theorem blockJoin_eq_or_lt {bs : List Block} {W : List Wire} {k k' : Nat}
    (h : BlockJoin bs W k k') : k = k' ∨ (k < bs.length ∧ k' < bs.length) :=
  eqvGen_eq_or (· < bs.length) (fun _ _ ⟨_, _, hl⟩ => blockWireLink_lt hl) h

end StaticFusion

end Structure

/-! ## Uniqueness and existence -/

section UniqueExists

namespace StaticFusion

/-- **Two namings of one component with the same kernel differ by a permutation** on the names
that occur. -/
theorem compEntries_rename {bs : List Block} {W : List Wire} {f f' : Nat → Nat}
    {ν ν' : Nat × Nat → Nat} {i i' : Nat} (hK : ∀ k < bs.length, (f k = i ↔ f' k = i'))
    (hν : ∀ a c, a.1 < bs.length → c.1 < bs.length → f a.1 = i → f c.1 = i →
      (ν a = ν c ↔ ν' a = ν' c)) :
    ∃ φ : VariablePermutation,
      (compEntries bs W f ν i).map (fun c => (c.1, c.2.1, φ.forward c.2.2)) =
        compEntries bs W f' ν' i' := by
  have hK' : ((List.range bs.length).filter fun k => f' k == i') =
      (List.range bs.length).filter fun k => f k == i :=
    List.filter_congr fun k hk => by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact (hK k (List.mem_range.1 hk)).symm
  have hmemK : ∀ k ∈ (List.range bs.length).filter (fun k => f k == i),
      k < bs.length ∧ f k = i := fun k hk => by
    simpa using hk
  obtain ⟨φ, hφ⟩ := VariablePermutation.exists_extending
    (((List.range bs.length).filter fun k => f k == i).flatMap fun k =>
      ((bs.getD k []).filter fun c => !decide (AtEnd W c.2.1)).map fun c =>
        (ν (k, c.2.2), ν' (k, c.2.2))) (by
    intro p hp q hq
    obtain ⟨k, hk, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨k', hk', hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨c', -, rfl⟩ := List.mem_map.1 hq
    exact hν (k, c.2.2) (k', c'.2.2) (hmemK k hk).1 (hmemK k' hk').1 (hmemK k hk).2
      (hmemK k' hk').2)
  refine ⟨φ, ?_⟩
  rw [compEntries_eq, compEntries_eq, hK', List.map_flatMap]
  refine CellNets.flatMap_congr_mem fun k hk => ?_
  unfold keptEntries
  rw [List.map_map]
  refine List.map_congr_left fun c hc => ?_
  simp only [Function.comp_apply]
  rw [hφ (ν (k, c.2.2), ν' (k, c.2.2)) (List.mem_flatMap.2 ⟨k, hk, List.mem_map.2 ⟨c, hc, rfl⟩⟩)]

end StaticFusion

/-- **Uniqueness** of fusion up to presentation. -/
theorem IsFusion.unique {W : List Wire} {bs out out' : List Block} (h : IsFusion W bs out)
    (h' : IsFusion W bs out') : BlocksPresEquiv out out' := by
  obtain ⟨f, ν, hf₁, hf₂, hf₃, hf₄, hf₅⟩ := h
  obtain ⟨f', ν', hg₁, hg₂, hg₃, hg₄, hg₅⟩ := h'
  have hpick : ∀ i, ∃ k, i < out.length → k < bs.length ∧ f k = i := fun i =>
    if hi : i < out.length then
      let ⟨k, hk, hfk⟩ := hf₂ i hi
      ⟨k, fun _ => ⟨hk, hfk⟩⟩
    else ⟨0, fun h => absurd h hi⟩
  obtain ⟨pick, hpick⟩ := Classical.axiomOfChoice hpick
  have hτf : ∀ k < bs.length, f' (pick (f k)) = f' k := by
    intro k hk
    obtain ⟨hp, hpf⟩ := hpick (f k) (hf₁ k hk)
    exact (hg₃ _ hp k hk).2 ((hf₃ _ hp k hk).1 hpf)
  have hcomp : ∀ k < bs.length, ∀ i < out.length, (f k = i ↔ f' k = f' (pick i)) := by
    intro k hk i hi
    obtain ⟨hp, hpf⟩ := hpick i hi
    constructor
    · rintro rfl
      exact (hτf k hk).symm
    · intro he
      rw [(hf₃ k hk _ hp).2 ((hg₃ k hk _ hp).1 he), hpf]
  have hperm : ((List.range out.length).map fun i => f' (pick i)).Perm
      (List.range out'.length) := by
    refine perm_range_of_bij _ (fun i hi => hg₁ _ (hpick i hi).1) (fun i hi j hj he => ?_)
      (fun j hj => ?_)
    · obtain ⟨hpi, hpfi⟩ := hpick i hi
      obtain ⟨hpj, hpfj⟩ := hpick j hj
      rw [← hpfi, ← hpfj]
      exact (hf₃ _ hpi _ hpj).2 ((hg₃ _ hpi _ hpj).1 he)
    · obtain ⟨k, hk, rfl⟩ := hg₂ j hj
      exact ⟨f k, hf₁ k hk, hτf k hk⟩
  refine ⟨(List.range out.length).map (fun i => out'.getD (f' (pick i)) []), ?_, ?_⟩
  · have := hperm.map (fun j => out'.getD j [])
    rw [List.map_map, map_getD_range] at this
    exact this
  · refine blocksVariant_of_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_range]
    have hτi : f' (pick i) < out'.length := hg₁ _ (hpick i h₁).1
    rw [getD_eq_getElem_of_lt hτi]
    obtain ⟨φ, hφ⟩ := compEntries_rename (bs := bs) (W := W) (ν := ν) (ν' := ν')
      (fun k hk => hcomp k hk i h₁) (fun a c ha hc hai hci => by
        rw [hf₄ a c ha hc (hai.trans hci.symm),
          hg₄ a c ha hc (by rw [(hcomp a.1 ha i h₁).1 hai, (hcomp c.1 hc i h₁).1 hci])])
    refine ⟨φ, ((hf₅ i h₁).map _).trans ?_⟩
    rw [hφ]
    exact (hg₅ _ hτi).symm

/-- **Existence** of a fusion along any wires: the components indexed by
`exists_index_of_equivalence`, each class of global variables named by the code of its chosen
representative. -/
theorem IsFusion.exists_fusion (W : List Wire) (bs : List Block) : ∃ out, IsFusion W bs out := by
  obtain ⟨f, m, h₁, h₂, h₃⟩ := exists_index_of_equivalence (BlockJoin bs W) bs.length
    (fun a _ => .refl a) (fun _ _ _ _ h => .symm h) (fun _ _ _ _ _ _ h h' => .trans h h')
  have hρlt : ∀ a : Nat × Nat, a.1 < bs.length → (eqvRep (BlockWireLink bs W) a).1 < bs.length :=
    fun a ha => (eqv_eq_or_lt (eqvRep_spec (BlockWireLink bs W) a)).elim
      (fun h => by rw [← h]; exact ha) (fun h => h.2)
  refine ⟨(List.range m).map (compEntries bs W f fun a =>
      bs.length * (eqvRep (BlockWireLink bs W) a).2 + (eqvRep (BlockWireLink bs W) a).1),
    f, fun a => bs.length * (eqvRep (BlockWireLink bs W) a).2 + (eqvRep (BlockWireLink bs W) a).1,
    by simpa using h₁, by simpa using h₂, h₃, ?_, ?_⟩
  · intro a c ha hc _
    rw [← eqvRep_eq_iff]
    constructor
    · intro hν
      obtain ⟨h₂', h₁'⟩ := mul_add_inj (hρlt a ha) (hρlt c hc) hν
      exact Prod.ext h₁' h₂'
    · intro he
      simp only [he]
  · intro i hi
    simp only [List.getElem_map, List.getElem_range]
    exact List.Perm.refl _

/-- **The chosen fusion is a fusion.** -/
theorem isFusion_fuseBlocks (W : List Wire) (bs : List Block) :
    IsFusion W bs (fuseBlocks W bs) := by
  have h := IsFusion.exists_fusion W bs
  rw [fuseBlocks, dite_eq_left h]
  exact h.choose_spec

/-- **The static composite is a fusion** of the placed operands along the cut's wires. -/
theorem isFusion_fuseCut (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) (g f : List Block) :
    IsFusion (cutWires A (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []))
      (f.map (Block.move (permAddr (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂))) ++
        g.map (Block.move (permAddr (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂))))
      (fuseCut A Ψ₁ Ψ₂ Δ₁ Δ₂ g f) :=
  isFusion_fuseBlocks _ _

end UniqueExists

end TranscendentalSyntax.MLL.LocalisedStellar
