import Probe.PolycategoryNetInterp

/-!
# Probe (research only, #58 C3): static fusion of blocks, and the static net with cuts (interface)

A day-1 interface of the static-composition design (`lit/static-composition-design.md` §3.1–3.4,
§4.5, §9). It holds definitions only, and the laws as one proposition (`FusionLaws`). Packages P1,
P3 and P5 start from it; P1 proves `FusionLaws`, and the others take it as an argument until P1
lands. The file is frozen: changes go through the coordinator.

**Raw combinatorial fusion** (§3.1). It is defined from blocks (sign, address, variable),
addresses and variable classes only: no derivation, no cut elimination, no execution and no MGU.
- A wire joins two addresses (`Wire`). An entry is at a wire end (`AtEnd`).
- Global variables are pairs (block index, variable), linked across each wire when one end is in
  the first block with the first variable and the other end in the second block with the second
  (`WireLink`). Blocks are joined when some of their variables are (`BlockJoin`). `EqvGen'` is the
  equivalence a relation generates; core Lean has none.
- **`IsFusion W bs out`**: `out` has one block per component of the blocks and the wires, holding
  its blocks' entries off the wire ends, with the variables named so that two of one component
  get one name exactly when they are linked (`compEntries`). A set of variable-to-variable
  equations is solved by its quotient, so no MGU is needed.
- `fuseBlocks W bs` chooses a fusion. Uniqueness up to presentation and existence are laws.

**Presentation, on blocks.** `BlockVariant` renames a block's variables by a permutation, then
reorders its entries; `BlocksVariant` does so position by position; `BlocksPresEquiv` also
reorders the blocks. `blockNet` is the constellation with one star per block (`netBlockStar`).

**The cut, statically** (§3.4). `cutWires A w v` joins each leaf of `A` at `w` to the same leaf
of `A^⊥` at `v`. `fuseCut` fuses the operands' blocks along the cut's wires, placed exactly as
`compRep` places its operands: the naming of `f` by `leftNames`, of `g` by `rightNames`, the cut
at `cutIdx` and `cutIdx + 1`.

**The static net of derivations with cuts** (§4.5). `GDeriv.sblocks` has `GDeriv.blocks`' clauses,
and the raw fusion `fuseCut` at each cut, as `cutHom` composes (`Ψ₁ = Δ₁ = []`). It is defined by
structural recursion on the derivation: no reduction, no normal form and no correctness.

**The laws** (`FusionLaws`, §3.2–3.3), proved by P1:
- **(F0) the bridge** (`bridge`) and **(F0′) the decoding** (`decode`): `BlocksPresEquiv` is
  exactly presentation equivalence of the block nets. On blocks the decoding needs no covering
  hypothesis, unlike `presentationEquivalent_ofList_iff` on cells: a block records an entry's sign,
  address and variable, and no atom index.
- `presEquiv_refl`, `presEquiv_symm`, `presEquiv_trans`: `BlocksPresEquiv` is an equivalence.
- **Uniqueness** (`unique`) up to presentation, and **existence** (`exists_fusion`). Existence needs
  no hypothesis: the specification's components and classes always exist.
- **(F1) input permutation** (`perm`) and **(F1′) input variants** (`presEquiv`).
- **(F2) decomposition** (`append`), under `EndsNodup (W₁ ++ W₂)`.
- **(F3) naturality** (`natural`), for a relocation injective on the addresses of the blocks and
  the wire ends.
- **(F4) inert blocks** (`inert`), whose entries are at no wire end.
- **(F5) the atomic case** (`atomic`): one wire between two blocks, each holding its end once and
  the other end not at all, gives `blockMerge` literally.
- **(F6) units** (`units`): fusion along the cut wires with η-blocks (`etaBlocks`) moves each leaf
  `w·π` to the η-block's other end `u'·π`, up to presentation. It is stated up to presentation
  because `IsFusion` names every variable of a component injectively on its classes, so the
  variables of a block cannot keep their names once an η-block joins it.
- **(F7) bound ends** (`bound`): renaming the wire ends, injectively and as the identity on the kept
  addresses, does not change the fusion.

No law needs correctness: F5 needs its two blocks to hold the ends once, and F6 needs the blocks to
hold each leaf of the interface once; the others need nothing beyond what is stated.

**Precedent.** Girard, *Transcendental syntax IV*, §3.3, p. 11, normalises a cut between
multiplicative links of constants by replacing `⟨p₁, …, p_k, p⟩` and `⟨∼p, q₁, …, q_ℓ⟩` with their
fusion `⟨p₁, …, p_k, q₁, …, q_ℓ⟩`. Here fusion is a specification on blocks with variables, along
any set of wires, and it does not execute.

Scope: the blocks and nets of `Probe/PolycategoryNetInterp.lean`, unchanged; root placements for
the cut. Every result about these definitions is in P1 and later packages.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar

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
def WireLink (bs : List Block) (W : List Wire) (a c : Nat × Nat) : Prop :=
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
  EqvGen' fun k k' => ∃ z z', WireLink bs W (k, z) (k', z')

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
      (ν a = ν c ↔ EqvGen' (WireLink bs W) a c)) ∧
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
as `compRep` places its operands: `f` named by `leftNames`, `g` by `rightNames`, then fused along
the wires of the cut between the roots `cutIdx` and `cutIdx + 1`. -/
noncomputable def fuseCut (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) (g f : List Block) :
    List Block :=
  fuseBlocks (cutWires A (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) (cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []))
    (f.map (Block.move (permAddr (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂))) ++
      g.map (Block.move (permAddr (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂))))

end Cut

/-! ## The static net of a derivation with cuts -/

section StaticNet

/-- **The static net of a derivation with cuts**: `GDeriv.blocks`' clauses, and the raw fusion at
each cut, as `cutHom` composes (`homComp` with `Ψ₁ = Δ₁ = []`, `Ψ₂ = Δ`, `Δ₂ = Γ`). -/
noncomputable def GDeriv.sblocks : {Γ : List Formula} → GDeriv Γ → List Block
  | _, .ax e h => (GDeriv.ax e h).blocks
  | _, .par d => d.sblocks.map (Block.move parAddr)
  | _, .tensor (Γ := Γ) d d' =>
      d.sblocks.map (Block.move tensorAddrL) ++ d'.sblocks.map (Block.move (tensorAddrR Γ.length))
  | _, .exch Γ (A := A) (B := B) (Δ := Δ) d =>
      d.sblocks.map (Block.move (permAddr (exchIso Γ A B Δ).pos))
  | _, .cut (A := A) (Γ := Γ) (Δ := Δ) d d' => fuseCut A [] Δ [] Γ d'.sblocks d.sblocks

/-- **⟦snet D⟧**: one star per block of the static net. -/
noncomputable def GDeriv.snet {Γ : List Formula} (D : GDeriv Γ) : RawConstellation signature :=
  blockNet D.sblocks

end StaticNet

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

/-- **The laws of static fusion** (§3.2–3.3), bundled: F0 and F0′, `BlocksPresEquiv` an
equivalence, uniqueness and existence, and F1–F7. P1 proves them; the other packages take them as
an argument until then. -/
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

end TranscendentalSyntax.MLL.ProbeMultiplicative
