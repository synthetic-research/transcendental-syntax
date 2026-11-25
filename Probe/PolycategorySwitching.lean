import Probe.PolycategoryRepresentation

/-!
# Probe (research only, #58 C3): Lemma Sw, switching partitions are dual witnesses (track D)

Track D. Every result is [Lean]. It formalises Lemma Sw of the reader's note (`lit/local-yeo.md`
§3.2, #58 issuecomment-7166783552): the link from correctness (e), `VarSide.tree`, to correctness
against switchings. It needs nothing from the graph layers.

**Switching partitions of a formula, with a root site** (`SwitchPart C w P r`): at a literal at
`w`, `(single w, w)`; at `A ⊗ B`, from `(P₁, r₁)` at `w·l` and `(P₂, r₂)` at `w·r`, the pair
`(fuse P₁ P₂ r₁ r₂, r₁)`; at `A ⅋ B`, `(union P₁ P₂, r₁)` (left premise kept, `parLeft`) and
`(union P₁ P₂, r₂)` (right premise kept, `parRight`). They exist for every formula
(`exists_switchPart`) and are partitions of its leaves (`switchPart_basic`).

**Lemma Sw** (`switchPart_wit`): `SwitchPart C w P r → Wit C.dual w P ∧ P r r`, by induction
following `Wit`'s clauses: `Formula.dual` keeps the order of the premises and exchanges `⊗` and
`⅋`, so a tensor's fusion is the dual par's witness and a par's union the dual tensor's.

**The placement level.** A switching of a placement is one formula switching per entry, and its
partition is the union (`PlacedSwitchPart Θ S`, `exists_placedSwitchPart`). Every such partition
lies in `DualWitFamily Θ` (`placedSwitchPart_dualWitFamily`). So (e) gives, for every switching,
`Tree N S (starPartition Ψ (placedSign Θ))` (`VarSide.tree_of_switching`), and so does every G-net
(`GNet.tree_of_switching`).

**Not here.** That `S` is the partition of the leaves by the components of the switched formula
forest. The library has that notion, `switchingPartition ϕ C w` of
`Experiments/LocalisedStellar/Completeness.lean`, defined from a global switching `ϕ` by
`rootSites` and `restPartition`; the identification with `SwitchPart` is not proved here.

Scope: partitions of `StableSite`, and the localised stellar model's `VarSide` and `GNet`,
unchanged; MLL without units; no `hMGU`.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open SitePartition (Part Tree Wit single union fuse wit_basic)
open ProbeFormulaAssociativity (DualWitFamily)

/-! ## Switching partitions of a formula -/

section Formula

/-- **The switching partitions of `C` at `w`, with a site of the root block.** -/
inductive SwitchPart : Formula → SequentVertex → Part → StableSite → Prop
  | atom (i : Nat) (w : SequentVertex) : SwitchPart (.atom i) w (single (.address w)) (.address w)
  | negAtom (i : Nat) (w : SequentVertex) :
      SwitchPart (.negAtom i) w (single (.address w)) (.address w)
  | tensor {a b : Formula} {w : SequentVertex} {P₁ P₂ : Part} {r₁ r₂ : StableSite} :
      SwitchPart a (child w .left) P₁ r₁ → SwitchPart b (child w .right) P₂ r₂ →
        SwitchPart (.tensor a b) w (fuse P₁ P₂ r₁ r₂) r₁
  | parLeft {a b : Formula} {w : SequentVertex} {P₁ P₂ : Part} {r₁ r₂ : StableSite} :
      SwitchPart a (child w .left) P₁ r₁ → SwitchPart b (child w .right) P₂ r₂ →
        SwitchPart (.par a b) w (union P₁ P₂) r₁
  | parRight {a b : Formula} {w : SequentVertex} {P₁ P₂ : Part} {r₁ r₂ : StableSite} :
      SwitchPart a (child w .left) P₁ r₁ → SwitchPart b (child w .right) P₂ r₂ →
        SwitchPart (.par a b) w (union P₁ P₂) r₂

/-- **Lemma Sw**: a switching partition of `C` is a witness partition of `C^⊥`, and its root site
lies in it. -/
theorem switchPart_wit {C : Formula} {w : SequentVertex} {P : Part} {r : StableSite}
    (h : SwitchPart C w P r) : Wit C.dual w P ∧ P r r := by
  induction h with
  | atom i w => exact ⟨rfl, rfl, rfl⟩
  | negAtom i w => exact ⟨rfl, rfl, rfl⟩
  | tensor _ _ ih₁ ih₂ => exact ⟨⟨_, _, _, _, ih₁.1, ih₂.1, ih₁.2, ih₂.2, rfl⟩, .inl ih₁.2⟩
  | parLeft _ _ ih₁ ih₂ => exact ⟨⟨_, _, ih₁.1, ih₂.1, rfl⟩, .inl ih₁.2⟩
  | parRight _ _ ih₁ ih₂ => exact ⟨⟨_, _, ih₁.1, ih₂.1, rfl⟩, .inr ih₂.2⟩

/-- **A switching partition is a partition of the formula's leaves**, through Lemma Sw. -/
theorem switchPart_basic {C : Formula} {w : SequentVertex} {P : Part} {r : StableSite}
    (h : SwitchPart C w P r) : SitePartition.IsPart P ∧ ∀ ℓ, P ℓ ℓ ↔ formulaSites C w ℓ := by
  obtain ⟨hp, hd, hc⟩ := wit_basic (switchPart_wit h).1
  rw [formulaSites_dual] at hd hc
  exact ⟨hp, fun ℓ => ⟨hd ℓ, hc ℓ⟩⟩

/-- **Every formula has a switching partition**: keep the left premise at every par. -/
theorem exists_switchPart : ∀ (C : Formula) (w : SequentVertex), ∃ P r, SwitchPart C w P r
  | .atom i, w => ⟨_, _, .atom i w⟩
  | .negAtom i, w => ⟨_, _, .negAtom i w⟩
  | .tensor a b, w =>
      let ⟨_, _, h₁⟩ := exists_switchPart a (child w .left)
      let ⟨_, _, h₂⟩ := exists_switchPart b (child w .right)
      ⟨_, _, .tensor h₁ h₂⟩
  | .par a b, w =>
      let ⟨_, _, h₁⟩ := exists_switchPart a (child w .left)
      let ⟨_, _, h₂⟩ := exists_switchPart b (child w .right)
      ⟨_, _, .parLeft h₁ h₂⟩

end Formula

/-! ## Switchings of a placement -/

section Placement

/-- **The switching partitions of a placement**: one switching partition per entry, and their
union. -/
inductive PlacedSwitchPart : Placement → Part → Prop
  | nil : PlacedSwitchPart [] SitePartition.empty
  | cons {C : Formula} {w : SequentVertex} {Θ : Placement} {P Q : Part} {r : StableSite} :
      SwitchPart C w P r → PlacedSwitchPart Θ Q → PlacedSwitchPart ((C, w) :: Θ) (union P Q)

/-- **Every switching partition of a placement lies in its family of dual witnesses.** -/
theorem placedSwitchPart_dualWitFamily {Θ : Placement} {S : Part} (h : PlacedSwitchPart Θ S) :
    DualWitFamily Θ S := by
  induction h with
  | nil => rfl
  | cons hs _ ih => exact ⟨_, _, (switchPart_wit hs).1, ih, rfl⟩

/-- **Every placement has a switching.** -/
theorem exists_placedSwitchPart : ∀ Θ : Placement, ∃ S, PlacedSwitchPart Θ S
  | [] => ⟨_, .nil⟩
  | (C, w) :: Θ =>
      let ⟨_, _, h⟩ := exists_switchPart C w
      let ⟨_, hΘ⟩ := exists_placedSwitchPart Θ
      ⟨_, .cons h hΘ⟩

/-- **Correctness (e) gives a tree against every switching** (Theorem L of the note): the star
partition is a tree with the switching partition. -/
theorem VarSide.tree_of_switching {Θ : Placement} {Ψ : RawConstellation signature}
    (h : VarSide Θ Ψ) {N : Nat} (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {S : Part}
    (hS : PlacedSwitchPart Θ S) : Tree N S (starPartition Ψ (placedSign Θ)) :=
  h.tree N hN S (placedSwitchPart_dualWitFamily hS)

/-- **And so for every G-net.** -/
theorem GNet.tree_of_switching {Θ : Placement} (G : GNet Θ) {N : Nat}
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {S : Part} (hS : PlacedSwitchPart Θ S) :
    Tree N S (starPartition G.stars (placedSign Θ)) :=
  G.side.tree_of_switching hN hS

end Placement

end TranscendentalSyntax.MLL.ProbeMultiplicative
