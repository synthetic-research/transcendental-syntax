import TranscendentalSyntax.PartitionOrthogonality

/-!
# Switching partitions of a formula, and Lemma Sw

`PartitionOrthogonality` reads correctness through the witness partitions of a formula (`Wit`): one
block at a literal, unions at `⊗`, and at `⅋` the fusion of a block of each side. Here are the
switching partitions of a formula, each with a site of its root block (`SwitchPart C w P r`):
- at a literal at `w`, `(single w, w)`;
- at `A ⊗ B`, from `(P₁, r₁)` at `w·l` and `(P₂, r₂)` at `w·r`, the pair `(fuse P₁ P₂ r₁ r₂, r₁)`;
- at `A ⅋ B`, `(union P₁ P₂, r₁)` (the left premise kept, `parLeft`) and `(union P₁ P₂, r₂)` (the
  right premise kept, `parRight`).

**Lemma Sw** (`switchPart_wit`): `SwitchPart C w P r → Wit C.dual w P ∧ P r r`. By induction
following `Wit`'s clauses: `Formula.dual` keeps the order of the premises and exchanges `⊗` and
`⅋`, so a tensor's fusion is the dual par's witness and a par's union the dual tensor's. So
correctness against the witness partitions of the duals gives correctness against every switching.

**Its place.** Public theory (role P) in the main library: syntax and combinatorics with no
semantics, about the partitions of `PartitionOrthogonality` (#58, C3). It is generic, so by the role
rule it is here, not with its first user: the placement level, which uses the localised stellar
model's family of dual witnesses, is the experimental `LocalisedStellar.SwitchingWitnesses`
(promotion package 7, PR 7D). No `hMGU`, and no axiom: `switchPart_wit` is proved by induction.

**The proof** (#58 issuecomment-7166971009).

**Changes from the research proofs.** `SwitchPart` and `switchPart_wit` of the probe
`Probe/PolycategorySwitching.lean`, of branch `research/c3-v0-multiplicative` at d10a4f5, unchanged
but for the namespace: the partitions' own, `TranscendentalSyntax.MLL.SitePartition`, for the
probe's `TranscendentalSyntax.MLL.ProbeMultiplicative`. Not ported, as no promoted result uses
them: `switchPart_basic` (switching partitions are partitions of the leaves) and `exists_switchPart`
(every formula has one).
-/

namespace TranscendentalSyntax.MLL.SitePartition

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

end Formula

end TranscendentalSyntax.MLL.SitePartition
