import TranscendentalSyntax.SwitchingPartitionWitnesses
import Experiments.LocalisedStellar.GNets

/-!
# The localised stellar model: switchings of a placement, and condition (e) against them

**The switching partitions of a placement** (`PlacedSwitchPart Θ S`): one switching partition per
entry (`SitePartition.SwitchPart`, of the main library's `SwitchingPartitionWitnesses`), and their
union. Every such partition lies in the placement's family of dual witnesses
(`placedSwitchPart_dualWitFamily`), by Lemma Sw (`SitePartition.switchPart_wit`).

So condition (e), that the star partition is a tree with every union of witness partitions of the
duals, gives a tree against every switching (`VariableSide.tree_of_switching`), and so does every
G-net (`GNet.tree_of_switching`). This is static: no execution and no `hMGU`.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library. Condition (e) is the model's; the family of dual
witnesses (`SitePartition.DualWitFamily`, `CellNetPartitions`) and the formula level, which are
generic, are in the main library.

**The proof** (#58 issuecomment-7166971009).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.GNets` and `LocalisedStellar.VariableMembers`, and the main library's
`SwitchingPartitionWitnesses` and `PartitionOrthogonality`, through their theorems.

**Changes from the research proofs.** The placement level of the probe
`Probe/PolycategorySwitching.lean`, of branch `research/c3-v0-multiplicative` at d10a4f5, unchanged
but for these:
- the formula level (`SwitchPart`, `switchPart_wit`) is in the main library, in the namespace
  `SitePartition`, as generic theory (the role rule);
- `VarSide.tree_of_switching` is `VariableSide.tree_of_switching`;
- not ported, as no promoted result uses it: `exists_placedSwitchPart`, that every placement has a
  switching;
- one docstring no longer cites a research note.

**Scope.** Partitions of `StableSite`, and the localised stellar model's `VariableSide` and `GNet`,
unchanged; any placement; no `hMGU`. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part SwitchPart switchPart_wit union DualWitFamily)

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

/-- **Correctness (e) gives a tree against every switching**: the star
partition is a tree with the switching partition. -/
theorem VariableSide.tree_of_switching {Θ : Placement} {Ψ : RawConstellation signature}
    (h : VariableSide Θ Ψ) {N : Nat} (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {S : Part}
    (hS : PlacedSwitchPart Θ S) : SitePartition.Tree N S (starPartition Ψ (placedSign Θ)) :=
  h.tree N hN S (placedSwitchPart_dualWitFamily hS)

/-- **And so for every G-net.** -/
theorem GNet.tree_of_switching {Θ : Placement} (G : GNet Θ) {N : Nat}
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {S : Part} (hS : PlacedSwitchPart Θ S) :
    SitePartition.Tree N S (starPartition G.stars (placedSign Θ)) :=
  G.side.tree_of_switching hN hS

end Placement

end TranscendentalSyntax.MLL.LocalisedStellar
