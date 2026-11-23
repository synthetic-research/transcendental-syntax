import Experiments.LocalisedStellar.Soundness

/-!
# The localised stellar model: identity

Identity in the localised stellar model ((V0) in #58, C3), a corollary of its cut-free soundness
(`LocalisedStellar.Soundness`): for every formula `C`, the canonical vehicle of the linking of the
η-expanded derivation of `⊢ C, C^⊥` (`Derivation.etaExpansion`) is a member of `⟦⊢ C, C^⊥⟧ᵒ`
(`identity_sound`). The η-expansion is MIX-free (`Derivation.etaExpansion_mixFree`), and the
canonical vehicle of a derivation's linking is its polarised vehicle (#367's `vehicle_linking`),
so this is `oneVehicle_mem_sequent` at the η-expansion. Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**A deliberate change of representation.** `identity_sound` is not the research theorem's
statement. The research theorem (`ProbeV0SequentSoundness.identity_osequent_seq`) is stated for
the hand-built `idVehicle C r₀ (swapRel 0 1)`, which is presentation-equivalent to the
η-expansion's vehicle (`eta_equiv`, `eta_vehicle`), not definitionally equal to it, and the bridge
is not promoted, so that correspondence stays a research-branch result (#58
issuecomment-7107526399). Here identity is stated for the model's canonical vehicle of a linking
(item 10), as approved there; `idVehicle`, the relocation `swapRel` exchanging the two conclusions,
and their lemmas are not promoted.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`oneVehicle_mem_sequent` (items 1, 2 and 4–9, under H1–H4), and item 10, the canonical vehicle of a
linking (`vehicle`). Item 3 (the selection) is not used.

**Scope.** Cut-free, MIX-free MLL, in the localised, restricted reconstruction of
`LocalisedStellar.Core`: counting classes, on the library's ray-injective execution, #292's linear
base and stable sites. Not ES2022 as printed, and no equivalence with ES2022's semantics is
claimed.

**Not here.** The research branch's other routes to identity, by wire fusion
(`ProbeV0WireIdentity.identity_osequent_fused`) and by partitions
(`ProbeV0Partitions.identity_osequent_all`), which #58 issuecomment-7106987712 keeps there. From
the research probe `Probe/V0SequentSoundness.lean` (branch `research/c3-v0-completeness`,
unchanged), whose `identity_osequent_seq` this replaces by the change of representation above.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

/-- **Identity soundness**: for every formula `C`, the canonical vehicle of the η-expansion's
linking is a member of `⟦⊢ C, C^⊥⟧ᵒ`. The η-expanded derivation is MIX-free
(`Derivation.etaExpansion_mixFree`), and its linking's vehicle is its polarised vehicle
(`vehicle_linking`), so this is `oneVehicle_mem_sequent` at it. -/
theorem identity_sound (C : Formula) :
    sequent [C, C.dual] (vehicle [C, C.dual] (Derivation.etaExpansion C).linking) :=
  (vehicle_linking (Derivation.etaExpansion C)).symm ▸
    oneVehicle_mem_sequent (Derivation.etaExpansion C) (Derivation.etaExpansion_mixFree C)

end TranscendentalSyntax.MLL.LocalisedStellar
