import Experiments.CaseTyped.InputEquality
import Experiments.CaseTyped.InternalCompleteness

/-!
# R_c⁺: `≃_c` implies `≃_in`, by probe inclusion (P2's item 1, proved)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the target `equivCImpliesEquivIn` of
`CaseTyped.InputEquality`, P2's item 1 in the R_c⁺ Lean plan's order (issuecomment-7284732686,
l. 659, "the shared ≃_in: ≃_c ⇒ ≃_in by probe inclusion"), in the shared scope, so that P4 can read
it too. It is a proofs module, apart from the specification, which was committed before it.

**What it proves.**
- *Every input observer is an interface test of the location* (`testUniverse_inputObserver`): at a
  location `L` where the input `i` has the sort `A` and the output `o ≠ i` the sort `B`,
  `[−i(c)] ⊎ T`, for a closed value `c` of `A` and an interface test `T` at `{o : B}`, is typed at
  `L` (`typed_inputObserver`: the point at `i`, and `T`'s rays at `o` or pads), has finite support,
  and has no internal link (`noInternalLinks_inputObserver`): the point's one ray is at `i`, every
  site ray of `T` is at `o`, and two rays of `T` are dual at `L` exactly when they are dual at
  `{o : B}`, since `o` is case-typed at both.
- *The target* (`equivCImpliesEquivIn_holds`): `≃_c` at `L` asks the same verdict against every
  interface test at `L`, the input observers among them, so it implies `≃_in`.

**Source contract.** The target's: ET's report (evidence/judgment-P1/ET), §1.3, R5 (a), l. 164,
"≃_c ⊆ ≃_in is immediate", with the definition of R5, l. 161; the plan, l. 659.

**What is not claimed.** The converse, or anything about `≃_in` beyond this inclusion: that it
equals `≃_c` on R_c-shaped candidates at inhabited domains (ET's R5 (a), by the graph probe), that
it is strictly coarser off them (R5 (c)), or that it is a congruence (R5 (d)). Nothing about
`EquivInBy` at another pole.

**Choice.** No `Classical.choice` (the axiom probe): `typed_inputObserver`,
`noInternalLinks_inputObserver`, `testUniverse_inputObserver` and `equivCImpliesEquivIn_holds`.

**Ledger** (plan §4). Scope: shared-input. Generated, proved: `equivCImpliesEquivIn_holds` (G1.eqc,
given S0.* and S2.in), so the target `equivCImpliesEquivIn` is proved. Support, proved:
`typed_inputObserver` (S0.universe), `noInternalLinks_inputObserver` and
`testUniverse_inputObserver` (S0.interface). Supplied here: nothing.

**Imports.** `CaseTyped.InputEquality`, for the target and `inputObserver`;
`CaseTyped.InternalCompleteness`, for `Typed.mono` and `single_sortAt_self`, and through it
`CaseTyped.Roles` (`typed_point`, `universeOne_point`), `CaseTyped.PointTests`
(`siteRay_of_typed_single`), `CaseTyped.Bundles` (`typed_pairUnion`), R00's `rayRef_oneRay_union`
and `siteRay_inj`, and the library's `ProofStructure.supportBelow_disjointUnion`. No module of an
extension's own scope and no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

section ProbeInclusion

variable {S : SortSignature} {L : Location S} {i o : StableSite} {A B : CaseSort S.Base}
  {c : Term signature} {T : RawConstellation signature}

/-- **An input observer is typed at a location with the input's and the output's sorts** (support;
ledger S0.universe): the point `[−i(c)]` at `i`, a closed value of `A`, and `T`, typed at
`{o : B}`. No choice. -/
theorem typed_inputObserver (hi : L.CaseTypedAt i A) (ho : L.CaseTypedAt o B)
    (hc : IsValue S A c) (hT : Typed S (Location.single o B) T) :
    Typed S L (inputObserver i c T) :=
  typed_pairUnion
    ((typed_point (o := i) (Γ := fun _ => none) (isValue_iff_inT_none.mp hc)).mono fun ℓ hℓ => by
      have hℓ' : ℓ = i := hℓ
      subst hℓ'
      exact ⟨hi.1, hi.2.trans (single_sortAt_self _ _).symm⟩)
    (hT.mono fun ℓ hℓ => by
      have hℓ' : ℓ = o := hℓ
      subst hℓ'
      exact ⟨ho.1, ho.2.trans (single_sortAt_self _ _).symm⟩)

/-- **An input observer has no internal link** (support; ledger S0.interface): the point's one ray
is at `i`; every site ray of `T` is at `o ≠ i` (`siteRay_of_typed_single`); and two rays of `T`
dual at `L` are dual at `{o : B}`, `o` being case-typed at both, which `T`'s own lack of internal
links forbids. No choice. -/
theorem noInternalLinks_inputObserver (hio : i ≠ o)
    (hT : TestUniverse (Location.single o B) T) :
    NoInternalLinks L (inputObserver i c T) := by
  intro k p j q x y hx hy hd
  obtain ⟨b, ℓ, u, v, rfl, rfl, hu, hv, hct⟩ := hd
  have hx' : ((LocalisedStellar.oneRay false i c).disjointUnion T).rayRef k p =
      some (LocalisedStellar.siteRay b ℓ u) := hx
  have hy' : ((LocalisedStellar.oneRay false i c).disjointUnion T).rayRef j q =
      some (LocalisedStellar.siteRay (!b) ℓ v) := hy
  rcases LocalisedStellar.rayRef_oneRay_union hx' with ⟨-, -, ex⟩ | ⟨-, ex⟩
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj ex
    rcases LocalisedStellar.rayRef_oneRay_union hy' with ⟨-, -, ey⟩ | ⟨-, ey⟩
    · exact Bool.noConfusion (LocalisedStellar.siteRay_inj ey).1
    · exact hio (siteRay_of_typed_single hT.1.1 ey).1
  · have hℓ : ℓ = o := (siteRay_of_typed_single hT.1.1 ex).1
    rcases LocalisedStellar.rayRef_oneRay_union hy' with ⟨-, -, ey⟩ | ⟨-, ey⟩
    · exact hio ((LocalisedStellar.siteRay_inj ey).2.1.symm.trans hℓ)
    · subst hℓ
      refine hT.2 _ _ _ _ _ _ ex ey ⟨b, ℓ, u, v, rfl, rfl, hu, hv, ?_⟩
      rcases hct with hct | hct
      · exact .inl ⟨B, rfl, single_sortAt_self _ _⟩
      · exact .inr hct

/-- **An input observer is an interface test of the location** (support; ledger S0.interface): at a
location where the input `i` has the sort `A` and the output `o ≠ i` the sort `B`, `[−i(c)] ⊎ T`,
for a closed value `c` of `A` and an interface test `T` at `{o : B}`, is typed, with finite support
and no internal link. No choice. -/
theorem testUniverse_inputObserver (hi : L.CaseTypedAt i A) (ho : L.CaseTypedAt o B)
    (hio : i ≠ o) (hc : IsValue S A c) (hT : TestUniverse (Location.single o B) T) :
    TestUniverse L (inputObserver i c T) := by
  obtain ⟨M, hM⟩ := (universeOne_point (o := i) (Γ := fun _ => none)
    (isValue_iff_inT_none.mp hc)).2
  obtain ⟨N, hN⟩ := hT.1.2
  exact ⟨⟨typed_inputObserver hi ho hc hT.1.1, _, ProofStructure.supportBelow_disjointUnion hM hN⟩,
    noInternalLinks_inputObserver hio hT⟩

end ProbeInclusion

/-- **`≃_c` implies `≃_in`, by probe inclusion** (generated; ledger G1.eqc, given S0.* and S2.in;
the target `equivCImpliesEquivIn`; ET report §1.3, R5 (a), l. 164, "≃_c ⊆ ≃_in is immediate"):
`≃_c` asks the same verdict against every interface test at `L`, and every input observer is one
(`testUniverse_inputObserver`). No choice. -/
theorem equivCImpliesEquivIn_holds : equivCImpliesEquivIn :=
  fun _ _ _ _ _ _ hi ho hio _ _ h _ hc _ hT => h _ (testUniverse_inputObserver hi ho hio hc hT)

end TranscendentalSyntax.MLL.CaseTyped
