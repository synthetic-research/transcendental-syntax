import Experiments.LocalisedStellar.ErasedSeparation

/-!
# The localised stellar model: admissible-shaped constellations and Fact 0, for Theorem D2

**Admissible-shaped constellations** (`AdmissibleShaped Θ Φ`, agent D's shape). Over a placement
`Θ`, whose leaves are its sites `placedSites Θ`: `Φ` has finite support (`support`); it is located
at the leaves (`located`: every ray is a site ray at a leaf with a plain payload, or plain); every
site ray has the members' sign of its site (`sign`); there is at most one site ray at each site
(`uniq`) and at least one at each leaf (`cover`); and every star holds a site ray (`holds`). Plain
rays are allowed, and the payloads are any plain terms. It is a shape, not admissibility: it asks
neither that `Φ` be a member of `Θ` nor any admissibility condition, and admissible arrows over a
nonempty placement are admissible-shaped (`admissibleShaped_of_isAdmissibleArrow`), not
conversely.

In the localised stellar model ((V0) in #58, C3), in its regime R00. Like the rest of the model,
this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c)
stays the established reconstruction in the main library.

**The headlines**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, each with its
exact hypotheses.
- `erasedEquivalent_iff_blocks`, Fact 0 (agent D). For any placement `Θ` and constellations `Φ₁`,
  `Φ₂` (implicit). Hypotheses: `h₁ : AdmissibleShaped Θ Φ₁` and `h₂ : AdmissibleShaped Θ Φ₂`.
  Conclusion: `ErasedEquivalent Φ₁ Φ₂ ↔ starPartition Φ₁ (placedSign Θ) =
  starPartition Φ₂ (placedSign Θ) ∧ LeafPayloadsVariant Θ Φ₁ Φ₂`: `~E` is equality of the star
  partitions together with variant payload tuples, block by block.
- `admissibleShaped_of_isAdmissibleArrow`, D's note. Hypotheses: `hne : Θ ≠ []` and
  `h : IsAdmissibleArrow Θ Φ`. Conclusion: `AdmissibleShaped Θ Φ`.

**The notions, exactly.**
- `leafPayload Φ s ℓ`: the payload of a site ray of sign `s ℓ` at `ℓ` in `Φ`, chosen by Hilbert's
  `ε`, with `X` as the witness of `ε`'s nonempty type. With at most one such ray it is that ray's
  payload (`leafPayload_eq`, `leafPayload_spec`); with none it is an unspecified term.
- `LeafPayloadsVariant Θ Φ Φ'`: for each star `k` of `Φ`, one permutation of the variables carries
  `Φ`'s payload at each leaf that `k` holds to `Φ'`'s payload there. The permutation may change from
  star to star: the payload tuples are variants block by block, not under one renaming.
- `ErasedEquivalent` (`~E`, from `LocalisedStellar.ErasureCongruence`): the erasures of the plain
  rays (`erasePlain`) are equal up to presentation (`PlainSiteEquivalent`).
- `ShapedSide Θ Ψ`: what erasing the plain rays of an admissible-shaped constellation leaves
  (`AdmissibleShaped.erase`): finite support, every ray a site ray of the members' sign at a leaf,
  at most one at each leaf (`VehicleSide`), every leaf held, and every star holding a leaf. It is
  the model's `VariableSide` (`LocalisedStellar.VariableMembers`) without its conditions (b),
  variable payloads, and (e), the tree.

**The proof of Fact 0.**
- *The erasure.* Erasing keeps the stars, the leaves they hold, the star partition and the payloads
  at the leaves (the model's `isSome_erasePlain`, and `holdsSite_erasePlain_iff`,
  `starPartition_erasePlain`, `leafPayload_erasePlain`). Uniqueness at a site survives erasure
  through the model's sorting of the rays (`sortRaysEquiv`, `truncation_keepRays`):
  `atMostOneRayPerSite_erasePlain`.
- *`(⇒)`* (`blocks_of_erasedEquivalent`). The erasures have no plain ray, so `~E` is presentation
  equivalence of the erasures (`erasedEquivalent_iff_presentationEquivalent`); an equivalence keeps
  the star partition (`starPartition_presentationEquivalent`) and renames each star's payloads by
  its permutation (`presentationEquiv_refMap`), both from `LocalisedStellar.GNetConditions`.
- *`(⇐)`* (`presentationEquivalent_of_blocks`). M2.9's construction of an equivalence
  (`LocalisedStellar.ErasedSeparation`: `occBijection`, `rayBijection`, `starVariant`), with any
  payloads: the stars matched by their leaves (`shapeTransfer`, `shapeOccBij`), the rays of matched
  stars by their leaves (`shapeRayBij`, through M2.9's `posOfLeaf`), and the variables of each star
  by the permutation of its block (`shapeStarVariant`).
- *D's note.* From the model's membership and admissibility: the sign of a site ray
  (`sign_of_admissible`), the coverage of each leaf (`AdmissibleAt.complete` with
  `leafCoverage_iff_starPartition`), at most one ray per site (`placed_atMostOneRayPerSite`) and a
  site in every star (`placed_holdsSite`, which asks for `Θ ≠ []`).

**Source contract.** The localised stellar model of `LocalisedStellar.Core`, whose header states
its contract in full, in the regime R00: intrinsic polarity, the one-class pole, H3 and static
saturation, under the hypotheses H1–H4. It works on the library's ray-injective execution (ES2022
Def 2.27 read through ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct
saturated classes. Fact 0 holds over any placement, with no apartness and no nonemptiness; D's note
asks for a nonempty placement. No most general unifiers are used: no `hMGU` appears.

**What is not claimed.**
- Anything about constellations that are not admissible-shaped: off the shape, `~E` is not
  characterised here.
- Anything about other regimes: R00 is one of the regimes investigated (R00, R10, R01 and R11;
  `docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
  interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus
  without qualification.
- Anything about composites: these are facts about constellations over one placement.
- A result of the sources: Fact 0 and D's note are #58's research.

**The public surface.** The two headlines above, the notions (`AdmissibleShaped`, with its fields,
`leafPayload`, `LeafPayloadsVariant`, `ShapedSide`, with its fields) and the supporting results,
all public, as the promotion's map keeps them: `atMostOneRayPerSite_of_presentationEquiv`,
`atMostOneRayPerSite_erasePlain`, `rayRef_erasePlain`, `holdsSite_erasePlain_iff`,
`starPartition_erasePlain`, `leafPayload_eq`, `leafPayload_spec`, `leafPayload_erasePlain`,
`AdmissibleShaped.erase`, `ShapedSide.holds_site`, `AdmissibleShaped.holds_site`,
`mapRays_forgetSite_erasePlain`, `erasedEquivalent_iff_presentationEquivalent`,
`blocks_of_erasedEquivalent`, `shapeLeaf`, `shapePay`, `starAt_eq_shape`, `rayRef_shape`,
`holds_shapeLeaf`, `shapePay_eq`, `shapeLeaf_posOfLeaf`, `posOfLeaf_shapeLeaf`, `shapeTransfer`,
`holds_shapeTransfer`, `shapeTransfer_shapeTransfer`, `holds_of_shapeTransfer`, `shapeOccBij`,
`shapeRayBij`, `shapeLeaf_shapeRayBij`, `shapeStarVariant`, `presentationEquivalent_of_blocks`,
`leafPayloadsVariant_erasePlain` and `ShapedSide.dom` (moved here, below). No declaration of the
module is private.

**Its place.** An experimental alternative (role X), in `Experiments`, as the rest of the model.
Theorem D2 is in `LocalisedStellar.AdmissibleSeparation`, with its hub tests in
`LocalisedStellar.HubTests`.

**The records** (#58). The shape, Fact 0 and D's note are agent D's, by hand
(issuecomment-7224838632, §1). Agent L1 proved them in Lean, with Theorem D2
(issuecomment-7227598704). Review 32 (issuecomment-7235747978) decided to promote the R00 results;
agent PP's package (issuecomment-7236523004), review 33 (issuecomment-7236752909) and PP's addendum
(issuecomment-7237456343) set their names and contracts.

**Changes from the research proofs.** The declarations come from two probes of branch
`research/c3-r00-products` at 408998d, with their statements and proofs unchanged but for the
names: the probes' namespace `MLL.ProbeR00` is the model's, `MLL.LocalisedStellar`.
- From `Probe/R00Statements.lean` (blob 867daef, unchanged since its one commit, e289021), the
  part of Theorem D2: `AdmissibleShaped`; `payloadAt`, which would clash with the model's
  `payloadAt`, is `leafPayload`; and `BlocksVariant`, which would clash with the model's
  `BlocksVariant`, is `LeafPayloadsVariant`. The probe's global instance
  `Nonempty (Term signature)` is not ported: `leafPayload` and `shapePay` give `ε` the witness `X`
  explicitly, as the promotion's package recommends, so that the model gains no global instance.
  Since that witness is a proof, the definitions are unchanged up to proof irrelevance. The
  statement propositions `Fact0Statement` and `ShapedOfAdmissibleStatement` are not ported:
  `erasedEquivalent_iff_blocks` and `admissibleShaped_of_isAdmissibleArrow` state them, and the
  probe's `fact0` and `shapedOfAdmissible`, which only closed their binders, are merged into them.
  The other statements of that part are in `LocalisedStellar.AdmissibleSeparation`; its part on D4
  comes in a later PR of the package (E3).
- From `Probe/AdmissibleShape.lean` (blob 8ce7816, unchanged since its one commit, 64ea936), the
  remaining declarations, with `payloadAt` and `BlocksVariant` renamed as above in every name made
  from them (`payloadAt_eq` is `leafPayload_eq`, `blocksVariant_erasePlain` is
  `leafPayloadsVariant_erasePlain`). Two are copies of the model's lemmas and are not ported:
  `isSome_erasePlain` is the model's (`LocalisedStellar.Recognition`), whose `Φ` is explicit, and
  `rename_siteRay` is the model's (`LocalisedStellar.Interface`).
- From `Probe/AdmissibleSeparation.lean` (blob 6e2ced2, last changed in e88344e),
  `ShapedSide.dom`: ported with Theorem D2 into `LocalisedStellar.AdmissibleSeparation` (PR E2),
  and moved here unchanged by PR E4, as a fact about `ShapedSide` that the proofs of D4 use
  without D2.

The module header is new. In the docstrings, the citations of D's report (§1) are shortened to
the agent, whose #58 record is above; the probe's "Main's `VariableSide`" is the model's, and
the explicit witness of `ε` is mentioned.

**Imports.** The module imports `LocalisedStellar.ErasedSeparation`, M2.9, which owns the positions
of the leaves (`posOfLeaf`, `posOfLeaf_lt`, `posOfLeaf_spec`) through which the rays of matched
stars are matched. Every other module that owns a declaration the proofs use is in its import
closure, so the build needs no other import: in the model, `MemberCount`, `Admissibility`,
`VariablePairing`, `SequentStarPartitions`, `ExternalCoverage`, `CutArrows`, `GNetConditions`,
`ErasureCongruence`, `PlainRayErasure`, `PlainSiteEquivalence`, `Recognition`, `Interface`,
`TestFrames`, `StarPartitions`, `Interpretation` and `Core`; in the main library, the
constellations, presentations, placements, sites, signs and terms below them. The probe of
statements also imported `LocalisedStellar.MemberCount` and
`LocalisedStellar.ArrowStarPolycategory`: the first is in that closure, and the second is used
only by the statements of D4.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The shape -/

section Shape

/-- **Admissible-shaped over `Θ`** (agent D): located at the leaves of `Θ`; exactly one site ray
at each leaf, of the members' sign there (`sign`, `uniq`, `cover`); every star holds a site ray.
Plain rays are allowed, and the payloads are arbitrary plain terms. The support is finite, as for
every member of `Θ` (D's constellations are finite families). -/
structure AdmissibleShaped (Θ : Placement) (Φ : RawConstellation signature) : Prop where
  /-- Its support is finite. -/
  support : ∃ N, Φ.SupportBelow N
  /-- Every ray is a site ray at a leaf, with a plain payload, or plain. -/
  located : Located (placedSites Θ) Φ
  /-- Every site ray has the members' sign of its site. -/
  sign : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature},
    Φ.rayRef k p = some (siteRay b ℓ t) → b = placedSign Θ ℓ
  /-- At most one site ray at each site. -/
  uniq : AtMostOneRayPerSite Φ (placedSign Θ)
  /-- At least one at each leaf. -/
  cover : ∀ ℓ, placedSites Θ ℓ → ∃ k, HoldsSite Φ (placedSign Θ) k ℓ
  /-- Every star holds a site ray. -/
  holds : ∀ k, (Φ k).isSome → ∃ ℓ, HoldsSite Φ (placedSign Θ) k ℓ

/-- **The payload at a leaf**: that of the ray of sign `s ℓ` at `ℓ`, chosen (unique when there is
at most one such ray). The witness `X` of `ε`'s nonempty type is given explicitly. -/
noncomputable def leafPayload (Φ : RawConstellation signature) (s : StableSite → Bool)
    (ℓ : StableSite) : Term signature :=
  @Classical.epsilon _ ⟨X⟩ fun t => ∃ k p, Φ.rayRef k p = some (siteRay (s ℓ) ℓ t)

/-- **The payload tuples of the blocks are variants** (Fact 0): for each star `k` of `Φ`, one
permutation of the variables carries `Φ`'s payload at each leaf of `k` to `Φ'`'s payload there. -/
def LeafPayloadsVariant (Θ : Placement) (Φ Φ' : RawConstellation signature) : Prop :=
  ∀ k, (Φ k).isSome → ∃ ν : VariablePermutation, ∀ ℓ, HoldsSite Φ (placedSign Θ) k ℓ →
    leafPayload Φ' (placedSign Θ) ℓ = Term.rename ν.forward (leafPayload Φ (placedSign Θ) ℓ)

end Shape

open Classical

/-! ## The erased side -/

section Side

/-- **A shaped side over `Θ`**: what erasing the plain rays leaves of an admissible-shaped
constellation. The model's `VariableSide` without (b) and (e). -/
structure ShapedSide (Θ : Placement) (Ψ : RawConstellation signature) : Prop where
  /-- Its support is finite. -/
  support : ∃ N, Ψ.SupportBelow N
  /-- Every ray is a site ray of the members' sign at a leaf, at most one at each leaf. -/
  side : VehicleSide Ψ (placedSites Θ) (placedSign Θ)
  /-- Every leaf is held. -/
  cover : ∀ ℓ, placedSites Θ ℓ → ∃ k, HoldsSite Ψ (placedSign Θ) k ℓ
  /-- Every star holds a leaf. -/
  holds : ∀ k, (Ψ k).isSome → ∃ ℓ, HoldsSite Ψ (placedSign Θ) k ℓ

variable {Θ : Placement} {Φ Ψ : RawConstellation signature}

/-- **Uniqueness at a site survives a change of presentation.** -/
theorem atMostOneRayPerSite_of_presentationEquiv {s : StableSite → Bool}
    (h : AtMostOneRayPerSite Φ s) (e : Φ.PresentationEquiv Ψ) : AtMostOneRayPerSite Ψ s := by
  obtain ⟨κ, β, π, -, -, hb, -⟩ := presentationEquiv_refMap e
  refine ⟨fun {ℓ k₁ p₁ k₂ p₂ w₁ w₂} h₁ h₂ => ?_⟩
  obtain ⟨k, p, rfl, rfl, hr⟩ := hb h₁
  obtain ⟨k', p', rfl, rfl, hr'⟩ := hb h₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.eq (t := Term.rename (π k).backward w₁)
    (t' := Term.rename (π k').backward w₂) hr hr')
  rfl

/-- **Uniqueness at a site survives the erasure of the plain rays**: the erasure is a truncation of
the sorted stars, which are a change of presentation. -/
theorem atMostOneRayPerSite_erasePlain {s : StableSite → Bool} (h : AtMostOneRayPerSite Φ s) :
    AtMostOneRayPerSite (erasePlain Φ) s := by
  have hs := atMostOneRayPerSite_of_presentationEquiv h (sortRaysEquiv (fun t => ¬ PlainTerm t) Φ)
  have ht := truncation_keepRays (S := selectStable) not_selected_of_not_not_plain Φ
  exact ⟨fun h₁ h₂ => hs.eq (ht.sub h₁) (ht.sub h₂)⟩

/-- **A ray of the erasure** is a ray of `Φ` that is not plain. -/
theorem rayRef_erasePlain {k p : Nat} {x : Term signature} (h : (erasePlain Φ).rayRef k p = some x) :
    ¬ PlainTerm x ∧ ∃ q, Φ.rayRef k q = some x :=
  rayRef_keepRays h

/-- **The erasure holds the leaves that `Φ` holds, star by star.** -/
theorem holdsSite_erasePlain_iff {s : StableSite → Bool} {k : Nat} {ℓ : StableSite} :
    HoldsSite (erasePlain Φ) s k ℓ ↔ HoldsSite Φ s k ℓ := by
  constructor
  · rintro ⟨p, t, hp⟩
    obtain ⟨-, q, hq⟩ := rayRef_erasePlain hp
    exact ⟨q, t, hq⟩
  · rintro ⟨q, t, hq⟩
    obtain ⟨p, hp⟩ := rayRef_keepRays_of (P := fun t => ¬ PlainTerm t) hq siteRay_not_plain
    exact ⟨p, t, hp⟩

/-- **The erasure has the star partition of `Φ`.** -/
theorem starPartition_erasePlain (s : StableSite → Bool) :
    starPartition (erasePlain Φ) s = starPartition Φ s := by
  funext x y
  apply propext
  simp only [starPartition, holdsSite_erasePlain_iff]

/-- **The payload at a leaf**, read off a ray there. -/
theorem leafPayload_eq {s : StableSite → Bool} (hu : AtMostOneRayPerSite Φ s) {k p : Nat}
    {ℓ : StableSite} {t : Term signature} (h : Φ.rayRef k p = some (siteRay (s ℓ) ℓ t)) :
    leafPayload Φ s ℓ = t := by
  have hspec : ∃ k p, Φ.rayRef k p = some (siteRay (s ℓ) ℓ (leafPayload Φ s ℓ)) :=
    Classical.epsilon_spec (p := fun t => ∃ k p, Φ.rayRef k p = some (siteRay (s ℓ) ℓ t))
      ⟨t, k, p, h⟩
  obtain ⟨k', p', h'⟩ := hspec
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu.eq h' h)
  exact (siteRay_inj (Option.some.inj (h'.symm.trans h))).2.2

/-- **The payload at a held leaf is that of the ray there.** -/
theorem leafPayload_spec {s : StableSite → Bool} (hu : AtMostOneRayPerSite Φ s) {k : Nat}
    {ℓ : StableSite} (h : HoldsSite Φ s k ℓ) :
    ∃ p, Φ.rayRef k p = some (siteRay (s ℓ) ℓ (leafPayload Φ s ℓ)) := by
  obtain ⟨p, t, hp⟩ := h
  exact ⟨p, by rw [leafPayload_eq hu hp]; exact hp⟩

/-- **The erasure has the payloads of `Φ`.** -/
theorem leafPayload_erasePlain {s : StableSite → Bool} (hu : AtMostOneRayPerSite Φ s)
    {ℓ : StableSite} (h : ∃ k, HoldsSite Φ s k ℓ) :
    leafPayload (erasePlain Φ) s ℓ = leafPayload Φ s ℓ := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨q, hq⟩ := leafPayload_spec hu hk
  obtain ⟨p, hp⟩ := rayRef_keepRays_of (P := fun t => ¬ PlainTerm t) hq siteRay_not_plain
  exact leafPayload_eq (atMostOneRayPerSite_erasePlain hu) hp

/-- **The erased side of an admissible-shaped constellation.** -/
theorem AdmissibleShaped.erase (h : AdmissibleShaped Θ Φ) : ShapedSide Θ (erasePlain Φ) where
  support := by
    obtain ⟨N, hN⟩ := h.support
    exact ⟨N, fun k hk => hN k (by rwa [isSome_erasePlain] at hk)⟩
  side := by
    refine ⟨fun {k p x} hx => ?_, fun h₁ h₂ => (atMostOneRayPerSite_erasePlain h.uniq).eq h₁ h₂⟩
    obtain ⟨hnp, q, hq⟩ := rayRef_erasePlain hx
    rcases h.located _ _ _ hq with ⟨b, ℓ, w, hℓ, hw, rfl⟩ | hpl
    · exact ⟨ℓ, w, hℓ, hw, by rw [h.sign hq]⟩
    · exact absurd hpl hnp
  cover ℓ hℓ := by
    obtain ⟨k, hk⟩ := h.cover ℓ hℓ
    exact ⟨k, holdsSite_erasePlain_iff.mpr hk⟩
  holds k hk := by
    obtain ⟨ℓ, hℓ⟩ := h.holds k (by rwa [isSome_erasePlain] at hk)
    exact ⟨ℓ, holdsSite_erasePlain_iff.mpr hℓ⟩

/-- **D's note**: an admissible arrow over a nonempty placement is admissible-shaped. -/
theorem admissibleShaped_of_isAdmissibleArrow (hne : Θ ≠ []) (h : IsAdmissibleArrow Θ Φ) :
    AdmissibleShaped Θ Φ where
  support := h.arrow.mem.1.1.1
  located := h.arrow.mem.1.2
  sign hx := (sign_of_admissible h.arrow.apart h hx).1
  uniq := placed_atMostOneRayPerSite h.arrow.apart h.arrow.mem
  cover ℓ hℓ := by
    obtain ⟨c, hc, hcℓ⟩ := hℓ
    have hsign := placedSign_eq_leafSign h.arrow.apart hc hcℓ
    obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route c.1 c.2).mp hcℓ
    obtain ⟨-, k, ⟨p, t, hk⟩, -⟩ :=
      leafCoverage_iff_starPartition.mp ((h.admissible c hc).complete π hπ)
    exact ⟨k, p, t, by rw [hsign]; exact hk⟩
  holds k hk := placed_holdsSite h.arrow.apart hne h.arrow.mem hk

/-- **A site held by a shaped side is a leaf.** -/
theorem ShapedSide.holds_site (hv : ShapedSide Θ Ψ) {k : Nat} {ℓ : StableSite}
    (h : HoldsSite Ψ (placedSign Θ) k ℓ) : placedSites Θ ℓ :=
  let ⟨_, _, hp⟩ := h
  (hv.side.rayRef_siteRay hp).2.1

/-- **The domain of a shaped side's star partition is the leaves**: a site is in the domain of
`starPartition V (placedSign Θ)` exactly when it is a leaf of `Θ`. Moved here unchanged from
`LocalisedStellar.AdmissibleSeparation` by PR E4 of the R00 promotion (#58, C3). -/
theorem ShapedSide.dom {V : RawConstellation signature} (hv : ShapedSide Θ V) :
    ∀ ℓ, starPartition V (placedSign Θ) ℓ ℓ ↔ placedSites Θ ℓ :=
  fun ℓ => ⟨fun ⟨_, h, _⟩ => hv.holds_site h, fun h => let ⟨k, hk⟩ := hv.cover ℓ h; ⟨k, hk, hk⟩⟩

/-- **A site held by an admissible-shaped constellation is a leaf.** -/
theorem AdmissibleShaped.holds_site (h : AdmissibleShaped Θ Φ) {k : Nat} {ℓ : StableSite}
    (hk : HoldsSite Φ (placedSign Θ) k ℓ) : placedSites Θ ℓ :=
  h.erase.holds_site (holdsSite_erasePlain_iff.mpr hk)

end Side

/-! ## `~E` on admissible-shaped constellations is presentation equivalence of the erasures -/

section Presentation

variable {Θ : Placement} {Φ Φ' : RawConstellation signature}

/-- **The erasure has no plain ray**, so forgetting the sites of plain rays leaves it unchanged. -/
theorem mapRays_forgetSite_erasePlain (Φ : RawConstellation signature) :
    (erasePlain Φ).mapRays forgetSite = erasePlain Φ :=
  TranscendentalSyntax.MLL.mapRays_eq_self fun r =>
    forgetSite_of_not_plain (rayRef_erasePlain r.rayRef_eq).1

/-- **`~E` is presentation equivalence of the erasures.** -/
theorem erasedEquivalent_iff_presentationEquivalent :
    ErasedEquivalent Φ Φ' ↔ (erasePlain Φ).PresentationEquivalent (erasePlain Φ') := by
  show (PlainSiteEquivalent _ _) ↔ _
  unfold PlainSiteEquivalent
  rw [mapRays_forgetSite_erasePlain, mapRays_forgetSite_erasePlain]

/-- **Fact 0, `(⇒)`.** -/
theorem blocks_of_erasedEquivalent (h₁ : AdmissibleShaped Θ Φ) (h₂ : AdmissibleShaped Θ Φ')
    (h : ErasedEquivalent Φ Φ') :
    starPartition Φ (placedSign Θ) = starPartition Φ' (placedSign Θ) ∧ LeafPayloadsVariant Θ Φ Φ' := by
  have he := erasedEquivalent_iff_presentationEquivalent.mp h
  refine ⟨?_, fun k _ => ?_⟩
  · rw [← starPartition_erasePlain (Φ := Φ), ← starPartition_erasePlain (Φ := Φ')]
    exact (starPartition_presentationEquivalent he _).symm
  · obtain ⟨e⟩ := he
    obtain ⟨κ, β, π, hf, -, -, -⟩ := presentationEquiv_refMap e
    refine ⟨π k, fun ℓ hℓ => ?_⟩
    obtain ⟨q, hq⟩ := leafPayload_spec h₁.uniq hℓ
    obtain ⟨p, hp⟩ := rayRef_keepRays_of (P := fun t => ¬ PlainTerm t) hq siteRay_not_plain
    have h' := hf hp
    rw [rename_siteRay] at h'
    have e₂ := leafPayload_eq (atMostOneRayPerSite_erasePlain h₂.uniq) h'
    rw [leafPayload_erasePlain h₂.uniq (h₂.cover ℓ (h₁.holds_site hℓ))] at e₂
    exact e₂

end Presentation

/-! ## Equal partitions and variant blocks give an equivalence of presentations -/

section Construction

variable {Θ : Placement} {Ψ Ψ' : RawConstellation signature}

/-- **The leaf of the ray at a position of a star**, chosen. -/
noncomputable def shapeLeaf (Ψ : RawConstellation signature) (o : Ψ.Occurrence)
    (i : Fin (Ψ.starAt o).1) : StableSite :=
  Classical.epsilon fun ℓ => ∃ b t, (Ψ.starAt o).2 i = siteRay b ℓ t

/-- **The payload of the ray at a position of a star**, chosen, with the witness `X` given
explicitly. -/
noncomputable def shapePay (Ψ : RawConstellation signature) (o : Ψ.Occurrence)
    (i : Fin (Ψ.starAt o).1) : Term signature :=
  @Classical.epsilon _ ⟨X⟩ fun t => ∃ b, (Ψ.starAt o).2 i = siteRay b (shapeLeaf Ψ o i) t

theorem starAt_eq_shape (hv : ShapedSide Θ Ψ) (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    (Ψ.starAt o).2 i =
      siteRay (placedSign Θ (shapeLeaf Ψ o i)) (shapeLeaf Ψ o i) (shapePay Ψ o i) := by
  have hr := rayRef_starAt o i
  obtain ⟨ℓ, w, -, -, e⟩ := hv.side.isSiteRay hr
  have h₁ : ∃ b t, (Ψ.starAt o).2 i = siteRay b (shapeLeaf Ψ o i) t :=
    Classical.epsilon_spec (p := fun ℓ => ∃ b t, (Ψ.starAt o).2 i = siteRay b ℓ t) ⟨ℓ, _, w, e⟩
  obtain ⟨b₁, t₁, e₁⟩ := h₁
  have h₂ : ∃ b, (Ψ.starAt o).2 i = siteRay b (shapeLeaf Ψ o i) (shapePay Ψ o i) :=
    Classical.epsilon_spec
      (p := fun t => ∃ b, (Ψ.starAt o).2 i = siteRay b (shapeLeaf Ψ o i) t) ⟨t₁, b₁, e₁⟩
  obtain ⟨b₂, e₂⟩ := h₂
  have hs := (hv.side.rayRef_siteRay (hr.trans (congrArg some e₂))).2.2
  rw [e₂, hs]

theorem rayRef_shape (hv : ShapedSide Θ Ψ) (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    Ψ.rayRef o.val i.val =
      some (siteRay (placedSign Θ (shapeLeaf Ψ o i)) (shapeLeaf Ψ o i) (shapePay Ψ o i)) :=
  (rayRef_starAt o i).trans (congrArg some (starAt_eq_shape hv o i))

theorem holds_shapeLeaf (hv : ShapedSide Θ Ψ) (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    HoldsSite Ψ (placedSign Θ) o.val (shapeLeaf Ψ o i) :=
  ⟨i.val, _, rayRef_shape hv o i⟩

/-- **The payload of a position is the payload at its leaf.** -/
theorem shapePay_eq (hv : ShapedSide Θ Ψ) (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    shapePay Ψ o i = leafPayload Ψ (placedSign Θ) (shapeLeaf Ψ o i) :=
  (leafPayload_eq ⟨hv.side.uniq⟩ (rayRef_shape hv o i)).symm

/-- **The leaf of the ray at the position of a leaf is that leaf.** -/
theorem shapeLeaf_posOfLeaf (hv : ShapedSide Θ Ψ) {o : Ψ.Occurrence} {ℓ : StableSite}
    (h : HoldsSite Ψ (placedSign Θ) o.val ℓ) :
    shapeLeaf Ψ o ⟨posOfLeaf Ψ (placedSign Θ) o.val ℓ, posOfLeaf_lt h⟩ = ℓ := by
  obtain ⟨t, ht⟩ := posOfLeaf_spec h
  have e := (rayRef_shape hv o ⟨_, posOfLeaf_lt h⟩).symm.trans ht
  exact (siteRay_inj (Option.some.inj e)).2.1

/-- **The position of the leaf of a position is that position.** -/
theorem posOfLeaf_shapeLeaf (hv : ShapedSide Θ Ψ) (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    posOfLeaf Ψ (placedSign Θ) o.val (shapeLeaf Ψ o i) = i.val := by
  obtain ⟨t, ht⟩ := posOfLeaf_spec (holds_shapeLeaf hv o i)
  have e := hv.side.uniq ht (rayRef_shape hv o i)
  simp only [Prod.mk.injEq] at e
  exact e.2

/-- **The star of `Ψ'` holding a chosen leaf of a star of `Ψ`.** -/
noncomputable def shapeTransfer (hv : ShapedSide Θ Ψ) (hv' : ShapedSide Θ Ψ')
    (o : Ψ.Occurrence) : Ψ'.Occurrence :=
  ⟨Classical.choose
      (hv'.cover _ (hv.holds_site (Classical.choose_spec (hv.holds o.val o.property)))),
    holds_isSome (Classical.choose_spec
      (hv'.cover _ (hv.holds_site (Classical.choose_spec (hv.holds o.val o.property)))))⟩

variable (hv : ShapedSide Θ Ψ) (hv' : ShapedSide Θ Ψ')
  (hP : starPartition Ψ (placedSign Θ) = starPartition Ψ' (placedSign Θ))

include hP in
/-- **The transferred star holds every leaf of the star**, with equal star partitions. -/
theorem holds_shapeTransfer {o : Ψ.Occurrence} {ℓ : StableSite}
    (h : HoldsSite Ψ (placedSign Θ) o.val ℓ) :
    HoldsSite Ψ' (placedSign Θ) (shapeTransfer hv hv' o).val ℓ := by
  have hℓ := Classical.choose_spec (hv.holds o.val o.property)
  have hc := Classical.choose_spec (hv'.cover _ (hv.holds_site hℓ))
  have hpart :
      starPartition Ψ' (placedSign Θ) ℓ (Classical.choose (hv.holds o.val o.property)) := by
    rw [← hP]
    exact ⟨o.val, h, hℓ⟩
  obtain ⟨k, h₁, h₂⟩ := hpart
  have e := AtMostOneRayPerSite.star_eq ⟨hv'.side.uniq⟩ h₂ hc
  have e' : (shapeTransfer hv hv' o).val = Classical.choose (hv'.cover _ (hv.holds_site hℓ)) := rfl
  rw [e', ← e]
  exact h₁

include hP in
theorem shapeTransfer_shapeTransfer (o : Ψ.Occurrence) :
    shapeTransfer hv' hv (shapeTransfer hv hv' o) = o := by
  obtain ⟨ℓ, hℓ⟩ := hv.holds o.val o.property
  have h₁ := holds_shapeTransfer hv hv' hP hℓ
  have h₂ := holds_shapeTransfer hv' hv hP.symm h₁
  exact Subtype.ext (AtMostOneRayPerSite.star_eq ⟨hv.side.uniq⟩ h₂ hℓ)

include hP in
theorem holds_of_shapeTransfer {o : Ψ.Occurrence} {ℓ : StableSite}
    (h : HoldsSite Ψ' (placedSign Θ) (shapeTransfer hv hv' o).val ℓ) :
    HoldsSite Ψ (placedSign Θ) o.val ℓ := by
  have h' := holds_shapeTransfer hv' hv hP.symm h
  rwa [shapeTransfer_shapeTransfer hv hv' hP] at h'

/-- **The stars, matched by their leaves.** -/
noncomputable def shapeOccBij : IndexBijection Ψ.Occurrence Ψ'.Occurrence where
  forward := shapeTransfer hv hv'
  backward := shapeTransfer hv' hv
  leftInv := shapeTransfer_shapeTransfer hv hv' hP
  rightInv := shapeTransfer_shapeTransfer hv' hv hP.symm

/-- **The rays of matched stars, matched by their leaves.** -/
noncomputable def shapeRayBij (o : Ψ.Occurrence) :
    IndexBijection (Fin (Ψ.starAt o).1) (Fin (Ψ'.starAt (shapeTransfer hv hv' o)).1) where
  forward i := ⟨posOfLeaf Ψ' (placedSign Θ) (shapeTransfer hv hv' o).val (shapeLeaf Ψ o i),
    posOfLeaf_lt (holds_shapeTransfer hv hv' hP (holds_shapeLeaf hv o i))⟩
  backward j := ⟨posOfLeaf Ψ (placedSign Θ) o.val (shapeLeaf Ψ' (shapeTransfer hv hv' o) j),
    posOfLeaf_lt (holds_of_shapeTransfer hv hv' hP (holds_shapeLeaf hv' _ j))⟩
  leftInv i := by
    apply Fin.ext
    simp only
    rw [shapeLeaf_posOfLeaf hv' (holds_shapeTransfer hv hv' hP (holds_shapeLeaf hv o i))]
    exact posOfLeaf_shapeLeaf hv o i
  rightInv j := by
    apply Fin.ext
    simp only
    rw [shapeLeaf_posOfLeaf hv (holds_of_shapeTransfer hv hv' hP (holds_shapeLeaf hv' _ j))]
    exact posOfLeaf_shapeLeaf hv' _ j

theorem shapeLeaf_shapeRayBij (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    shapeLeaf Ψ' (shapeTransfer hv hv' o) ((shapeRayBij hv hv' hP o).forward i) =
      shapeLeaf Ψ o i :=
  shapeLeaf_posOfLeaf hv' (holds_shapeTransfer hv hv' hP (holds_shapeLeaf hv o i))

variable {hv hv' hP} in
/-- **Matched stars are variants**: the rays matched by their leaves, the variables by the
permutation of the block. -/
noncomputable def shapeStarVariant (hB : LeafPayloadsVariant Θ Ψ Ψ') (o : Ψ.Occurrence) :
    (Ψ.starAt o).VariantMap (Ψ'.starAt (shapeTransfer hv hv' o)) where
  rays := shapeRayBij hv hv' hP o
  permutation := Classical.choose (hB o.val o.property)
  maps i := by
    rw [starAt_eq_shape hv o i, starAt_eq_shape hv' _ ((shapeRayBij hv hv' hP o).forward i),
      shapeLeaf_shapeRayBij, rename_siteRay, shapePay_eq hv, shapePay_eq hv',
      shapeLeaf_shapeRayBij]
    congr 1
    exact (Classical.choose_spec (hB o.val o.property) _ (holds_shapeLeaf hv o i)).symm

include hv hv' hP in
/-- **Equal star partitions and variant blocks give an equivalence of presentations.** -/
theorem presentationEquivalent_of_blocks (hB : LeafPayloadsVariant Θ Ψ Ψ') :
    Ψ.PresentationEquivalent Ψ' :=
  ⟨⟨shapeOccBij hv hv' hP, shapeStarVariant (hv := hv) (hv' := hv') (hP := hP) hB⟩⟩

end Construction

/-! ## Fact 0 -/

section Fact0

variable {Θ : Placement} {Φ₁ Φ₂ : RawConstellation signature}

/-- **Variant blocks pass to the erasures.** -/
theorem leafPayloadsVariant_erasePlain (h₁ : AdmissibleShaped Θ Φ₁) (h₂ : AdmissibleShaped Θ Φ₂)
    (hB : LeafPayloadsVariant Θ Φ₁ Φ₂) : LeafPayloadsVariant Θ (erasePlain Φ₁) (erasePlain Φ₂) := by
  intro k hk
  obtain ⟨ν, hν⟩ := hB k (by rwa [isSome_erasePlain] at hk)
  refine ⟨ν, fun ℓ hℓ => ?_⟩
  have hℓ' := holdsSite_erasePlain_iff.mp hℓ
  rw [leafPayload_erasePlain h₂.uniq (h₂.cover ℓ (h₁.holds_site hℓ')),
    leafPayload_erasePlain h₁.uniq ⟨k, hℓ'⟩]
  exact hν ℓ hℓ'

/-- **Fact 0** (agent D): on admissible-shaped constellations, `~E` is equality of the star
partitions with variant payload tuples, block by block. -/
theorem erasedEquivalent_iff_blocks (h₁ : AdmissibleShaped Θ Φ₁) (h₂ : AdmissibleShaped Θ Φ₂) :
    ErasedEquivalent Φ₁ Φ₂ ↔
      starPartition Φ₁ (placedSign Θ) = starPartition Φ₂ (placedSign Θ) ∧
        LeafPayloadsVariant Θ Φ₁ Φ₂ := by
  refine ⟨blocks_of_erasedEquivalent h₁ h₂, fun ⟨hP, hB⟩ => ?_⟩
  have hP' : starPartition (erasePlain Φ₁) (placedSign Θ) =
      starPartition (erasePlain Φ₂) (placedSign Θ) := by
    rw [starPartition_erasePlain, starPartition_erasePlain, hP]
  exact (erasedEquivalent_erasePlain Φ₁).trans
    ((ErasedEquivalent.of_equivalent (presentationEquivalent_of_blocks h₁.erase h₂.erase hP'
      (leafPayloadsVariant_erasePlain h₁ h₂ hB))).trans (erasedEquivalent_erasePlain Φ₂).symm)

end Fact0

end TranscendentalSyntax.MLL.LocalisedStellar
