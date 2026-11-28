import Experiments.LocalisedStellar.HubTests
import Experiments.LocalisedStellar.InstanceTerms

/-!
# The localised stellar model: Theorem D2, pass/fail separation of admissible-shaped constellations

**Theorem D2** (`erasedEquivalent_iff_orthogonal_shaped`, `separated_both_ways`). Over any
placement `Θ`, whose leaves are its sites `L = placedSites Θ`, two admissible-shaped constellations
are `~E` exactly when every test of `𝒰ᵒ_L` is orthogonal to both or to neither; and when they are
not `~E`, some test of `𝒰ᵒ_L` is passed by the first and failed by the second, and another the
other way round (the `T₁` form). It holds for admissible arrows over a nonempty placement
(`admissibleArrow_separation`), which are admissible-shaped
(`admissibleShaped_of_isAdmissibleArrow`, `LocalisedStellar.AdmissibleShape`). It generalises M2.9
(`erasedEquivalent_iff_orthogonal`, `LocalisedStellar.ErasedSeparation`), stated for sign-tested
members over a nonempty apart placement.

In the localised stellar model ((V0) in #58, C3), in its regime R00. Like the rest of the model,
this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c)
stays the established reconstruction in the main library.

**The headlines**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, each with its
exact hypotheses. A test `T` is one of `𝒰ᵒ_L` when `Universe (placedSites Θ) T`, and `Φ` passes it
when `Orthogonal (placedSites Θ) T Φ`. In the first three, the placement `Θ` and the
constellations `Φ₁` and `Φ₂` are implicit and arbitrary: no apartness (`PlacedApart`) and no
nonemptiness is asked.
- `erasedEquivalent_iff_orthogonal_shaped`, D2 (a). Hypotheses: `h₁ : AdmissibleShaped Θ Φ₁` and
  `h₂ : AdmissibleShaped Θ Φ₂`. Conclusion: `ErasedEquivalent Φ₁ Φ₂ ↔ ∀ T, Universe (placedSites Θ)
  T → (Orthogonal (placedSites Θ) T Φ₁ ↔ Orthogonal (placedSites Θ) T Φ₂)`.
- `separated_both_ways`, D2 (b), the `T₁` form. Hypotheses: `h₁`, `h₂` as above and
  `hE : ¬ ErasedEquivalent Φ₁ Φ₂`. Conclusion: a test of `𝒰ᵒ_L` that `Φ₁` passes and `Φ₂` fails,
  and one that `Φ₂` passes and `Φ₁` fails. No count of stars is asked.
- `exists_test_of_not_erasedEquivalent`, the separating test. Hypotheses: `h₁`, `h₂` and `hE` as
  above. Conclusion: `∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T Φ₂ ∧
  ¬ Orthogonal (placedSites Θ) T Φ₁`.
- `admissibleArrow_separation`, the corollary for admissible arrows, stated with explicit binders:
  for all `Θ`, `Φ₁` and `Φ₂`, if `Θ ≠ []`, `IsAdmissibleArrow Θ Φ₁` and `IsAdmissibleArrow Θ Φ₂`,
  then D2 (a), and the two tests of D2 (b) under `¬ ErasedEquivalent Φ₁ Φ₂`.
- D's own formulations (issuecomment-7224838632; §3.1 of D's report), kept as corollaries, with
  explicit binders:
  - `erasedEquivalent_iff_orthogonal_apart`, D2 (a): for all `Θ`, `Φ₁` and `Φ₂`, if
    `PlacedApart Θ`, `Θ ≠ []`, `AdmissibleShaped Θ Φ₁` and `AdmissibleShaped Θ Φ₂`, then D2 (a);
  - `separated_both_ways_starCount`, D2 (b): for all `Θ`, `Φ₁`, `Φ₂` and `M`, if `PlacedApart Θ`,
    `Θ ≠ []`, `AdmissibleShaped Θ Φ₁`, `AdmissibleShaped Θ Φ₂`, `Φ₁.SupportBelow M`,
    `Φ₂.SupportBelow M`, `starCount M Φ₁ = starCount M Φ₂` and `¬ ErasedEquivalent Φ₁ Φ₂`, then
    the two tests.

  Their apartness, nonemptiness, bounds and equal count of stars are not used: they are the first
  two headlines with surplus hypotheses.

**D2 needs fewer hypotheses than D used.** D2 (a) and (b) hold over any placement, and (b) needs no
equal count of stars. D used the count only so that neither star partition refines the other; when
one strictly refines the other, case (δ) below separates in the remaining direction.

**The separating test** (`exists_test_of_not_erasedEquivalent`): for `Φ₁ ≁E Φ₂`, a test of `𝒰ᵒ_L`
that `Φ₂` passes and `Φ₁` fails. The proof works on the erasures of the plain rays, which
orthogonality does not tell apart from the constellations (the model's `orthogonal_erasePlain_iff`).
With `P₁` and `P₂` the star partitions, and `t` and `t′` the payload tuples of `Φ₁` and `Φ₂` on a
block, the cases, each a hub test (`LocalisedStellar.HubTests`):
- **(α) `P₁ a b` and not `P₂ a b`** (`exists_test_alpha`): the hub of `P₂`'s transversal through
  `a` and `b` (M2.9's `transversalSites`), with fresh variables (D's case α, M2.9's case 1). `Φ₂`
  gives a tree; `Φ₁` a double link.
- **(δ) `P₁ ⊊ P₂`** (`exists_test_delta`): the hub of a transversal of `P₂` through `a`
  (`transversalAt`, `hubPart`), where `P₂ a b` and not `P₁ a b`. `Φ₂` gives a tree; in `Φ₁`, the
  star of `b` meets no hub ray and is cut off, so the union is not connected and has not exactly one
  class. **New:** D's case α asks for equal star counts so that neither partition refines the
  other; this test needs none.
- **(H3) `P₁ = P₂`, and at a leaf `ℓ₀` of a block, `t ℓ₀` is not an instance of `t′ ℓ₀`**
  (`exists_test_extra`): the hub with fresh variables and one extra ray `∓ℓ₀(g)`, with `g` a
  generic ground instance of `t ℓ₀`. `Φ₁`'s ray at `ℓ₀` has two partners, so `Φ₁ ⊎ T` leaves
  `𝒰ᵒ_L`; `Φ₂`'s does not link `g` (Lemma G), and the extra ray changes no class (a link
  correspondence, `hub_extra_linkCorrespondence`). **Replaces D's H3 trick**, which put a ray of
  the members' sign in the hub and a pendant beside it.
- **(γ) at a leaf `ℓ₀`, `t′ ℓ₀` is not an instance of `t ℓ₀`** (`exists_test_gamma`): the ground
  `t′ ℓ₀ θ` at `ℓ₀` alone. `Φ₂` gives a solved tree; `Φ₁`'s link at `ℓ₀` is missing, a bridge of
  the tree, so not every star reaches every star (the main library's
  `DependencyAcyclic.not_linkReach_of_omitted_link`). D's case γ.
- **(β) every coordinate an instance of the other, and `t′` not jointly an instance of `t`**
  (`exists_test_beta`): the ground `t′θ` on the block. `Φ₂` gives a solved tree; `Φ₁` no class
  (Lemma G). D's case β.
- **(flip) `t′` jointly an instance of `t`, not conversely** (`exists_test_flip`): `blank ⊎` the
  hub with the ground `tθ` on the block. `Φ₁ ⊎` the hub is a solved tree, so with the blank two
  classes; `Φ₂ ⊎` the hub has no class (Lemma G), so with the blank exactly one. **Replaces D's
  cycle trick**, which needed a component with no class beside one with a single class.

By Fact 0 (`erasedEquivalent_iff_blocks`, `LocalisedStellar.AdmissibleShape`), with mutual
instances being variants (`variantOn_of_instanceOn`, `LocalisedStellar.InstanceTerms`), the cases
are exhaustive. D2 (a)'s other direction is the invariance of orthogonality under `~E` (the model's
`orthogonal_erasedEquivalent_iff`), and the `T₁` form is the separating test applied both ways.

**The supporting results.** The transversal through one leaf (`transversalAt`) and its hub partition
(`hubPart`), a tree with the side's partition (`tree_hubPart`); the facts about shaped sides
(`ShapedSide.isPart`, `.dom`, `.payload_plain`, `.payload_plain'`, `.exists_star`, `.located`);
the hub with fresh variables (`varPay`) and its verdicts (`orthogonal_varHub`,
`not_orthogonal_varHub_of_doubleLink`, `not_orthogonal_varHub_of_not_connected`); the extra ray
(`hubTree_extra_rayRef`, `frame_extra_rayRef`, `not_dual_extra`, `hub_extra_linkCorrespondence`);
the hub with ground payloads on a block (`groundPay`, `freezeAt`, `block_linksSolved`,
`orthogonal_block`); the blank (`orthogonal_blank_of_noClass`, `noClass_of_orthogonal_blank`,
`blank_hub_universe`); and Lemma G at one coordinate (`unifiable_freezeTerm_iff`).

**Source contract.** The localised stellar model of `LocalisedStellar.Core`, whose header states
its contract in full, in the regime R00: intrinsic polarity, the one-class pole, H3 and static
saturation, under the hypotheses H1–H4. It works on the library's ray-injective execution (ES2022
Def 2.27 read through ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct
saturated classes. Theorem D2's contract: any placement, with no apartness and no nonemptiness;
admissible-shaped constellations; tests drawn from the universe `𝒰ᵒ_L`, the linear base located at
the leaves (`Universe (placedSites Θ)`); orthogonality `Orthogonal`, the union in `𝒰ᵒ_L` with
exactly one correct saturated class, for the site colours; and `~E`, `ErasedEquivalent`, the
equality up to presentation of the erasures of the plain rays. D's weaker formulations follow, as
the two kept corollaries, and the corollary for admissible arrows asks for a nonempty placement. No
most general unifiers are used: no `hMGU` appears.

**What is not claimed.**
- Anything about constellations that are not admissible-shaped. Off the admissible sector,
  pass/fail does not separate up to `~E`: agent D's shadow lemma and example, by hand
  (issuecomment-7224838632, §1), which are not formalised here.
- Anything about other regimes: R00 is one of the regimes investigated (R00, R10, R01 and R11;
  `docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
  interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus
  without qualification.
- ES2022 Def 5.1's orthogonalities: `Orthogonal` is the model's relative one-class orthogonality,
  not ES2022's, which takes orthogonals among all constellations with all colours.
- Anything about composites: these are facts about two constellations over one placement. That
  `~E` is a congruence for composition (D's D3) is not stated here.
- A result of the sources: D2 is new mathematics from #58's research.

**The public surface.** The six headlines above and the supporting results, all public, as the
promotion's map keeps them: `transversalAt`, `transversalAt_site`, `exists_transversalAt`,
`transversalAt_unique`, `hubPart`, `leafPart_hubPart`, `tree_hubPart`, `ShapedSide.isPart`,
`ShapedSide.dom`, `ShapedSide.payload_plain`, `ShapedSide.payload_plain'`, `ShapedSide.exists_star`,
`varPay`, `unifiable_var_right`, `varPay_plain`, `varHub_linksSolved`, `varHub_siteMatched`,
`orthogonal_varHub`, `not_orthogonal_varHub_of_doubleLink`,
`not_orthogonal_varHub_of_not_connected`,
`ShapedSide.located`, `located_frame`, `hubTree_extra_rayRef`, `frame_extra_rayRef`,
`not_dual_extra`, `hub_extra_linkCorrespondence`, `exists_test_alpha`, `exists_test_delta`,
`exists_test_extra`, `groundPay`, `groundPay_of_mem`, `groundPay_of_not_mem`, `groundPay_plain`,
`groundPay_cases`, `mem_of_ground`, `unifiable_groundPay`, `freezeAt`, `block_linksSolved`,
`orthogonal_block`, `orthogonal_blank_of_noClass`, `noClass_of_orthogonal_blank`,
`blank_hub_universe`, `holds_iff_of_partition`, `exists_test_gamma`, `exists_test_beta`,
`exists_test_flip` and `unifiable_freezeTerm_iff`. No declaration of the module is private.

**Its place.** An experimental alternative (role X), in `Experiments`, as the rest of the model.

**The records** (#58). Theorem D2 is agent D's, by hand (issuecomment-7224838632, §1; §3.1 of D's
report), checked there by computation on 4,780 pairs, in both directions. Agent L1 proved it in
Lean, in a stronger form than D stated it: over any placement, and with no count of stars
(issuecomment-7227598704). It generalises M2.9 (issuecomment-7202126526). Review 32
(issuecomment-7235747978) decided to promote the R00 results; agent PP's package
(issuecomment-7236523004), review 33 (issuecomment-7236752909) and PP's addendum
(issuecomment-7237456343) set their names and contracts.

**Changes from the research proofs.** 53 of the 55 declarations of the probe
`Probe/AdmissibleSeparation.lean` of branch `research/c3-r00-products` at 408998d (blob 6e2ced2,
last changed in e88344e), with their statements and proofs unchanged but for the names: the probe's
namespace `MLL.ProbeR00` is the model's, `MLL.LocalisedStellar`; the probe's `payloadAt`,
`BlocksVariant` and `freeze` are `leafPayload`, `LeafPayloadsVariant` and `freezeTerm`, in every
name made from them (`unifiable_freeze_iff` is `unifiable_freezeTerm_iff`); and the composition of
substitutions is the main library's `SourceDualDescent.subst_subst`, for the probe's copy.
- `d2_admissible` is `admissibleArrow_separation`, `d2a` is `erasedEquivalent_iff_orthogonal_apart`
  and `d2b` is `separated_both_ways_starCount`. Their statement propositions
  (`D2AdmissibleStatement`, `D2aStatement` and `D2bStatement`, of `Probe/R00Statements.lean`) are
  written out as their types, with the same binders, and are not ported.
- Not ported: `orthogonal_erase_iff`, which restated the model's `orthogonal_erasePlain_iff`
  (`LocalisedStellar.PlainRayErasure`), with the same binders; a comparison of type hashes with the
  main branch found it, and the proof uses the model's lemma. And `d2bStrong`, D2 (b) with
  apartness and no count, an intermediate step that `separated_both_ways` implies, with its
  statement `D2bStrongStatement`.

The module header is new. It keeps the probe's case analysis, and states each headline's exact
hypotheses: the probe's header said "for a nonempty apart placement", which only D's two
formulations ask. In the docstrings, the citations of D's report are shortened to the agent,
whose #58 record is above, and the probe's "main's" names the model or the main library.

**Imports.** The module imports `LocalisedStellar.HubTests`, which owns the hub tests, and
`LocalisedStellar.InstanceTerms`, which owns Lemma G, mutual instances and the generic ground
instance. Every other module that owns a declaration the proofs use is in their import closure, so
the build needs no other import: in the model, `AdmissibleShape` (the shape and Fact 0),
`ErasedSeparation` (M2.9's transversals and colour trees), `MemberCount` (`starCount`),
`Admissibility`, `ColourTests` (`blank_union_singleClass_iff`), `ErasureCongruence`,
`PlainRayErasure`, `Recognition`, `TestFrames`, `StarPartitions` and `Core`; in the main library,
the partitions of `PartitionOrthogonality`, the executions and dependency graphs below them, and
the terms.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart Tree Forest BlockPath Dom blockIndex siteOf siteOf_key canon
  canon_spec canon_eq rel_of_blockIndex blockIndex_eq forest_mono)

open Classical

/-! ## Transversals through a leaf -/

section Transversals

variable {Θ : Placement} {P : Part} {a : StableSite}

/-- **A transversal of `P` through `a`**: `a`, and the canonical member of every block of a leaf
that does not hold `a`. -/
def transversalAt (Θ : Placement) (P : Part) (a : StableSite) : StableSite → Prop :=
  fun x => x = a ∨ (placedSites Θ x ∧ canon P x = x ∧ ¬ P x a)

theorem transversalAt_site (ha : placedSites Θ a) {x : StableSite}
    (h : transversalAt Θ P a x) : placedSites Θ x := by
  rcases h with rfl | ⟨h, -⟩
  · exact ha
  · exact h

/-- **Every leaf's block meets the transversal.** -/
theorem exists_transversalAt (hP : IsPart P) (hdom : ∀ ℓ, P ℓ ℓ ↔ placedSites Θ ℓ)
    {z : StableSite} (hz : placedSites Θ z) : ∃ x, transversalAt Θ P a x ∧ P x z := by
  by_cases hza : P z a
  · exact ⟨a, .inl rfl, hP.symm hza⟩
  have hc : P (canon P z) z := canon_spec ((hdom z).mpr hz)
  exact ⟨canon P z, .inr ⟨(hdom _).mp (hP.left hc), canon_eq hP hc,
    fun h => hza (hP.trans (hP.symm hc) h)⟩, hc⟩

/-- **The transversal meets each block at most once.** -/
theorem transversalAt_unique (hP : IsPart P) {x y : StableSite} (hx : transversalAt Θ P a x)
    (hy : transversalAt Θ P a y) (hxy : P x y) : x = y := by
  rcases hx with rfl | ⟨-, hcx, hxa⟩ <;> rcases hy with rfl | ⟨-, hcy, hya⟩
  · rfl
  · exact absurd (hP.symm hxy) hya
  · exact absurd hxy hxa
  · rw [← hcx, ← hcy]
    exact canon_eq hP hxy

/-- **The hub partition of `P` through `a`**: the transversal as one block, every other leaf
alone. -/
def hubPart (Θ : Placement) (P : Part) (a : StableSite) : Part :=
  oneBlockPart Θ (transversalAt Θ P a)

theorem leafPart_hubPart (ha : placedSites Θ a) : LeafPart Θ (hubPart Θ P a) :=
  leafPart_oneBlockPart fun _ h => transversalAt_site ha h

/-- **`P` is a tree with its hub partition.** -/
theorem tree_hubPart {N : Nat} (hP : IsPart P) (hdom : ∀ ℓ, P ℓ ℓ ↔ placedSites Θ ℓ)
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) : Tree N P (hubPart Θ P a) :=
  tree_oneBlockPart hP hdom hN (fun _ hz => exists_transversalAt hP hdom hz)
    (fun _ _ hx hy hxy => transversalAt_unique hP hx hy hxy) ⟨a, .inl rfl⟩

end Transversals

/-! ## The star partition of a shaped side -/

section ShapedPartition

variable {Θ : Placement} {V : RawConstellation signature}

theorem ShapedSide.isPart (hv : ShapedSide Θ V) : IsPart (starPartition V (placedSign Θ)) :=
  isPart_starPartition ⟨hv.side.uniq⟩

theorem ShapedSide.dom (hv : ShapedSide Θ V) :
    ∀ ℓ, starPartition V (placedSign Θ) ℓ ℓ ↔ placedSites Θ ℓ :=
  fun ℓ => ⟨fun ⟨_, h, _⟩ => hv.holds_site h, fun h => let ⟨k, hk⟩ := hv.cover ℓ h; ⟨k, hk, hk⟩⟩

theorem ShapedSide.payload_plain (hv : ShapedSide Θ V) {k : Nat} {ℓ : StableSite}
    (h : HoldsSite V (placedSign Θ) k ℓ) : PlainTerm (leafPayload V (placedSign Θ) ℓ) := by
  obtain ⟨p, hp⟩ := leafPayload_spec ⟨hv.side.uniq⟩ h
  exact (hv.side.rayRef_siteRay hp).1

/-- **Every leaf has a plain payload.** -/
theorem ShapedSide.payload_plain' (hv : ShapedSide Θ V) {ℓ : StableSite}
    (h : placedSites Θ ℓ) : PlainTerm (leafPayload V (placedSign Θ) ℓ) :=
  let ⟨_, hk⟩ := hv.cover ℓ h
  hv.payload_plain hk

theorem ShapedSide.exists_star (hv : ShapedSide Θ V) {ℓ : StableSite} (h : placedSites Θ ℓ) :
    ∃ k, (V k).isSome :=
  let ⟨k, hk⟩ := hv.cover ℓ h
  ⟨k, holds_isSome hk⟩

end ShapedPartition

/-! ## The hub with fresh variables -/

section VarHub

variable {Θ : Placement} {Q : Part} {N : Nat} {V : RawConstellation signature}

/-- **Fresh variables**: the variable `ℓ.key` at each leaf `ℓ`. -/
def varPay : StableSite → Term signature := fun ℓ => .var ℓ.key

theorem unifiable_var_right (t : Term signature) (z : Nat) : Unifiable t (.var z) :=
  (unifiable_var z t).symm

variable (hQ : LeafPart Θ Q) (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)

theorem varPay_plain : ∀ ℓ, placedSites Θ ℓ → PlainTerm (varPay ℓ) := fun _ _ => .var _

include hQ in
/-- **The family of the fresh hub**: the identity at every star of `V`. -/
theorem varHub_linksSolved (hv : ShapedSide Θ V) :
    (frame V (hubTree Θ Q N varPay none)).LinksSolvedBySubstitutions selectStable
      (hubFamily Θ V fun _ => Term.var) :=
  hub_linksSolved hQ varPay_plain hv (fun _ _ => .inl rfl) fun _ _ hg => absurd hg id

include hQ hN in
theorem varHub_siteMatched (hv : ShapedSide Θ V) :
    SiteMatched V (hubTree Θ Q N varPay none) (placedSign Θ) (fun ℓ => !placedSign Θ ℓ) N :=
  hub_siteMatched hQ hN varPay_plain hv fun _ _ _ => unifiable_var_right _ _

include hQ hN in
/-- **A tree with `Q`: `V` passes the fresh hub of `Q`.** -/
theorem orthogonal_varHub (hv : ShapedSide Θ V) (ht : Tree N (starPartition V (placedSign Θ)) Q) :
    Orthogonal (placedSites Θ) (hubTree Θ Q N varPay none) V := by
  obtain ⟨x, hx⟩ := ht.nonempty
  have hxl : placedSites Θ x := hx.elim (fun h => (hv.dom x).mp h) (fun h => hQ.dom x h)
  exact orthogonal_hub hQ hN varPay_plain hv (fun _ _ _ => unifiable_var_right _ _) ht
    (hv.exists_star hxl) (varHub_linksSolved hQ hv)

include hQ hN in
/-- **A double link: `V` fails the fresh hub.** -/
theorem not_orthogonal_varHub_of_doubleLink (hv : ShapedSide Θ V) {x y : StableSite} (hxy : x ≠ y)
    (hQxy : Q x y) (hP : starPartition V (placedSign Θ) x y) :
    ¬ Orthogonal (placedSites Θ) (hubTree Θ Q N varPay none) V :=
  not_orthogonal_hub_of_doubleLink hQ hN varPay_plain hv (fun _ _ _ => unifiable_var_right _ _)
    (varHub_linksSolved hQ hv) hxy hQxy hP

include hQ hN in
/-- **Partitions that are not connected: `V` fails the fresh hub**: one class with a solving family
would make every star reach every star (the main library's
`RawConstellation.AtMostOnePartner.linkReach_of_singleClass_of_linksSolvedBySubstitutions`), and
connectivity goes up to the partitions (the model's `SiteMatched.connected`). No forest is
needed. -/
theorem not_orthogonal_varHub_of_not_connected (hv : ShapedSide Θ V)
    (hc : ¬ SitePartition.Connected (starPartition V (placedSign Θ)) Q) :
    ¬ Orthogonal (placedSites Θ) (hubTree Θ Q N varPay none) V := by
  intro ho
  have H := varHub_siteMatched hQ hN hv
  obtain ⟨-, hone, M, hsupp⟩ := hub_frame_facts hQ hN varPay_plain hv
  have hst := starPartition_hubTree (f := varPay) hQ hN
  have hsc := singleClass_frame_of_orthogonal ho
  have hreach := hone.linkReach_of_singleClass_of_linksSolvedBySubstitutions hsupp
    (varHub_linksSolved hQ hv) hsc
  have hcon := H.connected hreach
  rw [hst] at hcon
  exact hc hcon

end VarHub

/-! ## The extra ray changes no class when it has no partner -/

section Extra

variable {Θ : Placement} {Q : Part} {N : Nat} {f : StableSite → Term signature}
  {V : RawConstellation signature} {ℓ₀ : StableSite} {g : Term signature}

theorem ShapedSide.located (hv : ShapedSide Θ V) : Located (placedSites Θ) V :=
  let ⟨_, hM⟩ := hv.support
  (hv.side.universe hM).2

theorem located_frame {L : StableSite → Prop} {A B : RawConstellation signature}
    (hA : Located L A) (hB : Located L B) : Located L (frame A B) := fun n p x hx => by
  rw [RawConstellation.rayRef_disjointUnion] at hx
  split at hx
  · exact hA _ _ _ hx
  · exact hB _ _ _ hx

/-- **The hub trees with and without the extra ray agree but at the extra position.** -/
theorem hubTree_extra_rayRef {m p : Nat} {x x' : Term signature}
    (h : (hubTree Θ Q N f none).rayRef m p = some x)
    (h' : (hubTree Θ Q N f (some (ℓ₀, g))).rayRef m p = some x') :
    x = x' ∨ (m = blockIndex Q ℓ₀ ∧ p = N ∧ x = X ∧ x' = siteRay (!placedSign Θ ℓ₀) ℓ₀ g) := by
  by_cases hm : ∃ ℓ, Q ℓ ℓ ∧ blockIndex Q ℓ = m
  · rw [hubTree_rayRef_eq hm] at h h'
    by_cases hp : p < N + 1
    · rw [dite_eq_left hp] at h h'
      simp only [hubStar, Option.some.injEq] at h h'
      by_cases hc : Q (siteOf p) (siteOf p) ∧ blockIndex Q (siteOf p) = m ∧ (siteOf p).key = p ∧
          p < N
      · rw [ite_eq_left hc] at h h'
        exact .inl (h.symm.trans h')
      · rw [ite_eq_right hc] at h h'
        by_cases hpN : p = N
        · rw [ite_eq_left hpN] at h h'
          simp only [hubExtra] at h h'
          by_cases hb : blockIndex Q ℓ₀ = m
          · rw [ite_eq_left hb] at h'
            exact .inr ⟨hb.symm, hpN, h.symm, h'.symm⟩
          · rw [ite_eq_right hb] at h'
            exact .inl (h.symm.trans h')
        · rw [ite_eq_right hpN] at h h'
          exact .inl (h.symm.trans h')
    · rw [dite_eq_right hp] at h
      cases h
  · unfold RawConstellation.rayRef hubTree at h
    simp only [hm, ↓reduceIte, reduceCtorEq] at h

theorem frame_extra_rayRef {i p : Nat} {x x' : Term signature}
    (h : (frame V (hubTree Θ Q N f none)).rayRef i p = some x)
    (h' : (frame V (hubTree Θ Q N f (some (ℓ₀, g)))).rayRef i p = some x') :
    x = x' ∨ (i = 2 * blockIndex Q ℓ₀ + 1 ∧ p = N ∧ x = X ∧
      x' = siteRay (!placedSign Θ ℓ₀) ℓ₀ g) := by
  rw [RawConstellation.rayRef_disjointUnion] at h h'
  by_cases hi : i % 2 = 0
  · rw [ite_eq_left hi] at h h'
    exact .inl (Option.some.inj (h.symm.trans h'))
  · rw [ite_eq_right hi] at h h'
    rcases hubTree_extra_rayRef h h' with e | ⟨hm, hp, hx, hx'⟩
    · exact .inl e
    · exact .inr ⟨by omega, hp, hx, hx'⟩

variable (hQ : LeafPart Θ Q) (hf : ∀ ℓ, placedSites Θ ℓ → PlainTerm (f ℓ))

include hQ hf in
/-- **The extra ray has no partner**, when it unifies with no payload of `V` at its site. -/
theorem not_dual_extra (hv : ShapedSide Θ V) (hgp : PlainTerm g)
    (hno : ¬ Unifiable (leafPayload V (placedSign Θ) ℓ₀) g) {j q : Nat} {y : Term signature}
    (hy : (frame V (hubTree Θ Q N f (some (ℓ₀, g)))).rayRef j q = some y) :
    ¬ Dual selectStable (siteRay (!placedSign Θ ℓ₀) ℓ₀ g) y := by
  rw [RawConstellation.rayRef_disjointUnion] at hy
  split at hy
  · obtain ⟨ℓ, w, -, hw, rfl⟩ := hv.side.isSiteRay hy
    intro hd
    obtain ⟨-, rfl, hu⟩ := (dual_siteRay_iff hgp hw).mp hd
    exact hno (by rw [leafPayload_eq ⟨hv.side.uniq⟩ hy]; exact hu.symm)
  · rcases hubTree_rayRef hy with rfl | ⟨ℓ, hl, -, -, -, rfl⟩ | ⟨ℓ₁, g₁, he, -, -, rfl⟩
    · exact not_dual_plain_right (PlainTerm.var 0)
    · intro hd
      obtain ⟨hb, rfl, -⟩ := (dual_siteRay_iff hgp (hf ℓ (hQ.dom ℓ hl))).mp hd
      cases hs : placedSign Θ ℓ₀ <;> rw [hs] at hb <;> simp at hb
    · intro hd
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      obtain ⟨hb, -, -⟩ := (dual_siteRay_iff hgp hgp).mp hd
      cases hs : placedSign Θ ℓ₀ <;> rw [hs] at hb <;> simp at hb

include hQ hf in
/-- **The frames with and without an unlinked extra ray correspond, link for link**, so they have
corresponding classes (the main library's `RawConstellation.LinkCorrespondence`). -/
theorem hub_extra_linkCorrespondence (hv : ShapedSide Θ V) (hgp : PlainTerm g)
    (hno : ¬ Unifiable (leafPayload V (placedSign Θ) ℓ₀) g) :
    (frame V (hubTree Θ Q N f none)).LinkCorrespondence
      (frame V (hubTree Θ Q N f (some (ℓ₀, g)))) selectStable selectStable where
  shape i := by
    show Option.map Sigma.fst (if i % 2 = 0 then V (i / 2) else hubTree Θ Q N f none (i / 2)) =
      Option.map Sigma.fst
        (if i % 2 = 0 then V (i / 2) else hubTree Θ Q N f (some (ℓ₀, g)) (i / 2))
    split
    · rfl
    · unfold hubTree
      split <;> rfl
  dual_iff := by
    intro i j r s r' s' hr hs
    have er := frame_extra_rayRef r.rayRef_eq (by rw [hr]; exact r'.rayRef_eq)
    have es := frame_extra_rayRef s.rayRef_eq (by rw [hs]; exact s'.rayRef_eq)
    have nx := not_dual_extra hQ hf hv hgp hno s'.rayRef_eq
    have ny := not_dual_extra hQ hf hv hgp hno r'.rayRef_eq
    rcases er with er | ⟨-, -, hx, hx'⟩ <;> rcases es with es | ⟨-, -, hy, hy'⟩
    · rw [er, es]
    · rw [hy]
      exact ⟨fun hd => absurd hd (not_dual_plain_right (PlainTerm.var 0)),
        fun hd => absurd (hy' ▸ hd).symm ny⟩
    · rw [hx]
      exact ⟨fun hd => absurd hd (not_dual_plain_left (PlainTerm.var 0)),
        fun hd => absurd (hx' ▸ hd) nx⟩
    · rw [hx]
      exact ⟨fun hd => absurd hd (not_dual_plain_left (PlainTerm.var 0)),
        fun hd => absurd (hx' ▸ hd) nx⟩
  solutions := by
    intro i j r s r' s' hr hs hd
    have er := frame_extra_rayRef r.rayRef_eq (by rw [hr]; exact r'.rayRef_eq)
    have es := frame_extra_rayRef s.rayRef_eq (by rw [hs]; exact s'.rayRef_eq)
    rcases er with er | ⟨-, -, hx, -⟩
    · rcases es with es | ⟨-, -, hy, -⟩
      · rw [← er, ← es]
        exact fun _ _ _ _ => Iff.rfl
      · exact absurd (hy ▸ hd) (not_dual_plain_right (PlainTerm.var 0))
    · exact absurd (hx ▸ hd) (not_dual_plain_left (PlainTerm.var 0))

end Extra

/-! ## The tests -/

section Tests

variable {Θ : Placement} {V₁ V₂ : RawConstellation signature}

/-- **(α) `a`, `b` in one star of `V₁` and not of `V₂`**: the fresh hub of `V₂`'s transversal
through `a` and `b`. `V₂` gives a tree, `V₁` a double link. -/
theorem exists_test_alpha (hv₁ : ShapedSide Θ V₁) (hv₂ : ShapedSide Θ V₂) {a b : StableSite}
    (h₁ab : starPartition V₁ (placedSign Θ) a b) (h₂ab : ¬ starPartition V₂ (placedSign Θ) a b) :
    ∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T V₂ ∧
      ¬ Orthogonal (placedSites Θ) T V₁ := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  have ha : placedSites Θ a := (hv₁.dom a).mp (hv₁.isPart.left h₁ab)
  have hb : placedSites Θ b := (hv₁.dom b).mp (hv₁.isPart.right h₁ab)
  have hab : a ≠ b := fun e => h₂ab (e ▸ (hv₂.dom a).mpr ha)
  have hQ : LeafPart Θ (oneBlockPart Θ (transversalSites Θ
      (starPartition V₂ (placedSign Θ)) a b)) :=
    leafPart_oneBlockPart fun _ h => transversalSites_site ha hb h
  have ht := tree_oneBlockPart (N := N) hv₂.isPart hv₂.dom hN
    (fun z hz => exists_transversalSites hv₂.isPart hv₂.dom hz)
    (fun x y hx hy hxy => transversalSites_unique hv₂.isPart h₂ab hx hy hxy) ⟨a, .inl rfl⟩
  have hQab : oneBlockPart Θ (transversalSites Θ (starPartition V₂ (placedSign Θ)) a b) a b :=
    .inl ⟨.inl rfl, .inr (.inl rfl)⟩
  exact ⟨_, hubTree_universe hQ hN varPay_plain (fun _ _ h => by cases h),
    orthogonal_varHub hQ hN hv₂ ht, not_orthogonal_varHub_of_doubleLink hQ hN hv₁ hab hQab h₁ab⟩

/-- **(δ) `V₁`'s partition strictly finer than `V₂`'s**: the fresh hub of `V₂`'s transversal
through `a`, where `a`, `b` are in one star of `V₂` and not of `V₁`. `V₂` gives a tree; in `V₁`,
the block of `b` meets no hub ray, so the partitions are not connected. -/
theorem exists_test_delta (hv₁ : ShapedSide Θ V₁) (hv₂ : ShapedSide Θ V₂)
    (hsub : ∀ x y, starPartition V₁ (placedSign Θ) x y → starPartition V₂ (placedSign Θ) x y)
    {a b : StableSite} (h₂ab : starPartition V₂ (placedSign Θ) a b)
    (h₁ab : ¬ starPartition V₁ (placedSign Θ) a b) :
    ∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T V₂ ∧
      ¬ Orthogonal (placedSites Θ) T V₁ := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  have ha : placedSites Θ a := (hv₂.dom a).mp (hv₂.isPart.left h₂ab)
  have hb : placedSites Θ b := (hv₂.dom b).mp (hv₂.isPart.right h₂ab)
  have hQ : LeafPart Θ (hubPart Θ (starPartition V₂ (placedSign Θ)) a) := leafPart_hubPart ha
  have ht := tree_hubPart (a := a) (N := N) hv₂.isPart hv₂.dom hN
  refine ⟨_, hubTree_universe hQ hN varPay_plain (fun _ _ h => by cases h),
    orthogonal_varHub hQ hN hv₂ ht, not_orthogonal_varHub_of_not_connected hQ hN hv₁ ?_⟩
  intro hcon
  -- a block path from `b` stays in `b`'s block of `V₁`
  have closed : ∀ {x y : StableSite},
      BlockPath (starPartition V₁ (placedSign Θ)) (hubPart Θ (starPartition V₂ (placedSign Θ)) a)
        x y → starPartition V₁ (placedSign Θ) b x → starPartition V₁ (placedSign Θ) b y := by
    intro x y h
    induction h with
    | left h => exact fun hbx => hv₁.isPart.trans hbx h
    | right h =>
        intro hbx
        rcases h with ⟨hx, -⟩ | ⟨rfl, -, -⟩
        · exfalso
          have h₂ax : starPartition V₂ (placedSign Θ) a _ := hv₂.isPart.trans h₂ab (hsub _ _ hbx)
          have e := transversalAt_unique hv₂.isPart (.inl rfl) hx h₂ax
          subst e
          exact h₁ab (hv₁.isPart.symm hbx)
        · exact hbx
    | trans _ _ ih₁ ih₂ => exact fun hbx => ih₂ (ih₁ hbx)
  have hbb : starPartition V₁ (placedSign Θ) b b := (hv₁.dom b).mpr hb
  exact h₁ab (hv₁.isPart.symm (closed (hcon b a (.inl hbb) (.inl ((hv₁.dom a).mpr ha))) hbb))

/-- **(H3) at a leaf, `V₁`'s payload unifies with a plain term `g` and `V₂`'s does not**: the fresh
hub with the extra ray `∓ℓ₀(g)`. `V₁`'s ray at `ℓ₀` has two partners; `V₂` sees no change. The
lemma asks only that `g` be plain (`hgp`), with the two unifiability verdicts; D2's case H3 supplies
a ground `g`, a generic ground instance of `V₁`'s payload. -/
theorem exists_test_extra (hv₁ : ShapedSide Θ V₁) (hv₂ : ShapedSide Θ V₂) {Q : Part} {N : Nat}
    (hQ : LeafPart Θ Q) (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)
    (ht₂ : Tree N (starPartition V₂ (placedSign Θ)) Q) {ℓ₀ : StableSite} (hℓ₀ : placedSites Θ ℓ₀)
    {g : Term signature} (hgp : PlainTerm g) (h₁ : Unifiable (leafPayload V₁ (placedSign Θ) ℓ₀) g)
    (h₂ : ¬ Unifiable (leafPayload V₂ (placedSign Θ) ℓ₀) g) :
    ∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T V₂ ∧
      ¬ Orthogonal (placedSites Θ) T V₁ := by
  have he : ∀ ℓ g', some (ℓ₀, g) = some (ℓ, g') → placedSites Θ ℓ ∧ PlainTerm g' := by
    intro ℓ g' h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨hℓ₀, hgp⟩
  refine ⟨hubTree Θ Q N varPay (some (ℓ₀, g)), hubTree_universe hQ hN varPay_plain he, ?_, ?_⟩
  · have ho := orthogonal_varHub hQ hN hv₂ ht₂
    have hc := hub_extra_linkCorrespondence hQ varPay_plain (N := N) hv₂ hgp h₂
    have hu := universe_frame_of_orthogonal ho
    obtain ⟨M, hM⟩ := hv₂.support
    exact orthogonal_of_frame ⟨⟨⟨_, ProofStructure.supportBelow_disjointUnion hM
      (hubTree_supportBelow hQ hN)⟩, hc.atMostOnePartner hu.1.2.1, hc.finiteClasses hu.1.2.2⟩,
      located_frame hv₂.located (hubTree_located hQ varPay_plain he)⟩
      (hc.singleClass (singleClass_frame_of_orthogonal ho))
  · intro ho
    have hone : (frame V₁ (hubTree Θ Q N varPay (some (ℓ₀, g)))).AtMostOnePartner selectStable :=
      (universe_frame_of_orthogonal ho).1.2.1
    obtain ⟨k, p, t, hk⟩ := hv₁.cover ℓ₀ hℓ₀
    have ht := leafPayload_eq ⟨hv₁.side.uniq⟩ hk
    have hw := (hv₁.side.rayRef_siteRay hk).1
    have hl : Q ℓ₀ ℓ₀ := hQ.cover ℓ₀ hℓ₀
    have hr₁ := hubTree_ray (Θ := Θ) (f := varPay) (e := some (ℓ₀, g)) hl (hN ℓ₀ hℓ₀)
    have hr₂ := hubTree_extra (Θ := Θ) (f := varPay) (N := N) (g := g) hl
    have e := RawConstellation.atMostOnePartner_iff_refs.mp hone (2 * k, p)
      (2 * blockIndex Q ℓ₀ + 1, ℓ₀.key) (2 * blockIndex Q ℓ₀ + 1, N) _ _ _
      (ProofStructure.rayRef_even hk) (rayRef_odd hr₁) (rayRef_odd hr₂)
      (dual_siteRay_not_right hw (PlainTerm.var _) (unifiable_var_right _ _))
      (dual_siteRay_not_right hw hgp (ht ▸ h₁))
    simp only [Prod.mk.injEq] at e
    have := hN ℓ₀ hℓ₀
    omega

end Tests

/-! ## Ground payloads on a block -/

section Blocks

variable {Θ : Placement} {Q : Part} {N : Nat} {V : RawConstellation signature}
  {S : StableSite → Prop} {b : Nat} {t : StableSite → Term signature}

/-- **Ground on `S`, fresh elsewhere**: the generic ground instance `freezeTerm b (t ℓ)` at the sites of
`S`, the fresh variable `.var ℓ.key` at the others. -/
noncomputable def groundPay (S : StableSite → Prop) (b : Nat) (t : StableSite → Term signature) :
    StableSite → Term signature :=
  fun ℓ => if S ℓ then freezeTerm b (t ℓ) else .var ℓ.key

theorem groundPay_of_mem {ℓ : StableSite} (h : S ℓ) : groundPay S b t ℓ = freezeTerm b (t ℓ) := by
  unfold groundPay
  rw [ite_eq_left h]

theorem groundPay_of_not_mem {ℓ : StableSite} (h : ¬ S ℓ) : groundPay S b t ℓ = .var ℓ.key := by
  unfold groundPay
  rw [ite_eq_right h]

theorem groundPay_plain (ht : ∀ ℓ, placedSites Θ ℓ → PlainTerm (t ℓ)) :
    ∀ ℓ, placedSites Θ ℓ → PlainTerm (groundPay S b t ℓ) := fun ℓ hℓ => by
  by_cases h : S ℓ
  · rw [groundPay_of_mem h]
    exact plainTerm_freezeTerm b (ht ℓ hℓ)
  · rw [groundPay_of_not_mem h]
    exact .var _

theorem groundPay_cases (ℓ : StableSite) :
    groundPay S b t ℓ = .var ℓ.key ∨ Term.Ground (groundPay S b t ℓ) := by
  by_cases h : S ℓ
  · rw [groundPay_of_mem h]
    exact .inr (ground_freezeTerm b _)
  · exact .inl (groundPay_of_not_mem h)

theorem mem_of_ground {ℓ : StableSite} (h : Term.Ground (groundPay S b t ℓ)) : S ℓ :=
  Classical.byContradiction fun hS => by
    rw [groundPay_of_not_mem hS] at h
    exact h

/-- **Unifying with a ground payload, or with a fresh variable.** -/
theorem unifiable_groundPay {w : Term signature} {ℓ : StableSite}
    (h : S ℓ → ∃ α, Term.subst α w = freezeTerm b (t ℓ)) : Unifiable w (groundPay S b t ℓ) := by
  by_cases hS : S ℓ
  · rw [groundPay_of_mem hS]
    exact (unifiable_ground_iff (ground_freezeTerm b _)).mpr (h hS)
  · rw [groundPay_of_not_mem hS]
    exact unifiable_var_right _ _

/-- **The family freezing one star**: `freezeTermVar b` at the star `k₀`, the identity elsewhere. -/
def freezeAt (k₀ b : Nat) : Nat → Nat → Term signature :=
  fun k => if k = k₀ then freezeTermVar b else Term.var

variable (hQ : LeafPart Θ Q) (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)

include hQ in
/-- **One family solves `V` against its own payloads, frozen on a block of one star.** -/
theorem block_linksSolved (hv : ShapedSide Θ V) {k₀ : Nat}
    (hS : ∀ ℓ, S ℓ → HoldsSite V (placedSign Θ) k₀ ℓ) (b : Nat) :
    (frame V (hubTree Θ Q N (groundPay S b (leafPayload V (placedSign Θ))) none)).LinksSolvedBySubstitutions
      selectStable (hubFamily Θ V (freezeAt k₀ b)) :=
  hub_linksSolved hQ (groundPay_plain fun _ h => hv.payload_plain' h) hv
    (fun ℓ _ => groundPay_cases ℓ) fun ℓ k hg hk _ => by
      have hSℓ := mem_of_ground hg
      obtain rfl : k = k₀ := AtMostOneRayPerSite.star_eq ⟨hv.side.uniq⟩ hk (hS ℓ hSℓ)
      rw [groundPay_of_mem hSℓ]
      show Term.subst (if k = k then freezeTermVar b else Term.var) _ = _
      rw [ite_eq_left rfl]
      rfl

include hQ hN in
/-- **`V` passes the hub with its own payloads frozen on a block of one star.** -/
theorem orthogonal_block (hv : ShapedSide Θ V) (ht : Tree N (starPartition V (placedSign Θ)) Q)
    {k₀ : Nat} (hS : ∀ ℓ, S ℓ → HoldsSite V (placedSign Θ) k₀ ℓ) (b : Nat) :
    Orthogonal (placedSites Θ) (hubTree Θ Q N (groundPay S b (leafPayload V (placedSign Θ))) none) V := by
  obtain ⟨x, hx⟩ := ht.nonempty
  have hxl : placedSites Θ x := hx.elim (fun h => (hv.dom x).mp h) (fun h => hQ.dom x h)
  exact orthogonal_hub hQ hN (groundPay_plain fun _ h => hv.payload_plain' h) hv
    (fun ℓ _ _ => unifiable_groundPay fun _ => ⟨freezeTermVar b, rfl⟩) ht (hv.exists_star hxl)
    (block_linksSolved hQ hv hS b)

include hQ hN in
/-- **The blank flips the verdict**: with no class beside the hub, `V` passes `blank ⊎` the hub. -/
theorem orthogonal_blank_of_noClass (hv : ShapedSide Θ V) {f : StableSite → Term signature}
    (hf : ∀ ℓ, placedSites Θ ℓ → PlainTerm (f ℓ))
    (hno : (frame V (hubTree Θ Q N f none)).NoClass selectStable) :
    Orthogonal (placedSites Θ) (blank.disjointUnion (hubTree Θ Q N f none)) V := by
  have e := RawConstellation.disjointUnion_comm V (hubTree Θ Q N f none)
  have hno' : ((hubTree Θ Q N f none).disjointUnion V).NoClass selectStable :=
    noClass_of_presentationEquiv e hno
  have hs := (blank_union_singleClass_iff (hubTree Θ Q N f none) V).mpr hno'
  have ea := RawConstellation.disjointUnion_assoc blank (hubTree Θ Q N f none) V
  obtain ⟨-, hone, -⟩ := hub_frame_facts hQ hN hf hv
  obtain ⟨M, hM⟩ := hv.support
  have hb : blank.SupportBelow 1 := fun j hj => by
    rw [blank_isSome hj]
    omega
  have hsTV := ProofStructure.supportBelow_disjointUnion (hubTree_supportBelow (f := f) (e := none)
    hQ hN) hM
  have hu : Universe (placedSites Θ)
      (blank.disjointUnion ((hubTree Θ Q N f none).disjointUnion V)) := by
    refine ⟨⟨⟨_, hb.disjointUnion hsTV⟩, ?_, ?_⟩, ?_⟩
    · exact RawConstellation.AtMostOnePartner.disjointUnion (blank_noLinkAcross _)
        (RawConstellation.atMostOnePartner_iff_refs.mpr fun _ _ _ _ _ _ ha _ _ hd _ =>
          absurd (blank_rayRef ha ▸ hd.1) (not_selected_var 0))
        (RawConstellation.AtMostOnePartner.of_presentationEquiv e hone)
    · exact (RawConstellation.SingleClass.of_presentationEquiv ea hs).finiteClasses
    · intro k p y hy
      rw [RawConstellation.rayRef_disjointUnion] at hy
      split at hy
      · rw [blank_rayRef hy]
        exact .inr (PlainTerm.var 0)
      · rw [RawConstellation.rayRef_disjointUnion] at hy
        split at hy
        · exact hubTree_located hQ hf (fun _ _ h => by cases h) _ _ _ hy
        · exact hv.located _ _ _ hy
  exact ⟨hu.of_equiv (fun _ h => h) ea.symm, hs⟩

/-- **Passing `blank ⊎ T` means no class beside `T`.** -/
theorem noClass_of_orthogonal_blank {L : StableSite → Prop} {T Ψ : RawConstellation signature}
    (ho : Orthogonal L (blank.disjointUnion T) Ψ) : (frame Ψ T).NoClass selectStable :=
  noClass_of_presentationEquiv (RawConstellation.disjointUnion_comm T Ψ)
    ((blank_union_singleClass_iff T Ψ).mp ho.2)

include hQ hN in
/-- **`blank ⊎` a hub is in the universe**: it has no link. -/
theorem blank_hub_universe {f : StableSite → Term signature}
    (hf : ∀ ℓ, placedSites Θ ℓ → PlainTerm (f ℓ)) :
    Universe (placedSites Θ) (blank.disjointUnion (hubTree Θ Q N f none)) := by
  have hT := hubTree_universe (e := none) hQ hN hf (fun _ _ h => by cases h)
  have ray : ∀ {n q : Nat} {x : Term signature},
      (blank.disjointUnion (hubTree Θ Q N f none)).rayRef n q = some x →
        PlainTerm x ∨ (hubTree Θ Q N f none).rayRef (n / 2) q = some x ∧ n % 2 = 1 :=
    fun {n q x} hx => by
      rw [RawConstellation.rayRef_disjointUnion] at hx
      split at hx
      · exact .inl (blank_rayRef hx ▸ .var 0)
      · exact .inr ⟨hx, by omega⟩
  have hb : blank.SupportBelow 1 := fun j hj => by
    rw [blank_isSome hj]
    omega
  refine ⟨RawConstellation.linearConstellations_of_noLink (fun a b x y hx hy hdl => ?_)
    (hb.disjointUnion (hubTree_supportBelow hQ hN)), fun k p x hx => ?_⟩
  · rcases ray hx with h | ⟨hx', -⟩
    · exact not_dual_plain_left h hdl
    · rcases ray hy with h | ⟨hy', -⟩
      · exact not_dual_plain_right h hdl
      · obtain ⟨c, ℓ, t, s, -, -, -, -, rfl, rfl, -⟩ := dual_located (hT.2 _ _ _ hx') (hT.2 _ _ _ hy') hdl
        have e₁ := hubTree_sign hx'
        have e₂ := hubTree_sign hy'
        rw [e₁] at e₂
        cases hs : placedSign Θ ℓ <;> rw [hs] at e₂ <;> simp at e₂
  · rcases ray hx with h | ⟨hx', -⟩
    · exact .inr h
    · exact hT.2 _ _ _ hx'

end Blocks

/-! ## The block tests -/

section BlockTests

variable {Θ : Placement} {V₁ V₂ : RawConstellation signature}

/-- **The stars of two equal partitions holding one leaf hold the same leaves.** -/
theorem holds_iff_of_partition (hv₁ : ShapedSide Θ V₁) (hv₂ : ShapedSide Θ V₂)
    (hP : starPartition V₁ (placedSign Θ) = starPartition V₂ (placedSign Θ)) {k₁ k₂ : Nat}
    {a : StableSite} (ha : HoldsSite V₁ (placedSign Θ) k₁ a) (hb : HoldsSite V₂ (placedSign Θ) k₂ a)
    {ℓ : StableSite} : HoldsSite V₂ (placedSign Θ) k₂ ℓ ↔ HoldsSite V₁ (placedSign Θ) k₁ ℓ := by
  constructor
  · intro h
    have h' : starPartition V₁ (placedSign Θ) a ℓ := by rw [hP]; exact ⟨k₂, hb, h⟩
    obtain ⟨k, h₁, h₂⟩ := h'
    obtain rfl := AtMostOneRayPerSite.star_eq ⟨hv₁.side.uniq⟩ ha h₁
    exact h₂
  · intro h
    have h' : starPartition V₂ (placedSign Θ) a ℓ := by rw [← hP]; exact ⟨k₁, ha, h⟩
    obtain ⟨k, h₁, h₂⟩ := h'
    obtain rfl := AtMostOneRayPerSite.star_eq ⟨hv₂.side.uniq⟩ hb h₁
    exact h₂

/-- **(γ) at a leaf, `V₂`'s generic ground instance does not unify with `V₁`'s payload**: the
ground `t′θ` at `ℓ₀` alone. `V₂` gives a solved tree; `V₁`'s link at `ℓ₀` is a bridge of the
fresh hub's tree, missing, so not every star reaches every star. -/
theorem exists_test_gamma (hv₁ : ShapedSide Θ V₁) (hv₂ : ShapedSide Θ V₂)
    (hP : starPartition V₁ (placedSign Θ) = starPartition V₂ (placedSign Θ)) {ℓ₀ : StableSite}
    (hℓ₀ : placedSites Θ ℓ₀) (b : Nat)
    (h₁ : ¬ Unifiable (leafPayload V₁ (placedSign Θ) ℓ₀) (freezeTerm b (leafPayload V₂ (placedSign Θ) ℓ₀))) :
    ∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T V₂ ∧
      ¬ Orthogonal (placedSites Θ) T V₁ := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  have hQ : LeafPart Θ (hubPart Θ (starPartition V₂ (placedSign Θ)) ℓ₀) := leafPart_hubPart hℓ₀
  have ht₂ := tree_hubPart (a := ℓ₀) (N := N) hv₂.isPart hv₂.dom hN
  have ht₁ : Tree N (starPartition V₁ (placedSign Θ))
      (hubPart Θ (starPartition V₂ (placedSign Θ)) ℓ₀) := by rw [hP]; exact ht₂
  obtain ⟨k₂, hk₂⟩ := hv₂.cover ℓ₀ hℓ₀
  have hf := groundPay_plain (S := (· = ℓ₀)) (b := b) fun _ h => hv₂.payload_plain' h
  refine ⟨_, hubTree_universe hQ hN hf (fun _ _ h => by cases h),
    orthogonal_block hQ hN hv₂ ht₂ (fun ℓ h => h ▸ hk₂) b, fun ho => ?_⟩
  -- `V₁` fails: the link at `ℓ₀` is missing
  let Q := hubPart Θ (starPartition V₂ (placedSign Θ)) ℓ₀
  let f := groundPay (· = ℓ₀) b (leafPayload V₂ (placedSign Θ))
  have hfℓ₀ : f ℓ₀ = freezeTerm b (leafPayload V₂ (placedSign Θ) ℓ₀) := groundPay_of_mem rfl
  have hfv : ∀ ℓ, ℓ ≠ ℓ₀ → f ℓ = .var ℓ.key := fun ℓ h => groundPay_of_not_mem h
  obtain ⟨-, hone, M, hsupp⟩ := hub_frame_facts hQ hN hf hv₁
  have hκ : (frame V₁ (hubTree Θ Q N f none)).LinksSolvedBySubstitutions selectStable
      (hubFamily Θ V₁ fun _ => Term.var) :=
    hub_linksSolved hQ hf hv₁ (fun ℓ _ => groundPay_cases ℓ) fun ℓ k hg hk hu => by
      have e : ℓ = ℓ₀ := mem_of_ground (S := (· = ℓ₀)) hg
      subst e
      exact absurd (hfℓ₀ ▸ hu) h₁
  have hreach := hone.linkReach_of_singleClass_of_linksSolvedBySubstitutions hsupp hκ
    (singleClass_frame_of_orthogonal ho)
  -- the fresh hub of the same partition: a tree with every link
  have Hv := varHub_siteMatched hQ hN hv₁
  have hacyc : DependencyAcyclic (frame V₁ (hubTree Θ Q N varPay none)) selectStable :=
    Hv.dependencyAcyclic (by rw [starPartition_hubTree hQ hN]; exact ht₁.forest)
  have hTf := hubTree_testSide (N := N) hQ hf
  obtain ⟨k₁, p₁, t₁, hk₁⟩ := hv₁.cover ℓ₀ hℓ₀
  have hl₀ : Q ℓ₀ ℓ₀ := hQ.cover ℓ₀ hℓ₀
  have hr₀ := hubTree_ray (Θ := Θ) (f := varPay) (e := none) hl₀ (hN ℓ₀ hℓ₀)
  have hr₀' := hubTree_ray (Θ := Θ) (f := f) (e := none) hl₀ (hN ℓ₀ hℓ₀)
  have ht₁e := leafPayload_eq ⟨hv₁.side.uniq⟩ hk₁
  have hw₁ := (hv₁.side.rayRef_siteRay hk₁).1
  -- the link at `ℓ₀` of `V₁` with the fresh hub is a bridge
  refine DependencyAcyclic.not_linkReach_of_omitted_link (Φ := frame V₁ (hubTree Θ Q N f none))
    hacyc (fun a c v w ha hc hd => ?_) (ea := (2 * k₁, p₁))
    (eb := (2 * blockIndex Q ℓ₀ + 1, ℓ₀.key)) (ProofStructure.rayRef_even hk₁) (rayRef_odd hr₀)
    (dual_siteRay_not_right hw₁ (PlainTerm.var _) (unifiable_var_right _ _)) (by simp only; omega)
    (fun a c v w ha hc hd => ?_)
    (hreach ⟨2 * k₁, by
      show (V₁.disjointUnion _ (2 * k₁)).isSome
      rw [RawConstellation.disjointUnion_even]
      exact RawConstellation.isSome_of_rayRef hk₁⟩ ⟨2 * blockIndex Q ℓ₀ + 1, by
      show (V₁.disjointUnion _ (2 * blockIndex Q ℓ₀ + 1)).isSome
      rw [RawConstellation.disjointUnion_odd]
      exact RawConstellation.isSome_of_rayRef hr₀'⟩)
  · -- every link of the cut-off frame is a link of the fresh one
    rcases frameLink_of_linkedRefs hv₁.side hTf ⟨v, w, ha, hc, hd⟩ with
      ⟨ℓ, k, p, k', p', w', t', hA, hB, hu, rfl, rfl⟩ | ⟨ℓ, k, p, k', p', w', t', hA, hB, hu, rfl, rfl⟩
    · obtain ⟨hl, rfl, rfl, -, rfl⟩ := hubTree_siteRay hB
      exact ⟨_, _, ProofStructure.rayRef_even hA,
        rayRef_odd (hubTree_ray (Θ := Θ) (f := varPay) (e := none) hl (hN ℓ (hQ.dom ℓ hl))),
        dual_siteRay_not_right (hv₁.side.rayRef_siteRay hA).1 (PlainTerm.var _)
          (unifiable_var_right _ _)⟩
    · obtain ⟨hl, rfl, rfl, -, rfl⟩ := hubTree_siteRay hB
      exact ⟨_, _, rayRef_odd (hubTree_ray (Θ := Θ) (f := varPay) (e := none) hl
        (hN ℓ (hQ.dom ℓ hl))), ProofStructure.rayRef_even hA,
        (dual_siteRay_not_right (hv₁.side.rayRef_siteRay hA).1 (PlainTerm.var _)
          (unifiable_var_right _ _)).symm⟩
  · -- no link of the cut-off frame joins `V₁`'s ray at `ℓ₀` and the hub's
    have hv0 : (frame V₁ (hubTree Θ Q N f none)).rayRef (2 * k₁) p₁ =
        some (siteRay (placedSign Θ ℓ₀) ℓ₀ t₁) := ProofStructure.rayRef_even hk₁
    have hw0 : (frame V₁ (hubTree Θ Q N f none)).rayRef (2 * blockIndex Q ℓ₀ + 1) ℓ₀.key =
        some (siteRay (!placedSign Θ ℓ₀) ℓ₀ (f ℓ₀)) := rayRef_odd hr₀'
    have nd : ¬ Dual selectStable (siteRay (placedSign Θ ℓ₀) ℓ₀ t₁)
        (siteRay (!placedSign Θ ℓ₀) ℓ₀ (f ℓ₀)) := fun hd' => by
      obtain ⟨-, -, hu⟩ := (dual_siteRay_iff hw₁ (hf ℓ₀ hℓ₀)).mp hd'
      exact h₁ (by rw [← hfℓ₀, ht₁e]; exact hu)
    refine ⟨fun ⟨e₁, e₂⟩ => ?_, fun ⟨e₁, e₂⟩ => ?_⟩
    · subst e₁ e₂
      rw [hv0] at ha
      rw [hw0] at hc
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hc
      exact nd hd
    · subst e₁ e₂
      rw [hw0] at ha
      rw [hv0] at hc
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hc
      exact nd hd.symm

/-- **(β) the payloads of a star of `V₁`, against `V₂`'s generic ground instance**: when each
coordinate unifies and the tuple is not jointly an instance, the hub with `t′θ` on the block. `V₂`
gives a solved tree; `V₁` no class. -/
theorem exists_test_beta (hv₁ : ShapedSide Θ V₁) (hv₂ : ShapedSide Θ V₂)
    (hP : starPartition V₁ (placedSign Θ) = starPartition V₂ (placedSign Θ)) {k₁ : Nat}
    (hk₁ : (V₁ k₁).isSome) (b : Nat)
    (hu : ∀ ℓ, HoldsSite V₁ (placedSign Θ) k₁ ℓ →
      ∃ α, Term.subst α (leafPayload V₁ (placedSign Θ) ℓ) = freezeTerm b (leafPayload V₂ (placedSign Θ) ℓ))
    (hnot : ¬ ∃ α : Nat → Term signature, ∀ ℓ, HoldsSite V₁ (placedSign Θ) k₁ ℓ →
      Term.subst α (leafPayload V₁ (placedSign Θ) ℓ) = freezeTerm b (leafPayload V₂ (placedSign Θ) ℓ)) :
    ∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T V₂ ∧
      ¬ Orthogonal (placedSites Θ) T V₁ := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  obtain ⟨a, ha⟩ := hv₁.holds k₁ hk₁
  have hal := hv₁.holds_site ha
  obtain ⟨k₂, hk₂⟩ := hv₂.cover a hal
  have hQ : LeafPart Θ (hubPart Θ (starPartition V₂ (placedSign Θ)) a) := leafPart_hubPart hal
  have ht₂ := tree_hubPart (a := a) (N := N) hv₂.isPart hv₂.dom hN
  have ht₁ : Tree N (starPartition V₁ (placedSign Θ))
      (hubPart Θ (starPartition V₂ (placedSign Θ)) a) := by rw [hP]; exact ht₂
  let S : StableSite → Prop := fun ℓ => HoldsSite V₁ (placedSign Θ) k₁ ℓ
  have hS₂ : ∀ ℓ, S ℓ → HoldsSite V₂ (placedSign Θ) k₂ ℓ := fun ℓ h =>
    (holds_iff_of_partition hv₁ hv₂ hP ha hk₂).mpr h
  have hf := groundPay_plain (S := S) (b := b) fun _ h => hv₂.payload_plain' h
  refine ⟨_, hubTree_universe hQ hN hf (fun _ _ h => by cases h),
    orthogonal_block hQ hN hv₂ ht₂ hS₂ b, fun ho => ?_⟩
  have hno := noClass_hub hQ hN hf hv₁ (fun ℓ k _ => unifiable_groundPay fun hS => hu ℓ hS) ht₁
    hk₁ (fun ℓ hℓ => by rw [groundPay_of_mem hℓ]; exact ground_freezeTerm b _) (fun ⟨α, hα⟩ =>
      hnot ⟨α, fun ℓ hℓ => by rw [hα ℓ hℓ, groundPay_of_mem hℓ]⟩)
  obtain ⟨d, -⟩ := singleClass_frame_of_orthogonal ho
  exact hno d

/-- **(flip) `V₁`'s generic ground instance an instance of `V₂`'s payloads at each leaf (`hu`), but
not jointly (`hnot`)**: `blank ⊎` the hub with `tθ` on the block. `V₁` beside the hub is a solved tree, so with the blank two
classes; `V₂` beside the hub has no class, so with the blank exactly one. -/
theorem exists_test_flip (hv₁ : ShapedSide Θ V₁) (hv₂ : ShapedSide Θ V₂)
    (hP : starPartition V₁ (placedSign Θ) = starPartition V₂ (placedSign Θ)) {k₁ : Nat}
    (hk₁ : (V₁ k₁).isSome) (b : Nat)
    (hu : ∀ ℓ, HoldsSite V₁ (placedSign Θ) k₁ ℓ →
      ∃ α, Term.subst α (leafPayload V₂ (placedSign Θ) ℓ) = freezeTerm b (leafPayload V₁ (placedSign Θ) ℓ))
    (hnot : ¬ ∃ α : Nat → Term signature, ∀ ℓ, HoldsSite V₁ (placedSign Θ) k₁ ℓ →
      Term.subst α (leafPayload V₂ (placedSign Θ) ℓ) = freezeTerm b (leafPayload V₁ (placedSign Θ) ℓ)) :
    ∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T V₂ ∧
      ¬ Orthogonal (placedSites Θ) T V₁ := by
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  obtain ⟨a, ha⟩ := hv₁.holds k₁ hk₁
  have hal := hv₁.holds_site ha
  obtain ⟨k₂, hk₂⟩ := hv₂.cover a hal
  have hQ : LeafPart Θ (hubPart Θ (starPartition V₂ (placedSign Θ)) a) := leafPart_hubPart hal
  have ht₂ := tree_hubPart (a := a) (N := N) hv₂.isPart hv₂.dom hN
  have ht₁ : Tree N (starPartition V₁ (placedSign Θ))
      (hubPart Θ (starPartition V₂ (placedSign Θ)) a) := by rw [hP]; exact ht₂
  let S : StableSite → Prop := fun ℓ => HoldsSite V₁ (placedSign Θ) k₁ ℓ
  have hiff : ∀ ℓ, HoldsSite V₂ (placedSign Θ) k₂ ℓ ↔ S ℓ := fun ℓ =>
    holds_iff_of_partition hv₁ hv₂ hP ha hk₂
  have hf := groundPay_plain (S := S) (b := b) fun _ h => hv₁.payload_plain' h
  have hk₂' : (V₂ k₂).isSome := holds_isSome hk₂
  have hno := noClass_hub hQ hN hf hv₂
    (fun ℓ k _ => unifiable_groundPay fun hS => hu ℓ hS) ht₂ hk₂'
    (fun ℓ hℓ => by rw [groundPay_of_mem ((hiff ℓ).mp hℓ)]; exact ground_freezeTerm b _)
    (fun ⟨α, hα⟩ => hnot ⟨α, fun ℓ hℓ => by
      rw [hα ℓ ((hiff ℓ).mpr hℓ), groundPay_of_mem hℓ]⟩)
  refine ⟨_, blank_hub_universe hQ hN hf, orthogonal_blank_of_noClass hQ hN hv₂ hf hno,
    fun ho => ?_⟩
  have hno₁ := noClass_of_orthogonal_blank ho
  obtain ⟨d, -⟩ := singleClass_frame_of_orthogonal (orthogonal_block hQ hN hv₁ ht₁
    (k₀ := k₁) (S := S) (fun _ h => h) b)
  exact hno₁ d

end BlockTests

/-! ## The separating test, and Theorem D2 -/

section Separation

variable {Θ : Placement} {Φ₁ Φ₂ : RawConstellation signature}

/-- **Lemma G at one coordinate**: a generic ground instance of `u` unifies with `w` exactly when `u`
is an instance of `w`, the fresh symbols being above both. -/
theorem unifiable_freezeTerm_iff {w u : Term signature} {b : Nat} (hw : SymbolsBelow (b + 6) w)
    (hu : SymbolsBelow (b + 6) u) :
    Unifiable w (freezeTerm b u) ↔ ∃ α, Term.subst α w = u := by
  rw [unifiable_ground_iff (ground_freezeTerm b u)]
  constructor
  · intro h
    obtain ⟨α, hα⟩ := instanceOn_of_freezeTerm (S := (· = (StableSite.address (0, []))))
      (t := fun _ => w) (t' := fun _ => u) (fun _ _ => hw) (fun _ _ => hu)
      (let ⟨α, hα⟩ := h; ⟨α, fun _ _ => hα⟩)
    exact ⟨α, hα _ rfl⟩
  · rintro ⟨α, hα⟩
    exact ⟨fun x => Term.subst (freezeTermVar b) (α x), by rw [← SourceDualDescent.subst_subst, hα]; rfl⟩

/-- **The separating test** (D2 (⇐), and the `T₁` form): for admissible-shaped `Φ₁ ≁E Φ₂`, over any
placement, a test of `𝒰ᵒ_L` passed by `Φ₂` and failed by `Φ₁`. The cases (α), (δ), (H3), (γ),
(β) and (flip) of the module header. -/
theorem exists_test_of_not_erasedEquivalent (h₁ : AdmissibleShaped Θ Φ₁)
    (h₂ : AdmissibleShaped Θ Φ₂) (hE : ¬ ErasedEquivalent Φ₁ Φ₂) :
    ∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T Φ₂ ∧
      ¬ Orthogonal (placedSites Θ) T Φ₁ := by
  suffices H : ∃ T, Universe (placedSites Θ) T ∧
      Orthogonal (placedSites Θ) T (erasePlain Φ₂) ∧
        ¬ Orthogonal (placedSites Θ) T (erasePlain Φ₁) by
    obtain ⟨T, hU, hp, hf⟩ := H
    exact ⟨T, hU, (orthogonal_erasePlain_iff _ T Φ₂).mpr hp,
      fun h => hf ((orthogonal_erasePlain_iff _ T Φ₁).mp h)⟩
  have hv₁ := h₁.erase
  have hv₂ := h₂.erase
  -- (α) two leaves in one star of `Φ₁` and not of `Φ₂`
  by_cases hA : ∃ a b, starPartition (erasePlain Φ₁) (placedSign Θ) a b ∧
      ¬ starPartition (erasePlain Φ₂) (placedSign Θ) a b
  · obtain ⟨a, b, h₁ab, h₂ab⟩ := hA
    exact exists_test_alpha hv₁ hv₂ h₁ab h₂ab
  have hsub : ∀ x y, starPartition (erasePlain Φ₁) (placedSign Θ) x y →
      starPartition (erasePlain Φ₂) (placedSign Θ) x y :=
    fun x y h => Classical.byContradiction fun h' => hA ⟨x, y, h, h'⟩
  -- (δ) `Φ₁`'s partition strictly finer
  by_cases hP₀ : starPartition (erasePlain Φ₁) (placedSign Θ) ≠
      starPartition (erasePlain Φ₂) (placedSign Θ)
  · obtain ⟨a, b, H⟩ := exists_ne_of_rel_ne hP₀
    rcases H with ⟨h₂ab, h₁ab⟩ | ⟨h₁ab, h₂ab⟩
    · exact exists_test_delta hv₁ hv₂ hsub h₂ab h₁ab
    · exact absurd (hsub a b h₁ab) h₂ab
  have hP : starPartition (erasePlain Φ₁) (placedSign Θ) =
      starPartition (erasePlain Φ₂) (placedSign Θ) := Classical.byContradiction hP₀
  -- equal partitions: by Fact 0, a block whose payload tuples are not variants
  have hB : ¬ LeafPayloadsVariant Θ Φ₁ Φ₂ := fun hB => hE ((erasedEquivalent_iff_blocks h₁ h₂).mpr
    ⟨by rwa [starPartition_erasePlain, starPartition_erasePlain] at hP, hB⟩)
  obtain ⟨k₁, hk₁, hnv⟩ : ∃ k, (Φ₁ k).isSome ∧ ¬ ∃ ν : VariablePermutation,
      ∀ ℓ, HoldsSite Φ₁ (placedSign Θ) k ℓ →
        leafPayload Φ₂ (placedSign Θ) ℓ = Term.rename ν.forward (leafPayload Φ₁ (placedSign Θ) ℓ) :=
    Classical.byContradiction fun h => hB fun k hk =>
      Classical.byContradiction fun h' => h ⟨k, hk, h'⟩
  have hk₁' : ((erasePlain Φ₁) k₁).isSome := by rwa [isSome_erasePlain]
  -- the block and its tuples, on the erasures
  let S : StableSite → Prop := fun ℓ => HoldsSite (erasePlain Φ₁) (placedSign Θ) k₁ ℓ
  let t₁ := leafPayload (erasePlain Φ₁) (placedSign Θ)
  let t₂ := leafPayload (erasePlain Φ₂) (placedSign Θ)
  have hSl : ∀ ℓ, S ℓ → placedSites Θ ℓ := fun ℓ h => hv₁.holds_site h
  have et₁ : ∀ ℓ, S ℓ → t₁ ℓ = leafPayload Φ₁ (placedSign Θ) ℓ := fun ℓ h =>
    leafPayload_erasePlain h₁.uniq ⟨k₁, holdsSite_erasePlain_iff.mp h⟩
  have et₂ : ∀ ℓ, S ℓ → t₂ ℓ = leafPayload Φ₂ (placedSign Θ) ℓ := fun ℓ h =>
    leafPayload_erasePlain h₂.uniq (h₂.cover ℓ (hSl ℓ h))
  have hnv' : ¬ VariantOn S t₁ t₂ := fun ⟨ν, hν⟩ => hnv ⟨ν, fun ℓ hℓ => by
    have hS : S ℓ := holdsSite_erasePlain_iff.mpr hℓ
    rw [← et₁ ℓ hS, ← et₂ ℓ hS]
    exact hν ℓ hS⟩
  have hP' : starPartition (erasePlain Φ₁) (placedSign Θ) =
      starPartition (erasePlain Φ₂) (placedSign Θ) := hP
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  have hSN : ∀ ℓ, S ℓ → ℓ.key < N := fun ℓ h => hN ℓ (hSl ℓ h)
  obtain ⟨b₁, hb₁⟩ := exists_symbolsBelow_tuple S t₁ N hSN
  obtain ⟨b₂, hb₂⟩ := exists_symbolsBelow_tuple S t₂ N hSN
  have hy₁ : ∀ ℓ, S ℓ → SymbolsBelow (max b₁ b₂ + 6) (t₁ ℓ) := fun ℓ h =>
    (hb₁ ℓ h).mono (by omega)
  have hy₂ : ∀ ℓ, S ℓ → SymbolsBelow (max b₁ b₂ + 6) (t₂ ℓ) := fun ℓ h =>
    (hb₂ ℓ h).mono (by omega)
  -- (H3) a coordinate of `Φ₁` that is not an instance of `Φ₂`'s
  by_cases hH : ∃ ℓ₀, S ℓ₀ ∧ ¬ ∃ α, Term.subst α (t₂ ℓ₀) = t₁ ℓ₀
  · obtain ⟨ℓ₀, hS₀, hn₀⟩ := hH
    have hℓ₀ := hSl ℓ₀ hS₀
    exact exists_test_extra hv₁ hv₂ (leafPart_hubPart (P := starPartition (erasePlain Φ₂)
      (placedSign Θ)) hℓ₀) hN (tree_hubPart (a := ℓ₀) hv₂.isPart hv₂.dom hN) hℓ₀
      (plainTerm_freezeTerm (max b₁ b₂) (hv₁.payload_plain' hℓ₀))
      ((unifiable_freezeTerm_iff (hy₁ ℓ₀ hS₀) (hy₁ ℓ₀ hS₀)).mpr ⟨Term.var, Term.subst_var _⟩)
      (fun hu => hn₀ ((unifiable_freezeTerm_iff (hy₂ ℓ₀ hS₀) (hy₁ ℓ₀ hS₀)).mp hu))
  have hc₁ : ∀ ℓ, S ℓ → ∃ α, Term.subst α (t₂ ℓ) = t₁ ℓ := fun ℓ h =>
    Classical.byContradiction fun h' => hH ⟨ℓ, h, h'⟩
  -- (γ) a coordinate of `Φ₂` that is not an instance of `Φ₁`'s
  by_cases hG : ∃ ℓ₀, S ℓ₀ ∧ ¬ ∃ α, Term.subst α (t₁ ℓ₀) = t₂ ℓ₀
  · obtain ⟨ℓ₀, hS₀, hn₀⟩ := hG
    exact exists_test_gamma hv₁ hv₂ hP' (hSl ℓ₀ hS₀) (max b₁ b₂)
      (fun hu => hn₀ ((unifiable_freezeTerm_iff (hy₁ ℓ₀ hS₀) (hy₂ ℓ₀ hS₀)).mp hu))
  have hc₂ : ∀ ℓ, S ℓ → ∃ α, Term.subst α (t₁ ℓ) = t₂ ℓ := fun ℓ h =>
    Classical.byContradiction fun h' => hG ⟨ℓ, h, h'⟩
  -- the tuples are not variants, so one is not jointly an instance of the other
  rcases not_instanceOn_of_not_variantOn hSN hnv' with hn | hn
  · -- (β) `t₂` not jointly an instance of `t₁`
    refine exists_test_beta hv₁ hv₂ hP' hk₁' (max b₁ b₂) (fun ℓ h => ?_) (fun ⟨α, hα⟩ => hn ?_)
    · obtain ⟨α, hα⟩ := hc₂ ℓ h
      exact ⟨fun x => Term.subst (freezeTermVar (max b₁ b₂)) (α x), by
        rw [← SourceDualDescent.subst_subst, hα]; rfl⟩
    · exact instanceOn_of_freezeTerm hy₁ hy₂ ⟨α, hα⟩
  · -- (flip) `t₁` not jointly an instance of `t₂`
    refine exists_test_flip hv₁ hv₂ hP' hk₁' (max b₁ b₂) (fun ℓ h => ?_) (fun ⟨α, hα⟩ => hn ?_)
    · obtain ⟨α, hα⟩ := hc₁ ℓ h
      exact ⟨fun x => Term.subst (freezeTermVar (max b₁ b₂)) (α x), by
        rw [← SourceDualDescent.subst_subst, hα]; rfl⟩
    · exact instanceOn_of_freezeTerm hy₂ hy₁ ⟨α, hα⟩

/-- **Theorem D2 (a)**, for admissible-shaped constellations over any placement: `~E` exactly when
every test of `𝒰ᵒ_L` is orthogonal to both or to neither. -/
theorem erasedEquivalent_iff_orthogonal_shaped (h₁ : AdmissibleShaped Θ Φ₁)
    (h₂ : AdmissibleShaped Θ Φ₂) :
    ErasedEquivalent Φ₁ Φ₂ ↔ ∀ T, Universe (placedSites Θ) T →
      (Orthogonal (placedSites Θ) T Φ₁ ↔ Orthogonal (placedSites Θ) T Φ₂) := by
  constructor
  · exact fun h T _ => orthogonal_erasedEquivalent_iff h _ T
  · intro hT
    refine Classical.byContradiction fun hE => ?_
    obtain ⟨T, hU, hp, hf⟩ := exists_test_of_not_erasedEquivalent h₁ h₂ hE
    exact hf ((hT T hU).mpr hp)

/-- **Theorem D2 (b), the `T₁` form**, for admissible-shaped constellations over any placement, with
no count of stars: two that are not `~E` are separated in both directions. -/
theorem separated_both_ways (h₁ : AdmissibleShaped Θ Φ₁) (h₂ : AdmissibleShaped Θ Φ₂)
    (hE : ¬ ErasedEquivalent Φ₁ Φ₂) :
    (∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T Φ₁ ∧
      ¬ Orthogonal (placedSites Θ) T Φ₂) ∧
    (∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T Φ₂ ∧
      ¬ Orthogonal (placedSites Θ) T Φ₁) :=
  ⟨exists_test_of_not_erasedEquivalent h₂ h₁ fun h => hE h.symm,
    exists_test_of_not_erasedEquivalent h₁ h₂ hE⟩

/-- **D2 (a), as D states it** (agent D): with an apart placement (`PlacedApart Θ`) and a nonempty
one (`Θ ≠ []`), which `erasedEquivalent_iff_orthogonal_shaped` does not use. -/
theorem erasedEquivalent_iff_orthogonal_apart :
    ∀ (Θ : Placement) (Φ₁ Φ₂ : RawConstellation signature), PlacedApart Θ → Θ ≠ [] →
      AdmissibleShaped Θ Φ₁ → AdmissibleShaped Θ Φ₂ →
        (ErasedEquivalent Φ₁ Φ₂ ↔ ∀ T, Universe (placedSites Θ) T →
          (Orthogonal (placedSites Θ) T Φ₁ ↔ Orthogonal (placedSites Θ) T Φ₂)) :=
  fun _ _ _ _ _ h₁ h₂ => erasedEquivalent_iff_orthogonal_shaped h₁ h₂

/-- **D2 (b), the `T₁` form, as D states it** (agent D): with an apart and nonempty placement, a
common bound `M` of the supports and equally many stars below it
(`starCount M Φ₁ = starCount M Φ₂`), which `separated_both_ways` does not use. -/
theorem separated_both_ways_starCount :
    ∀ (Θ : Placement) (Φ₁ Φ₂ : RawConstellation signature) (M : Nat), PlacedApart Θ → Θ ≠ [] →
      AdmissibleShaped Θ Φ₁ → AdmissibleShaped Θ Φ₂ → Φ₁.SupportBelow M → Φ₂.SupportBelow M →
        starCount M Φ₁ = starCount M Φ₂ → ¬ ErasedEquivalent Φ₁ Φ₂ →
          (∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T Φ₁ ∧
            ¬ Orthogonal (placedSites Θ) T Φ₂) ∧
          (∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T Φ₂ ∧
            ¬ Orthogonal (placedSites Θ) T Φ₁) :=
  fun _ _ _ _ _ _ h₁ h₂ _ _ _ hE => separated_both_ways h₁ h₂ hE

/-- **The corollary for admissible arrows** (agent D): over a nonempty placement (`Θ ≠ []`),
admissible arrows are admissible-shaped (`admissibleShaped_of_isAdmissibleArrow`), so D2 (a) and
the `T₁` form hold for them. -/
theorem admissibleArrow_separation :
    ∀ (Θ : Placement) (Φ₁ Φ₂ : RawConstellation signature), Θ ≠ [] →
      IsAdmissibleArrow Θ Φ₁ → IsAdmissibleArrow Θ Φ₂ →
        (ErasedEquivalent Φ₁ Φ₂ ↔ ∀ T, Universe (placedSites Θ) T →
          (Orthogonal (placedSites Θ) T Φ₁ ↔ Orthogonal (placedSites Θ) T Φ₂)) ∧
        (¬ ErasedEquivalent Φ₁ Φ₂ →
          (∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T Φ₁ ∧
            ¬ Orthogonal (placedSites Θ) T Φ₂) ∧
          (∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T Φ₂ ∧
            ¬ Orthogonal (placedSites Θ) T Φ₁)) := fun _ _ _ hne h₁ h₂ =>
  ⟨erasedEquivalent_iff_orthogonal_shaped (admissibleShaped_of_isAdmissibleArrow hne h₁)
      (admissibleShaped_of_isAdmissibleArrow hne h₂),
    separated_both_ways (admissibleShaped_of_isAdmissibleArrow hne h₁)
      (admissibleShaped_of_isAdmissibleArrow hne h₂)⟩

end Separation

end TranscendentalSyntax.MLL.LocalisedStellar
