import Experiments.LocalisedStellar.Soundness
import TranscendentalSyntax.LocatedOneClassCertification

/-!
# The localised stellar model: polarised completeness

Completeness of the localised stellar model ((V0) in #58, C3) for polarised linking vehicles. With
soundness it makes the model characterise exactly the well-typed, MLL-correct linking vehicles
among the polarised ones. Like the rest of the model, this is an experimental alternative in the
blueprint's sense (role X); (c) stays the established reconstruction in the main library.

**What it proves.**
- *The centre of the theory* (`oneLinkingVehicle_mem_sequent_iff`). Let `⊢ Γ` be nonempty and `L`
  a linking of its leaves (`IsLinking Γ L`) that is polarised (`PolarityOriented Γ L`: each pair
  joins a leaf of some `Xᵢ`, first, to a leaf of some `Xⱼ^⊥`, the indices not compared). Then the
  polarised vehicle of `L` is a member of `⟦⊢ Γ⟧ᵒ` exactly when `L` joins dual atoms and its
  structure is `CorrectMLL`:
  `sequent Γ (oneLinkingVehicle L) ↔ JoinsDual Γ L ∧ (structureOf Γ L).CorrectMLL = true`.
  For a polarised linking the canonical vehicle `vehicle Γ L` is that vehicle, so the same holds of
  it (`vehicle_mem_sequent_iff`).
- *Typing is not stipulated: the tests detect it* (obligation A, `joinsDual_of_mem_sequent`).
  Membership alone forces the two indices of each pair to match.
- *Correctness is detected by the switching tests* (obligation B, `strictOneP_of_mem_sequent`,
  `correctMLL_of_mem_sequent`). Membership puts the vehicle in #356's `StrictOneP`, one class
  against every polarised switching test of the main library, and #356's
  `correctMLL_iff_strictOneP_of_linking` gives `CorrectMLL`, with `JoinsDual` from obligation A.
- *The converse is soundness*: the proof-net soundness of `LocalisedStellar.Soundness`
  (`vehicle_mem_sequent`).
- *With sequentialisation* (`completeness`). Let a member of `⟦⊢ Γ⟧ᵒ` present the polarised
  vehicle of a polarised linking `L`. Then `L` joins dual atoms, its structure is `CorrectMLL`,
  and the member presents the polarised vehicle of a MIX-free derivation of `⊢ Γ` whose linking is
  `L` up to orientation and order (`LinkEquiv`), through the main library's
  `exists_mixFree_derivation_of_correctMLL`.

**What the typing shows, and what it does not.** The basis `Ωᵒ_i(ℓ) = ¬¬{[+ℓ(X)], [+ℓ(i·X)]}`
already encodes the identity of each atom in a payload, `i·X`. What is proved is that unification
and the observation by one class recover typing from that encoding, at every pair of a linking at
once. It is not shown that typing emerges from untyped interaction; `LocalisedStellar.Atoms` says
the same of the axiom.

**The proof.**
- *The adapted switching test* (`adaptedTestWith`). #307's located switching test, flipped at the
  negative leaves and with one variable per ray: at a leaf `w` of `Xᵢ` the one-ray star
  `[−w(pay i)]`, at a leaf of `Xᵢ^⊥` the star `[+w(pay i)]`; at a `⊗` the join of the premises'
  root stars (`joinedUnion`, their variables renamed apart), at a `⅋` the union, its root star the
  premise's that the switching keeps (`adaptedRootStar`). The generic test (`adaptedTest`) has the
  payload `X` at every leaf, the typed one (`typedAdaptedTest`) `i·X` at the leaves of index `i`.
  The typed test is a witness of the dual formula's interface over the generic one
  (`formulaWitness_adaptedTest`: a `⊗` of `C` is a `⅋` of `C^⊥`, whose witnesses join a star of
  each side), so both are members of `⟦C^⊥⟧ᵒ = tests C` (`adaptedTest_mem_tests`,
  `typedAdaptedTest_mem_tests`), and their unions over a placement are tests of it
  (`placedAdaptedTest_mem_placedTests`, `typedPlacedAdaptedTest_mem_placedTests`).
- *Obligation A.* With the test signs, the generic test of `⊢ Γ` is a generic side, the typed one a
  vehicle side and its twin (`placedAdaptedTest_sides`), and the vehicle is a test side for any
  signs (`oneLinkingVehicle_testSide`, no polarity assumed). Membership makes the vehicle
  orthogonal to both tests, and the bridge of `LocalisedStellar.Interface`
  (`orthogonal_iff_jointlySolvable`) gives one substitution per star solving the typed union. At
  the star `[+u(X), −v(X)]` of a pair, the typed test's payloads at `u` and `v` are `i·_` and `j·_`
  for the indices of the two leaves (`typedPlacedAdaptedTest_rayRef`), and the star's one variable
  equates them, so `i = j`.
- *Obligation B.* The generic adapted test and the main library's polarised switching test
  (`polarisedTest`) have one star partition with the test signs: the switching partition
  (`switchingPartition`), one block per component of the switched syntax tree
  (`starPartition_adaptedTest`, `starPartition_locatedTest`, `starPartition_flipAt`,
  `starPartition_placedAdaptedTest_eq_polarisedTest`). Against the adapted test the union with the
  vehicle is a tree (`GenericSide.frame_tree`). Both unions are site-matched, so their dependency
  graphs are the incidence multigraph of the two star partitions
  (`LocalisedStellar.StarPartitions`): the tree goes up to the partitions
  (`GenericSide.siteMatched`) and down to the union with the library's test
  (`VehicleSide.siteMatched`; under the polarity the vehicle is a vehicle side with the member
  signs, `oneLinkingVehicle_vehicleSide`). There every payload is `X`, so one substitution solves
  every link and the tree is one class
  (`RawConstellation.AtMostOnePartner.singleClass_iff_of_linksSolvedBySubstitutions`); a member's
  linking is not empty (`linking_ne_nil_of_mem_sequent`), so the union has a star.

**The key bound.** As in `LocalisedStellar.Soundness`, the site-matched unions keep `ℓ.key < N`
explicit, and `strictOneP_of_mem_sequent` takes `N` from `SitePartition.placed_keys_bounded`, so
no statement here has `N` in it.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: correct saturated classes of the library's ray-injective execution: the bridge
  between one class and one substitution per star, a tree from one class against a generic side,
  and one class from a tree solved by one substitution per star.
- Item 2 [H4]: site rays and their links, through the frames of `LocalisedStellar.TestFrames` and
  the site-matched unions of `LocalisedStellar.StarPartitions`.
- Item 4 [H3, H4] and item 5 [H3]: the universe `𝒰ᵒ` at the leaf sites of `⊢ Γ`, and
  orthogonality.
- Items 6–8 [H1, H2]: relative negation, the basis and the interpretation of every formula: the
  adapted tests are members of `⟦C^⊥⟧ᵒ` through the interfaces of
  `LocalisedStellar.FormulaInterfaces` and `interp_dual`, and the basis's typed generator
  `[+ℓ(i·X)]` and its one-ray tests carry the indices; relocation is not used.
- Item 9: the n-ary interpretation of sequents (`sequent`, `placedTests`), at the root placement.
- Item 10: the polarised vehicle of a linking (`oneLinkingVehicle`) and the canonical vehicle
  (`vehicle`, through `vehicle_of_oriented`).
Item 3 (the selection) is not used: the statements are for the site colours.

**Changes from the research proofs.** The statements are those of the probe, under new names, with
these changes of form, none of content:
- The probe's `Polarised` is the main library's `PolarityOriented`
  (`LocatedOneClassCertification`), the same definition, so it is not declared again.
- The adapted test joins stars by the join of `LocalisedStellar.Interface` (`joinedUnion`, PR 5's
  name for the probe's star `fuse`), whose renaming of variables is the library's `Term.rename`,
  not the probe's `ren` (they agree on every term, `Term.rename_eq_subst`). So `adaptedTestWith`,
  and through it the generic and typed tests, their placement forms and the fourteen statements
  that mention them, change form, not content; `formulaWitness_adaptedTest` also mentions the
  witness family `FormulaWitness` (PR 6's name for the probe's `WitF`), which inherits the same
  change.
- The probe's `ren_idx` is `rename_dot_indexTerm`, PR 6's port of its twin, which names its third
  argument `t` where this probe names it `s`; it is not declared again.
The other changes are in proofs only:
- the probe's lemmas on the rays and stars of a union give way to the library's
  (`RawConstellation.rayRef_disjointUnion`, `RawConstellation.disjointUnion_even` and
  `disjointUnion_odd`), and its bound on the support of a union to
  `ProofStructure.supportBelow_disjointUnion`;
- one class from a solved tree (the probe's `singleClass_iffS`, with `LinksSolvedByS`) is the
  library's `RawConstellation.AtMostOnePartner.singleClass_iff_of_linksSolvedBySubstitutions`,
  with `RawConstellation.LinksSolvedBySubstitutions`, and the probe's `bool_ne_not` is core's
  `Bool.eq_not_self`;
- the probe's partition module is the main library's `SitePartition`, under its names;
- the converse in `oneLinkingVehicle_mem_sequent_iff` is PR 7's `vehicle_mem_sequent`, stated for
  `vehicle Γ L`, by definition the probe's `oneLinkingVehicle (orient Γ L)`, and rewritten by
  `vehicle_of_oriented` where the probe rewrites by `orient_eq_self`.
New, not in the probe: `vehicle_mem_sequent_iff`, the equivalence for the canonical vehicle.

**Scope.** Cut-free MLL without units, MIX-free derivations, sequents at their root placement, in
the localised, restricted reconstruction of `LocalisedStellar.Core`, under the hypotheses H1–H4
that its header states with their support: counting classes, on the library's ray-injective
execution, #292's linear base and stable sites. Not ES2022 as printed: not its Thm 6.11 or
Thm 6.14, not Def 6.9's proof-likeness, not Lemma 6.8; and no equivalence with ES2022's semantics
is claimed.

**What is not claimed.**
- *Completeness for linking vehicles only.* Being proof-like is an essential hypothesis: the
  interpretation has members that are no proof's vehicle, `∅ ∈ ⟦⊢ Xᵢ^⊥⟧ᵒ` among them
  (`LocalisedStellarExamples.empty_mem_sequent_negAtom`), so membership alone is not provability.
  The theorems here are about the polarised vehicles of linkings, and the constellations that
  present them.
- *Polarised linkings only.* `PolarityOriented` is a hypothesis here. Without it the polarity is not
  recovered: on the unbalanced `⊢ X₀^⊥ ⊗ X₀^⊥` the polarised vehicle of the linking of its two
  leaves, in one of its two orientations, is a member, though the linking joins no dual atoms and
  its structure is not `CorrectMLL`. On a balanced sequent a count recovers the polarity from the
  tests, so that completeness needs no polarity hypothesis there. Both are in
  `LocalisedStellar.BalancedCompleteness` (`negLeavesLinking_mem_sequent`, `completeness_balanced`).
- The equivalence asks `Γ ≠ []`, as soundness does (`vehicle_mem_sequent`); `completeness` does
  not.
- The probe's mixed pairs, joining a positive and a negative leaf in either order (`Mixed`,
  `polarised_of_mixed`, `completeness_mixed`), and its `shared_not_test` (one variable per star is
  not a test) stay on the research branch.

**Not here.** The balanced form of completeness and its unbalanced counterexample
(`LocalisedStellar.BalancedCompleteness`), and the normal forms of tests that they use
(`LocalisedStellar.TestNormalForms`); instances, in `LocalisedStellar.CompletenessExamples`.
Statements of the research probe `Probe/V0Completeness.lean` (its sections A and C–G, less what
stays on the research branch, above; branch `research/c3-v0-completeness`, unchanged), under the
names here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open ProofLikeStructure (JoinsDual)

/-! ## The adapted switching test of a formula -/

section Tests

/-- **The star of the adapted test holding the root of the switched tree.** -/
def adaptedRootStar (ϕ : Switching) : Formula → SequentVertex → Nat
  | .atom _, _ => 0
  | .negAtom _, _ => 0
  | .tensor a _, w => 2 * adaptedRootStar ϕ a (child w .left)
  | .par a b, w =>
      if ϕ w then 2 * adaptedRootStar ϕ b (child w .right) + 1
      else 2 * adaptedRootStar ϕ a (child w .left)

/-- **The adapted switching test, payload `pay i` at a leaf of index `i`**: `[−w(pay i)]` at a leaf
`w` of `Xᵢ`, `[+w(pay i)]` at a leaf of `Xᵢ^⊥`; at a `⊗` the join of the premises' root stars, at a
`⅋` the union, its root star the premise's that the switching keeps. -/
def adaptedTestWith (pay : Nat → Term signature) (ϕ : Switching) :
    Formula → SequentVertex → RawConstellation signature
  | .atom i, w => oneRay false (.address w) (pay i)
  | .negAtom i, w => oneRay true (.address w) (pay i)
  | .tensor a b, w => joinedUnion (adaptedTestWith pay ϕ a (child w .left))
      (adaptedRootStar ϕ a (child w .left)) (adaptedTestWith pay ϕ b (child w .right))
      (adaptedRootStar ϕ b (child w .right))
  | .par a b, w =>
      (adaptedTestWith pay ϕ a (child w .left)).disjointUnion
        (adaptedTestWith pay ϕ b (child w .right))

/-- **The generic adapted test**: payload `X` at every leaf. -/
abbrev adaptedTest (ϕ : Switching) := adaptedTestWith (fun _ => X) ϕ

/-- **The typed adapted test**: payload `i·X` at a leaf of index `i`. -/
abbrev typedAdaptedTest (ϕ : Switching) := adaptedTestWith (fun i => dot (indexTerm i) X) ϕ

/-- **The root star of the adapted test is present.** -/
theorem isSome_adaptedRootStar (pay : Nat → Term signature) (ϕ : Switching) :
    ∀ (C : Formula) (w : SequentVertex),
      ((adaptedTestWith pay ϕ C w) (adaptedRootStar ϕ C w)).isSome
  | .atom _, _ => rfl
  | .negAtom _, _ => rfl
  | .tensor a b, w => by
      have ha := isSome_adaptedRootStar pay ϕ a (child w .left)
      have hb := isSome_adaptedRootStar pay ϕ b (child w .right)
      obtain ⟨s₁, h₁⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨s₂, h₂⟩ := Option.isSome_iff_exists.mp hb
      show (joinedUnion _ _ _ _ (2 * adaptedRootStar ϕ a (child w .left))).isSome
      unfold joinedUnion
      simp only [↓reduceIte, h₁, h₂, joinOption, Option.isSome_some]
  | .par a b, w => by
      show ((adaptedTestWith pay ϕ a (child w .left)).disjointUnion
        (adaptedTestWith pay ϕ b (child w .right)) (adaptedRootStar ϕ (.par a b) w)).isSome
      unfold adaptedRootStar
      split
      · rw [RawConstellation.disjointUnion_odd]; exact isSome_adaptedRootStar pay ϕ b _
      · rw [RawConstellation.disjointUnion_even]; exact isSome_adaptedRootStar pay ϕ a _

/-- **The adapted test is a witness of the dual**: the typed test over the generic one, in the
witness family of `C^⊥` (`FormulaWitness`): one-ray members at the atoms, joins at the `⅋`s of
`C^⊥`, unions at its `⊗`s. -/
theorem formulaWitness_adaptedTest (ϕ : Switching) :
    ∀ (C : Formula) (w : SequentVertex),
      FormulaWitness C.dual w (typedAdaptedTest ϕ C w) (adaptedTest ϕ C w)
  | .atom i, _ => ⟨rfl, _, plainTerm_indexX i,
      oneRay_test (plainTerm_indexX i) ⟨Term.var, Term.var, rfl⟩, rfl⟩
  | .negAtom i, _ => ⟨rfl, _, plainTerm_indexX i, generators_mem _ (.inr rfl), rfl⟩
  | .tensor a b, _ => ⟨_, _, _, _, _, _, formulaWitness_adaptedTest ϕ a _,
      formulaWitness_adaptedTest ϕ b _, isSome_adaptedRootStar _ ϕ a _,
      isSome_adaptedRootStar _ ϕ b _, rfl, rfl⟩
  | .par a b, _ => ⟨_, _, _, _, formulaWitness_adaptedTest ϕ a _,
      formulaWitness_adaptedTest ϕ b _, rfl, rfl⟩

/-- **The generic adapted test is a test of `C`**: a generic member of `⟦C^⊥⟧ᵒ = tests C`. -/
theorem adaptedTest_mem_tests (ϕ : Switching) (C : Formula) (w : SequentVertex) :
    tests C w (adaptedTest ϕ C w) := by
  have h := ((interface_interp_of_hasLeafSigns C.dual w (hasLeafSigns_dual C w)).generic
    (formulaWitness_adaptedTest ϕ C w)).1
  rwa [interp_dual] at h

/-- **So is the typed adapted test**: a witness member of `⟦C^⊥⟧ᵒ`. -/
theorem typedAdaptedTest_mem_tests (ϕ : Switching) (C : Formula) (w : SequentVertex) :
    tests C w (typedAdaptedTest ϕ C w) := by
  have h := ((interface_interp_of_hasLeafSigns C.dual w (hasLeafSigns_dual C w)).member
    (formulaWitness_adaptedTest ϕ C w)).1
  rwa [interp_dual] at h

end Tests

/-! ## The adapted tests of a placement, and the vehicle as a test side -/

section Sequent

/-- **The adapted switching test of a placement**: one adapted test per formula, then `∅`. -/
def placedAdaptedTestWith (pay : Nat → Term signature) (ϕ : Switching) :
    Placement → RawConstellation signature
  | [] => emptyConstellation signature
  | (C, w) :: Θ => (adaptedTestWith pay ϕ C w).disjointUnion (placedAdaptedTestWith pay ϕ Θ)

/-- **The generic adapted test of a placement.** -/
abbrev placedAdaptedTest (ϕ : Switching) := placedAdaptedTestWith (fun _ => X) ϕ

/-- **The typed adapted test of a placement.** -/
abbrev typedPlacedAdaptedTest (ϕ : Switching) :=
  placedAdaptedTestWith (fun i => dot (indexTerm i) X) ϕ

/-- **The adapted switching test of a placement is a test of it**, generic payloads. -/
theorem placedAdaptedTest_mem_placedTests (ϕ : Switching) :
    ∀ Θ : Placement, placedTests Θ (placedAdaptedTest ϕ Θ)
  | [] => rfl
  | (C, w) :: Θ => ⟨_, _, adaptedTest_mem_tests ϕ C w, placedAdaptedTest_mem_placedTests ϕ Θ, rfl⟩

/-- **And with typed payloads.** -/
theorem typedPlacedAdaptedTest_mem_placedTests (ϕ : Switching) :
    ∀ Θ : Placement, placedTests Θ (typedPlacedAdaptedTest ϕ Θ)
  | [] => rfl
  | (C, w) :: Θ =>
      ⟨_, _, typedAdaptedTest_mem_tests ϕ C w, typedPlacedAdaptedTest_mem_placedTests ϕ Θ, rfl⟩

/-- **A vehicle side for signs that agree at its sites is one for the other.** -/
theorem VehicleSide.congr {V : RawConstellation signature} {S : StableSite → Prop}
    {σ σ' : StableSite → Bool} (h : VehicleSide V S σ) (hσ : ∀ ℓ, S ℓ → σ ℓ = σ' ℓ) :
    VehicleSide V S σ' := by
  refine ⟨fun {k p x} hx => ?_, fun {ℓ k p k' p' w w'} h1 h2 => ?_⟩
  · obtain ⟨ℓ, w, hℓ, hw, rfl⟩ := h.isSiteRay hx
    exact ⟨ℓ, w, hℓ, hw, by rw [hσ ℓ hℓ]⟩
  · obtain ⟨ℓ₁, w₁, hℓ₁, -, e⟩ := h.isSiteRay h1
    obtain ⟨-, rfl, -⟩ := siteRay_inj e
    rw [← hσ ℓ hℓ₁] at h1 h2
    exact h.uniq h1 h2

/-- **A generic side for signs that agree at its sites is one for the other.** -/
theorem GenericSide.congr {G : RawConstellation signature} {S : StableSite → Prop}
    {σ σ' : StableSite → Bool} (h : GenericSide G S σ) (hσ : ∀ ℓ, S ℓ → σ ℓ = σ' ℓ) :
    GenericSide G S σ' := by
  refine ⟨h.vehicleSide.congr hσ, fun {k p x} hx => ?_, fun {k p p' v ℓ ℓ'} h1 h2 => ?_,
    fun ℓ hℓ => ?_⟩
  · obtain ⟨ℓ, v, rfl⟩ := h.var hx
    exact ⟨ℓ, v, by rw [hσ ℓ (h.vehicleSide.rayRef_siteRay hx).2.1]⟩
  · obtain ⟨-, hℓ, -⟩ := (h.vehicleSide.congr hσ).rayRef_siteRay h1
    obtain ⟨-, hℓ', -⟩ := (h.vehicleSide.congr hσ).rayRef_siteRay h2
    rw [← hσ ℓ hℓ] at h1
    rw [← hσ ℓ' hℓ'] at h2
    exact h.distinct h1 h2
  · obtain ⟨k, p, v, hv⟩ := h.cover ℓ hℓ
    exact ⟨k, p, v, by rw [← hσ ℓ hℓ]; exact hv⟩

/-- **The sides of a placement's adapted tests**: the generic test is a generic side, the typed
one a vehicle side and its twin, with the test signs of the placement. -/
theorem placedAdaptedTest_sides (ϕ : Switching) : ∀ Θ : Placement, PlacedApart Θ →
    GenericSide (placedAdaptedTest ϕ Θ) (placedSites Θ) (fun ℓ => !placedSign Θ ℓ) ∧
      VehicleSide (typedPlacedAdaptedTest ϕ Θ) (placedSites Θ) (fun ℓ => !placedSign Θ ℓ) ∧
        Twin (typedPlacedAdaptedTest ϕ Θ) (placedAdaptedTest ϕ Θ)
  | [], _ => by
      have noS : ∀ ℓ, ¬ placedSites [] ℓ := fun ℓ ⟨c, hc, _⟩ => by cases hc
      have vE : ∀ σ : StableSite → Bool,
          VehicleSide (emptyConstellation signature) (placedSites []) σ :=
        fun σ => ⟨fun h => absurd (rayRef_emptySide.symm.trans h) (by simp),
          fun h => absurd (rayRef_emptySide.symm.trans h) (by simp)⟩
      exact ⟨⟨vE _, fun h => absurd (rayRef_emptySide.symm.trans h) (by simp),
        fun h => absurd (rayRef_emptySide.symm.trans h) (by simp), fun ℓ hℓ => (noS ℓ hℓ).elim⟩,
        vE _, Twin.refl⟩
  | (C, w) :: Θ, h => by
      obtain ⟨g', v', t'⟩ := placedAdaptedTest_sides ϕ Θ h.tail
      have I := interface_interp_of_hasLeafSigns C.dual w (hasLeafSigns_dual C w)
      obtain ⟨-, gC⟩ := I.generic (formulaWitness_adaptedTest ϕ C w)
      obtain ⟨-, vC, tC⟩ := I.member (formulaWitness_adaptedTest ϕ C w)
      rw [formulaSites_dual] at gC vC
      have apart : ∀ ℓ, formulaSites C w ℓ → placedSites Θ ℓ → False :=
        fun ℓ h₁ h₂ => formulaSites_apart_placed h.head ℓ h₁ h₂
      have s₁ : ∀ ℓ, formulaSites C w ℓ → (!leafSign C w ℓ) = !placedSign ((C, w) :: Θ) ℓ :=
        fun ℓ hℓ => by rw [placedSign_eq_leafSign h List.mem_cons_self hℓ]
      have s' : ∀ ℓ, placedSites Θ ℓ → (!placedSign Θ ℓ) = !placedSign ((C, w) :: Θ) ℓ :=
        fun ℓ hℓ => by rw [placedSign_cons_of_placedSites h hℓ]
      rw [placedSites_cons]
      exact ⟨(gC.congr s₁).union (g'.congr s') apart,
        (vC.congr s₁).union (v'.congr s') apart, tC.union t'⟩

/-- **A site of a linking's polarised vehicle has one ray**: two rays at one site are one ray. -/
theorem oneLinkingVehicle_site_unique {L : Links} (hnd : (L.flatMap fun e => [e.1, e.2]).Nodup)
    {k p k' p' : Nat} {b b' : Bool} {ℓ : StableSite} {w w' : Term signature}
    (hx : (oneLinkingVehicle L).rayRef k p = some (siteRay b ℓ w))
    (hx' : (oneLinkingVehicle L).rayRef k' p' = some (siteRay b' ℓ w')) : (k, p) = (k', p') := by
  obtain ⟨hk, H⟩ := oneLinkingVehicle_rayRef hx
  obtain ⟨hk', H'⟩ := oneLinkingVehicle_rayRef hx'
  have e₁ : (p = 0 ∧ ℓ = .address L[k].1) ∨ (p = 1 ∧ ℓ = .address L[k].2) :=
    H.imp (fun ⟨a, b⟩ => ⟨a, (siteRay_inj b).2.1⟩) (fun ⟨a, b⟩ => ⟨a, (siteRay_inj b).2.1⟩)
  have e₂ : (p' = 0 ∧ ℓ = .address L[k'].1) ∨ (p' = 1 ∧ ℓ = .address L[k'].2) :=
    H'.imp (fun ⟨a, b⟩ => ⟨a, (siteRay_inj b).2.1⟩) (fun ⟨a, b⟩ => ⟨a, (siteRay_inj b).2.1⟩)
  have key : ∀ {a a' : SequentVertex}, ℓ = .address a → ℓ = .address a' → a = a' :=
    fun h h' => StableSite.address.inj (h.symm.trans h')
  obtain rfl : k = k' := by
    rcases e₁ with ⟨-, h₁⟩ | ⟨-, h₁⟩ <;> rcases e₂ with ⟨-, h₂⟩ | ⟨-, h₂⟩
    · exact ProofLikeStructure.ends_unique _ hnd k k' hk hk' (.inl rfl) (.inl (key h₁ h₂))
    · exact ProofLikeStructure.ends_unique _ hnd k k' hk hk' (.inl rfl) (.inr (key h₁ h₂))
    · exact ProofLikeStructure.ends_unique _ hnd k k' hk hk' (.inr rfl) (.inl (key h₁ h₂))
    · exact ProofLikeStructure.ends_unique _ hnd k k' hk hk' (.inr rfl) (.inr (key h₁ h₂))
  have hne := ProofLikeStructure.ne_of_nodup_ends _ hnd (List.getElem_mem hk)
  rcases e₁ with ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩ <;> rcases e₂ with ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩
  · rfl
  · exact absurd (key h₁ h₂) hne
  · exact absurd (key h₂ h₁) hne
  · rfl

/-- **The polarised vehicle of a linking is a test side** for any signs: located at the leaves,
one ray at each site. No polarity is assumed. -/
theorem oneLinkingVehicle_testSide {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (σ : StableSite → Bool) :
    TestSide (oneLinkingVehicle L) (placedSites (rootPlacement Γ 0)) σ := by
  have hnd : (L.flatMap fun e => [e.1, e.2]).Nodup :=
    hL.nodup_iff.mpr (ProofLikeStructure.leafVertices_nodup Γ 0)
  refine ⟨fun k p x hx => ?_, fun h h' => oneLinkingVehicle_site_unique hnd h h',
    fun h h' _ => ?_⟩
  · obtain ⟨hk, H⟩ := oneLinkingVehicle_rayRef hx
    have hm := ProofLikeStructure.mem_leafVertices hL (List.getElem_mem hk)
    rw [placedSites_rootPlacement]
    rcases H with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact .inl ⟨_, _, _, ⟨_, ProofLikeStructure.mem_leafVertices_iff.mp hm.1, rfl⟩,
        plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, ⟨_, ProofLikeStructure.mem_leafVertices_iff.mp hm.2, rfl⟩,
        plainTerm_X, rfl⟩
  · have e := oneLinkingVehicle_site_unique hnd h h'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [h] at h'
    exact (Bool.eq_not_self _).mp (siteRay_inj (Option.some.inj h')).1.symm

end Sequent

/-! ## Typing: membership forces matching indices, given the polarity -/

section Typing

/-- **The rays of the typed adapted test**: at a leaf of `C` with literal `Xᵢ` or `Xᵢ^⊥`, the
payload is `i·s`. -/
theorem typedAdaptedTest_rayRef (ϕ : Switching) : ∀ (C : Formula) (w : SequentVertex) {k p : Nat}
    {x : Term signature}, (typedAdaptedTest ϕ C w).rayRef k p = some x →
    ∃ (b : Bool) (π : List Branch) (i : Nat) (s : Term signature),
      x = siteRay b (.address (w.1, w.2 ++ π)) (dot (indexTerm i) s) ∧
      (C.at? π = some (.atom i) ∨ C.at? π = some (.negAtom i))
  | .atom i, w, _, _, _, h => by
      obtain ⟨-, -, rfl⟩ := rayRef_ofList_unaryStar h
      exact ⟨false, [], i, X, by rw [List.append_nil], .inl rfl⟩
  | .negAtom i, w, _, _, _, h => by
      obtain ⟨-, -, rfl⟩ := rayRef_ofList_unaryStar h
      exact ⟨true, [], i, X, by rw [List.append_nil], .inr rfl⟩
  | .tensor a b, w, _, _, _, h => by
      rcases rayRef_joinedUnion h with ⟨k', x₀, h₀, -, rfl⟩ | ⟨k', q, y₀, h₀, H⟩
      · obtain ⟨c, π, i, s, rfl, hπ⟩ := typedAdaptedTest_rayRef ϕ a _ h₀
        by_cases hk : k' = adaptedRootStar ϕ a (child w .left)
        · refine ⟨c, .left :: π, i, Term.rename evenVar s, ?_, hπ⟩
          simp only [hk, ↓reduceIte, rename_siteRay, rename_dot_indexTerm]
          simp only [child, List.append_assoc, List.singleton_append]
        · refine ⟨c, .left :: π, i, s, ?_, hπ⟩
          simp only [hk, ↓reduceIte]
          simp only [child, List.append_assoc, List.singleton_append]
      · obtain ⟨c, π, i, s, rfl, hπ⟩ := typedAdaptedTest_rayRef ϕ b _ h₀
        rcases H with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
        · refine ⟨c, .right :: π, i, Term.rename oddVar s, ?_, hπ⟩
          simp only [child, List.append_assoc, List.singleton_append]
          rw [rename_siteRay, rename_dot_indexTerm]
        · refine ⟨c, .right :: π, i, s, ?_, hπ⟩
          simp only [child, List.append_assoc, List.singleton_append]
  | .par a b, w, _, _, _, h => by
      change ((typedAdaptedTest ϕ a (child w .left)).disjointUnion
        (typedAdaptedTest ϕ b (child w .right))).rayRef _ _ = some _ at h
      rw [RawConstellation.rayRef_disjointUnion] at h
      split at h
      · obtain ⟨c, π, i, s, rfl, hπ⟩ := typedAdaptedTest_rayRef ϕ a _ h
        refine ⟨c, .left :: π, i, s, ?_, hπ⟩
        simp only [child, List.append_assoc, List.singleton_append]
      · obtain ⟨c, π, i, s, rfl, hπ⟩ := typedAdaptedTest_rayRef ϕ b _ h
        refine ⟨c, .right :: π, i, s, ?_, hπ⟩
        simp only [child, List.append_assoc, List.singleton_append]

/-- **The rays of the typed adapted test of a sequent**, conclusion by conclusion. -/
theorem typedPlacedAdaptedTest_rayRef (ϕ : Switching) : ∀ (Γ : List Formula) (m : Nat) {k p : Nat}
    {x : Term signature}, (typedPlacedAdaptedTest ϕ (rootPlacement Γ m)).rayRef k p = some x →
    ∃ (b : Bool) (j : Nat) (π : List Branch) (i : Nat) (s : Term signature) (C : Formula),
      x = siteRay b (.address (m + j, π)) (dot (indexTerm i) s) ∧ Γ[j]? = some C ∧
      (C.at? π = some (.atom i) ∨ C.at? π = some (.negAtom i))
  | [], _, _, _, _, h => absurd (rayRef_emptySide.symm.trans h) (by simp)
  | C :: Γ, m, _, _, _, h => by
      change ((typedAdaptedTest ϕ C (m, [])).disjointUnion
        (typedPlacedAdaptedTest ϕ (rootPlacement Γ (m + 1)))).rayRef _ _ = some _ at h
      rw [RawConstellation.rayRef_disjointUnion] at h
      split at h
      · obtain ⟨c, π, i, s, rfl, hπ⟩ := typedAdaptedTest_rayRef ϕ C _ h
        exact ⟨c, 0, π, i, s, C, by simp, rfl, hπ⟩
      · obtain ⟨c, j, π, i, s, D, rfl, hj, hπ⟩ := typedPlacedAdaptedTest_rayRef ϕ Γ (m + 1) h
        exact ⟨c, j + 1, π, i, s, D, by rw [show m + 1 + j = m + (j + 1) by omega], hj, hπ⟩

theorem isVertex_of_site {Γ : List Formula} {x : SequentVertex} {j : Nat} {π : List Branch}
    {C D : Formula} (e : StableSite.address x = .address (0 + j, π)) (hj : Γ[j]? = some C)
    (hπ : C.at? π = some D) : IsVertex Γ x D := by
  obtain rfl := StableSite.address.inj e
  exact ⟨C, by simpa using hj, hπ⟩

/-- **A leaf of `⊢ Γ` is a site of its root placement.** -/
theorem placedSites_of_isVertex {Γ : List Formula} {x : SequentVertex} {D : Formula}
    (h : IsVertex Γ x D) (hD : D.IsAtomic = true) :
    placedSites (rootPlacement Γ 0) (.address x) := by
  rw [placedSites_rootPlacement]
  exact ⟨x, ⟨D, h, hD⟩, rfl⟩

/-- **The literal at a route of `C` is the literal at that leaf.** -/
theorem literalAt_of_at : ∀ (C : Formula) (w : SequentVertex) (π : List Branch) {L : Formula},
    C.at? π = some L → L.IsAtomic = true →
      LiteralAt C w (.address (w.1, w.2 ++ π)) L (w.1, w.2 ++ π)
  | .atom _, w, [], _, h, _ => by
      cases h; exact ⟨rfl, by simp, by simp⟩
  | .negAtom _, w, [], _, h, _ => by
      cases h; exact ⟨rfl, by simp, by simp⟩
  | .tensor _ _, _, [], _, h, hL => by cases h; cases hL
  | .par _ _, _, [], _, h, hL => by cases h; cases hL
  | .atom _, _, _ :: _, _, h, _ => by cases h
  | .negAtom _, _, _ :: _, _, h, _ => by cases h
  | .tensor a _, w, .left :: π, _, h, hL => .inl (by
      simpa [child, List.append_assoc] using literalAt_of_at a (child w .left) π h hL)
  | .tensor _ b, w, .right :: π, _, h, hL => .inr (by
      simpa [child, List.append_assoc] using literalAt_of_at b (child w .right) π h hL)
  | .par a _, w, .left :: π, _, h, hL => .inl (by
      simpa [child, List.append_assoc] using literalAt_of_at a (child w .left) π h hL)
  | .par _ b, w, .right :: π, _, h, hL => .inr (by
      simpa [child, List.append_assoc] using literalAt_of_at b (child w .right) π h hL)

/-- **A leaf of `⊢ Γ` carries its literal in the root placement.** -/
theorem placedLiteral_of_isVertex {Γ : List Formula} {x : SequentVertex} {L : Formula}
    (h : IsVertex Γ x L) (hL : L.IsAtomic = true) :
    PlacedLiteral (rootPlacement Γ 0) (.address x) L := by
  obtain ⟨B, hB, hx⟩ := h
  have hc := mem_rootPlacement_of (Γ := Γ) 0 x.1 hB
  rw [Nat.zero_add] at hc
  have := literalAt_of_at B (x.1, []) x.2 hx hL
  simp only [List.nil_append] at this
  exact ⟨_, hc, _, this⟩

/-- **The sign of the root placement at a leaf of `Xᵢ` is `+`.** -/
theorem placedSign_of_isVertex_atom {Γ : List Formula} {x : SequentVertex} {i : Nat}
    (h : IsVertex Γ x (.atom i)) : placedSign (rootPlacement Γ 0) (.address x) = true :=
  placedSign_eq_literalSign (rootPlacement_apart Γ 0) (placedLiteral_of_isVertex h rfl)

/-- **The sign of the root placement at a leaf of `Xᵢ^⊥` is `−`.** -/
theorem placedSign_of_isVertex_negAtom {Γ : List Formula} {x : SequentVertex} {i : Nat}
    (h : IsVertex Γ x (.negAtom i)) : placedSign (rootPlacement Γ 0) (.address x) = false :=
  placedSign_eq_literalSign (rootPlacement_apart Γ 0) (placedLiteral_of_isVertex h rfl)

/-- **Obligation A, typing.** For a linking of `⊢ Γ` whose pairs join a positive leaf, first, to a
negative one (`PolarityOriented`), membership of its polarised vehicle in `⟦⊢ Γ⟧ᵒ` forces the
indices to match: the linking joins dual atoms. Against the typed adapted test, with payloads
`i·X` (a test, `typedPlacedAdaptedTest_mem_placedTests`), the bridge
(`orthogonal_iff_jointlySolvable`, over the generic adapted test, also a test) gives one
substitution per star; at the vehicle's star `[+u(X), −v(X)]` it equates `i·_` with `j·_`. -/
theorem joinsDual_of_mem_sequent {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (hp : PolarityOriented Γ L) (h : sequent Γ (oneLinkingVehicle L)) : JoinsDual Γ L := by
  have hΘ := rootPlacement_apart Γ 0
  obtain ⟨gG, vW, tw⟩ := placedAdaptedTest_sides (fun _ => false) (rootPlacement Γ 0) hΘ
  have pV := oneLinkingVehicle_testSide hL (fun ℓ => !placedSign (rootPlacement Γ 0) ℓ)
  have hGV := h.2 _ (placedAdaptedTest_mem_placedTests (fun _ => false) (rootPlacement Γ 0))
  have hWV := h.2 _ (typedPlacedAdaptedTest_mem_placedTests (fun _ => false) (rootPlacement Γ 0))
  have hty : PairwiseUnifiable (typedPlacedAdaptedTest (fun _ => false) (rootPlacement Γ 0))
      (oneLinkingVehicle L) (fun ℓ => !placedSign (rootPlacement Γ 0) ℓ) :=
    fun {ℓ k p k' p' w t} _ ht => by
      obtain ⟨hk, H⟩ := oneLinkingVehicle_rayRef ht
      rcases H with ⟨-, e⟩ | ⟨-, e⟩ <;> obtain ⟨-, -, rfl⟩ := siteRay_inj e <;>
        exact (unifiable_X w).symm
  obtain ⟨κ, hκ⟩ := (orthogonal_iff_jointlySolvable vW gG tw pV hGV hty).mp hWV
  have idx : ∀ {x : SequentVertex} {L' : Formula} {i : Nat}, IsVertex Γ x L' →
      (L' = .atom i ∨ L' = .negAtom i) → ∃ k p s,
        (typedPlacedAdaptedTest (fun _ => false) (rootPlacement Γ 0)).rayRef k p =
          some (siteRay (!placedSign (rootPlacement Γ 0) (.address x)) (.address x)
            (dot (indexTerm i) s)) := by
    intro x L' i hx hL'
    have hS : placedSites (rootPlacement Γ 0) (.address x) :=
      placedSites_of_isVertex hx (by rcases hL' with rfl | rfl <;> rfl)
    obtain ⟨k, p, v, hg⟩ := gG.cover _ hS
    obtain ⟨w', hw'⟩ := tw.bwd hg
    obtain ⟨c, j, π, i', s, C, e, hj, hπ⟩ := typedPlacedAdaptedTest_rayRef (fun _ => false) Γ 0 hw'
    obtain ⟨-, e2, rfl⟩ := siteRay_inj e
    have hD : ∀ D, C.at? π = some D → L' = D := fun D hD =>
      isVertex_functional hx (isVertex_of_site e2 hj hD)
    have hii : i' = i := by
      rcases hπ with hπ | hπ <;> rcases hL' with rfl | rfl
      · cases hD _ hπ; rfl
      · cases hD _ hπ
      · cases hD _ hπ
      · cases hD _ hπ; rfl
    subst hii
    exact ⟨k, p, s, hw'⟩
  intro e he
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hp _ he
  obtain ⟨k₁, p₁, s₁, h₁⟩ := idx hi (.inl rfl)
  obtain ⟨k₂, p₂, s₂, h₂⟩ := idx hj (.inr rfl)
  have v₁ : (oneLinkingVehicle L).rayRef n 0 =
      some (siteRay (!(!placedSign (rootPlacement Γ 0) (.address L[n].1))) (.address L[n].1)
        X) := by
    rw [Bool.not_not, placedSign_of_isVertex_atom hi]; exact rayRef_oneLinkingVehicle_zero L hn
  have v₂ : (oneLinkingVehicle L).rayRef n 1 =
      some (siteRay (!(!placedSign (rootPlacement Γ 0) (.address L[n].2))) (.address L[n].2)
        X) := by
    rw [Bool.not_not, placedSign_of_isVertex_negAtom hj]; exact rayRef_oneLinkingVehicle_one L hn
  have e₁ := hκ _ _ _ _ _ _ _ h₁ v₁
  have e₂ := hκ _ _ _ _ _ _ _ h₂ v₂
  rw [subst_dot, subst_indexTerm] at e₁ e₂
  obtain rfl := indexTerm_injective (dot_inj (e₁.trans e₂.symm)).1
  exact ⟨.atom i, hi, rfl, hj⟩

end Typing

/-! ## The switching partition, from both tests -/

section Partitions

open SitePartition (Part)

/-- **One block**, `R × R`. -/
def block (R : StableSite → Prop) : Part := fun x y => R x ∧ R y

/-- **The root block of the switching**: the leaves the switching keeps joined to the root. -/
def rootSites (ϕ : Switching) : Formula → SequentVertex → StableSite → Prop
  | .atom _, w => fun ℓ => ℓ = .address w
  | .negAtom _, w => fun ℓ => ℓ = .address w
  | .tensor a b, w => fun ℓ => rootSites ϕ a (child w .left) ℓ ∨ rootSites ϕ b (child w .right) ℓ
  | .par a b, w => if ϕ w then rootSites ϕ b (child w .right) else rootSites ϕ a (child w .left)

/-- **The other blocks**: a par cuts off the premise its switching drops. -/
def restPartition (ϕ : Switching) : Formula → SequentVertex → Part
  | .atom _, _ => SitePartition.empty
  | .negAtom _, _ => SitePartition.empty
  | .tensor a b, w =>
      SitePartition.union (restPartition ϕ a (child w .left)) (restPartition ϕ b (child w .right))
  | .par a b, w =>
      if ϕ w then
        SitePartition.union
          (SitePartition.union (block (rootSites ϕ a (child w .left)))
            (restPartition ϕ a (child w .left)))
          (restPartition ϕ b (child w .right))
      else
        SitePartition.union (restPartition ϕ a (child w .left))
          (SitePartition.union (block (rootSites ϕ b (child w .right)))
            (restPartition ϕ b (child w .right)))

/-- **The switching partition** of the leaves of `C` at `w`: one block per component of the
switched syntax tree. -/
def switchingPartition (ϕ : Switching) (C : Formula) (w : SequentVertex) : Part :=
  SitePartition.union (block (rootSites ϕ C w)) (restPartition ϕ C w)

theorem rootSites_par (ϕ : Switching) (a b : Formula) (w : SequentVertex) :
    rootSites ϕ (.par a b) w =
      if ϕ w then rootSites ϕ b (child w .right) else rootSites ϕ a (child w .left) := rfl

theorem restPartition_par (ϕ : Switching) (a b : Formula) (w : SequentVertex) :
    restPartition ϕ (.par a b) w =
      if ϕ w then
        SitePartition.union
          (SitePartition.union (block (rootSites ϕ a (child w .left)))
            (restPartition ϕ a (child w .left)))
          (restPartition ϕ b (child w .right))
      else
        SitePartition.union (restPartition ϕ a (child w .left))
          (SitePartition.union (block (rootSites ϕ b (child w .right)))
            (restPartition ϕ b (child w .right))) := rfl

theorem formulaSites_of_rootSites (ϕ : Switching) :
    ∀ (C : Formula) (w : SequentVertex) {ℓ : StableSite}, rootSites ϕ C w ℓ → formulaSites C w ℓ
  | .atom _, _, _, h => h
  | .negAtom _, _, _, h => h
  | .tensor a b, w, _, h => h.elim (fun h => .inl (formulaSites_of_rootSites ϕ a _ h))
      (fun h => .inr (formulaSites_of_rootSites ϕ b _ h))
  | .par a b, w, ℓ, h => by
      unfold rootSites at h
      split at h
      · exact .inr (formulaSites_of_rootSites ϕ b _ h)
      · exact .inl (formulaSites_of_rootSites ϕ a _ h)

theorem rootSites_nonempty (ϕ : Switching) :
    ∀ (C : Formula) (w : SequentVertex), ∃ ℓ, rootSites ϕ C w ℓ
  | .atom _, w => ⟨.address w, rfl⟩
  | .negAtom _, w => ⟨.address w, rfl⟩
  | .tensor a _, w => let ⟨ℓ, h⟩ := rootSites_nonempty ϕ a (child w .left); ⟨ℓ, .inl h⟩
  | .par a b, w => by
      unfold rootSites
      split
      · exact rootSites_nonempty ϕ b _
      · exact rootSites_nonempty ϕ a _

/-- **The other blocks lie in the formula's sites, off the root block.** -/
theorem restPartition_facts (ϕ : Switching) :
    ∀ (C : Formula) (w : SequentVertex) {x y : StableSite}, restPartition ϕ C w x y →
      formulaSites C w x ∧ formulaSites C w y ∧ ¬ rootSites ϕ C w x ∧ ¬ rootSites ϕ C w y
  | .atom _, _, _, _, h => h.elim
  | .negAtom _, _, _, _, h => h.elim
  | .tensor a b, w, x, y, h => by
      have ap := formulaSites_apart a b w
      rcases h with h | h
      · obtain ⟨hx, hy, nx, ny⟩ := restPartition_facts ϕ a _ h
        exact ⟨.inl hx, .inl hy,
          fun h => h.elim nx fun h => ap x hx (formulaSites_of_rootSites ϕ b _ h),
          fun h => h.elim ny fun h => ap y hy (formulaSites_of_rootSites ϕ b _ h)⟩
      · obtain ⟨hx, hy, nx, ny⟩ := restPartition_facts ϕ b _ h
        exact ⟨.inr hx, .inr hy,
          fun h => h.elim (fun h => ap x (formulaSites_of_rootSites ϕ a _ h) hx) nx,
          fun h => h.elim (fun h => ap y (formulaSites_of_rootSites ϕ a _ h) hy) ny⟩
  | .par a b, w, x, y, h => by
      have ap := formulaSites_apart a b w
      unfold restPartition at h
      unfold rootSites
      split at h
      · simp only [↓reduceIte, *]
        rcases h with (⟨hx, hy⟩ | h) | h
        · exact ⟨.inl (formulaSites_of_rootSites ϕ a _ hx),
            .inl (formulaSites_of_rootSites ϕ a _ hy),
            fun h => ap x (formulaSites_of_rootSites ϕ a _ hx) (formulaSites_of_rootSites ϕ b _ h),
            fun h => ap y (formulaSites_of_rootSites ϕ a _ hy) (formulaSites_of_rootSites ϕ b _ h)⟩
        · obtain ⟨hx, hy, -, -⟩ := restPartition_facts ϕ a _ h
          exact ⟨.inl hx, .inl hy, fun h => ap x hx (formulaSites_of_rootSites ϕ b _ h),
            fun h => ap y hy (formulaSites_of_rootSites ϕ b _ h)⟩
        · obtain ⟨hx, hy, nx, ny⟩ := restPartition_facts ϕ b _ h
          exact ⟨.inr hx, .inr hy, nx, ny⟩
      · simp only [*]
        rcases h with h | (⟨hx, hy⟩ | h)
        · obtain ⟨hx, hy, nx, ny⟩ := restPartition_facts ϕ a _ h
          exact ⟨.inl hx, .inl hy, nx, ny⟩
        · exact ⟨.inr (formulaSites_of_rootSites ϕ b _ hx),
            .inr (formulaSites_of_rootSites ϕ b _ hy),
            fun h => ap x (formulaSites_of_rootSites ϕ a _ h) (formulaSites_of_rootSites ϕ b _ hx),
            fun h => ap y (formulaSites_of_rootSites ϕ a _ h) (formulaSites_of_rootSites ϕ b _ hy)⟩
        · obtain ⟨hx, hy, -, -⟩ := restPartition_facts ϕ b _ h
          exact ⟨.inr hx, .inr hy, fun h => ap x (formulaSites_of_rootSites ϕ a _ h) hx,
            fun h => ap y (formulaSites_of_rootSites ϕ a _ h) hy⟩

/-- **Fusing two root blocks**: `SitePartition.fuse`, the main library's fusion of a block of each
of two partitions, at a site of the block `Ra` of one and of the block `Rb` of the other, gives the
one block `Ra ∪ Rb` with the other blocks of both, when these avoid `Ra` and `Rb`. At a `⊗` the
adapted test joins the premises' root stars, and its star partition is such a fusion
(`starPartition_joinedUnion`). -/
theorem fuse_union_block {Ra Rb : StableSite → Prop} {Pa Pb : Part} {x₀ y₀ : StableSite}
    (hx : Ra x₀) (hy : Rb y₀) (hPa : ∀ {x y}, Pa x y → ¬ Ra x ∧ ¬ Ra y)
    (hPb : ∀ {x y}, Pb x y → ¬ Rb x ∧ ¬ Rb y) :
    SitePartition.fuse (SitePartition.union (block Ra) Pa)
        (SitePartition.union (block Rb) Pb) x₀ y₀ =
      SitePartition.union (block fun ℓ => Ra ℓ ∨ Rb ℓ) (SitePartition.union Pa Pb) := by
  have ea : ∀ x, SitePartition.union (block Ra) Pa x x₀ ↔ Ra x := fun x =>
    ⟨fun h => h.elim (·.1) fun h => absurd hx (hPa h).2, fun h => .inl ⟨h, hx⟩⟩
  have eb : ∀ y, SitePartition.union (block Rb) Pb y y₀ ↔ Rb y := fun y =>
    ⟨fun h => h.elim (·.1) fun h => absurd hy (hPb h).2, fun h => .inl ⟨h, hy⟩⟩
  funext x y
  apply propext
  unfold SitePartition.fuse
  rw [ea, ea, eb, eb]
  unfold SitePartition.union block
  constructor
  · rintro ((⟨h1, h2⟩ | h) | (⟨h1, h2⟩ | h) | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .inl ⟨.inl h1, .inl h2⟩
    · exact .inr (.inl h)
    · exact .inl ⟨.inr h1, .inr h2⟩
    · exact .inr (.inr h)
    · exact .inl ⟨.inl h1, .inr h2⟩
    · exact .inl ⟨.inr h1, .inl h2⟩
  · rintro (⟨h1 | h1, h2 | h2⟩ | h | h)
    · exact .inl (.inl ⟨h1, h2⟩)
    · exact .inr (.inr (.inl ⟨h1, h2⟩))
    · exact .inr (.inr (.inr ⟨h1, h2⟩))
    · exact .inr (.inl (.inl ⟨h1, h2⟩))
    · exact .inl (.inr h)
    · exact .inr (.inl (.inr h))

theorem isNegativeLeaf_left {a b : Formula} {w : SequentVertex} {ℓ : StableSite}
    (h : formulaSites a (child w .left) ℓ) :
    isNegativeLeaf (.tensor a b) w ℓ = isNegativeLeaf a (child w .left) ℓ ∧
      isNegativeLeaf (.par a b) w ℓ = isNegativeLeaf a (child w .left) ℓ := by
  have h' := isNegativeLeaf_of_not_formulaSites b (child w .right) ℓ
    fun h' => formulaSites_apart a b w ℓ h h'
  simp only [isNegativeLeaf, h', Bool.or_false, and_self]

theorem isNegativeLeaf_right {a b : Formula} {w : SequentVertex} {ℓ : StableSite}
    (h : formulaSites b (child w .right) ℓ) :
    isNegativeLeaf (.tensor a b) w ℓ = isNegativeLeaf b (child w .right) ℓ ∧
      isNegativeLeaf (.par a b) w ℓ = isNegativeLeaf b (child w .right) ℓ := by
  have h' := isNegativeLeaf_of_not_formulaSites a (child w .left) ℓ
    fun h' => formulaSites_apart a b w ℓ h' h
  simp only [isNegativeLeaf, h', Bool.false_or, and_self]

/-- **The adapted test is a vehicle side** with the test signs (`isNegativeLeaf`). -/
theorem adaptedTest_vehicleSide (ϕ : Switching) (C : Formula) (w : SequentVertex)
    {σ : StableSite → Bool} (hσ : ∀ ℓ, formulaSites C w ℓ → σ ℓ = isNegativeLeaf C w ℓ) :
    VehicleSide (adaptedTest ϕ C w) (formulaSites C w) σ := by
  have h := ((interface_interp_of_hasLeafSigns C.dual w (hasLeafSigns_dual C w)).generic
    (formulaWitness_adaptedTest ϕ C w)).2.vehicleSide
  rw [formulaSites_dual] at h
  exact h.congr fun ℓ hℓ => by simp only [leafSign, Bool.not_not, hσ ℓ hℓ]

/-- **The root star of the adapted test holds the root block.** -/
theorem holdsSite_adaptedRootStar (ϕ : Switching) :
    ∀ (C : Formula) (w : SequentVertex) {σ : StableSite → Bool},
      (∀ ℓ, formulaSites C w ℓ → σ ℓ = isNegativeLeaf C w ℓ) → ∀ {ℓ : StableSite},
        rootSites ϕ C w ℓ → HoldsSite (adaptedTest ϕ C w) σ (adaptedRootStar ϕ C w) ℓ
  | .atom _, w, σ, hσ, _, rfl => ⟨0, X, by rw [hσ _ rfl]; simp [isNegativeLeaf]; rfl⟩
  | .negAtom _, w, σ, hσ, _, rfl => ⟨0, X, by rw [hσ _ rfl]; simp [isNegativeLeaf]; rfl⟩
  | .tensor a b, w, σ, hσ, ℓ, h => by
      have hσa : ∀ ℓ, formulaSites a (child w .left) ℓ →
          σ ℓ = isNegativeLeaf a (child w .left) ℓ :=
        fun ℓ hℓ => (hσ ℓ (.inl hℓ)).trans (isNegativeLeaf_left hℓ).1
      have hσb : ∀ ℓ, formulaSites b (child w .right) ℓ →
          σ ℓ = isNegativeLeaf b (child w .right) ℓ :=
        fun ℓ hℓ => (hσ ℓ (.inr hℓ)).trans (isNegativeLeaf_right hℓ).1
      have oa := isSome_adaptedRootStar (fun _ => X) ϕ a (child w .left)
      have ob := isSome_adaptedRootStar (fun _ => X) ϕ b (child w .right)
      show HoldsSite (joinedUnion (adaptedTest ϕ a (child w .left))
        (adaptedRootStar ϕ a (child w .left)) (adaptedTest ϕ b (child w .right))
        (adaptedRootStar ϕ b (child w .right))) σ (2 * adaptedRootStar ϕ a (child w .left)) ℓ
      rcases h with h | h
      · obtain ⟨p, t, ht⟩ := holdsSite_adaptedRootStar ϕ a _ hσa h
        exact ⟨p, Term.rename evenVar t, by
          rw [rayRef_joinedUnion_joined_left ob ht, rename_siteRay]⟩
      · obtain ⟨q, t, ht⟩ := holdsSite_adaptedRootStar ϕ b _ hσb h
        exact ⟨starSize (adaptedTest ϕ a (child w .left)) (adaptedRootStar ϕ a (child w .left)) + q,
          Term.rename oddVar t, by rw [rayRef_joinedUnion_joined_right oa ht, rename_siteRay]⟩
  | .par a b, w, σ, hσ, ℓ, h => by
      have hσa : ∀ ℓ, formulaSites a (child w .left) ℓ →
          σ ℓ = isNegativeLeaf a (child w .left) ℓ :=
        fun ℓ hℓ => (hσ ℓ (.inl hℓ)).trans (isNegativeLeaf_left hℓ).2
      have hσb : ∀ ℓ, formulaSites b (child w .right) ℓ →
          σ ℓ = isNegativeLeaf b (child w .right) ℓ :=
        fun ℓ hℓ => (hσ ℓ (.inr hℓ)).trans (isNegativeLeaf_right hℓ).2
      show HoldsSite ((adaptedTest ϕ a (child w .left)).disjointUnion
        (adaptedTest ϕ b (child w .right))) σ (adaptedRootStar ϕ (.par a b) w) ℓ
      unfold rootSites at h
      unfold adaptedRootStar
      split at h
      · simp only [*, ↓reduceIte]
        exact holdsSite_disjointUnion_odd.mpr (holdsSite_adaptedRootStar ϕ b _ hσb h)
      · simp only [*]
        exact holdsSite_disjointUnion_even.mpr (holdsSite_adaptedRootStar ϕ a _ hσa h)

/-- **The star partition of the adapted test is the switching partition.** -/
theorem starPartition_adaptedTest (ϕ : Switching) :
    ∀ (C : Formula) (w : SequentVertex) {σ : StableSite → Bool},
      (∀ ℓ, formulaSites C w ℓ → σ ℓ = isNegativeLeaf C w ℓ) →
        starPartition (adaptedTest ϕ C w) σ = switchingPartition ϕ C w
  | .atom _, w, σ, hσ => by
      show starPartition (oneRay false (.address w) X) σ = _
      rw [starPartition_oneRay (by rw [hσ _ rfl]; simp [isNegativeLeaf])]
      funext x y
      exact propext ⟨fun h => .inl h, fun h => h.elim id False.elim⟩
  | .negAtom _, w, σ, hσ => by
      show starPartition (oneRay true (.address w) X) σ = _
      rw [starPartition_oneRay (by rw [hσ _ rfl]; simp [isNegativeLeaf])]
      funext x y
      exact propext ⟨fun h => .inl h, fun h => h.elim id False.elim⟩
  | .tensor a b, w, σ, hσ => by
      have hσa : ∀ ℓ, formulaSites a (child w .left) ℓ →
          σ ℓ = isNegativeLeaf a (child w .left) ℓ :=
        fun ℓ hℓ => (hσ ℓ (.inl hℓ)).trans (isNegativeLeaf_left hℓ).1
      have hσb : ∀ ℓ, formulaSites b (child w .right) ℓ →
          σ ℓ = isNegativeLeaf b (child w .right) ℓ :=
        fun ℓ hℓ => (hσ ℓ (.inr hℓ)).trans (isNegativeLeaf_right hℓ).1
      obtain ⟨x, hx⟩ := rootSites_nonempty ϕ a (child w .left)
      obtain ⟨y, hy⟩ := rootSites_nonempty ϕ b (child w .right)
      show starPartition (joinedUnion _ _ _ _) σ = _
      rw [starPartition_joinedUnion (adaptedTest_vehicleSide ϕ a _ hσa)
        (adaptedTest_vehicleSide ϕ b _ hσb) (holdsSite_adaptedRootStar ϕ a _ hσa hx)
        (holdsSite_adaptedRootStar ϕ b _ hσb hy), starPartition_adaptedTest ϕ a _ hσa,
        starPartition_adaptedTest ϕ b _ hσb]
      exact fuse_union_block hx hy (fun h => (restPartition_facts ϕ a _ h).2.2)
        (fun h => (restPartition_facts ϕ b _ h).2.2)
  | .par a b, w, σ, hσ => by
      have hσa : ∀ ℓ, formulaSites a (child w .left) ℓ →
          σ ℓ = isNegativeLeaf a (child w .left) ℓ :=
        fun ℓ hℓ => (hσ ℓ (.inl hℓ)).trans (isNegativeLeaf_left hℓ).2
      have hσb : ∀ ℓ, formulaSites b (child w .right) ℓ →
          σ ℓ = isNegativeLeaf b (child w .right) ℓ :=
        fun ℓ hℓ => (hσ ℓ (.inr hℓ)).trans (isNegativeLeaf_right hℓ).2
      show starPartition ((adaptedTest ϕ a (child w .left)).disjointUnion
        (adaptedTest ϕ b (child w .right))) σ = _
      rw [starPartition_disjointUnion, starPartition_adaptedTest ϕ a _ hσa,
        starPartition_adaptedTest ϕ b _ hσb]
      funext x y
      apply propext
      show ((_ ∨ _) ∨ (_ ∨ _)) ↔
        (block (rootSites ϕ (.par a b) w) x y ∨ restPartition ϕ (.par a b) w x y)
      rw [rootSites_par, restPartition_par]
      cases ϕ w
      · simp only [Bool.false_eq_true, ↓reduceIte]
        show _ ↔ (_ ∨ (_ ∨ (_ ∨ _)))
        constructor
        · rintro ((h | h) | (h | h))
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr h))
        · rintro (h | h | h | h)
          · exact .inl (.inl h)
          · exact .inl (.inr h)
          · exact .inr (.inl h)
          · exact .inr (.inr h)
      · simp only [↓reduceIte]
        show _ ↔ (_ ∨ ((_ ∨ _) ∨ _))
        constructor
        · rintro ((h | h) | (h | h))
          · exact .inr (.inl (.inl h))
          · exact .inr (.inl (.inr h))
          · exact .inl h
          · exact .inr (.inr h)
        · rintro (h | (h | h) | h)
          · exact .inr (.inl h)
          · exact .inl (.inl h)
          · exact .inl (.inr h)
          · exact .inr (.inr h)

/-- **A one-star constellation holds the sites of its rays.** -/
theorem holdsSite_ofList_listStar {l : List (Term signature)} {s : StableSite → Bool} {k : Nat}
    {ℓ : StableSite} :
    HoldsSite (RawConstellation.ofList [listStar l]) s k ℓ ↔
      k = 0 ∧ ∃ t, siteRay (s ℓ) ℓ t ∈ l := by
  unfold HoldsSite
  simp only [rayRef_ofList_listStar]
  constructor
  · rintro ⟨p, t, h⟩
    split at h
    · exact ⟨by assumption, t, List.mem_iff_getElem?.mpr ⟨p, h⟩⟩
    · cases h
  · rintro ⟨rfl, t, h⟩
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp h
    exact ⟨p, t, by simpa using hp⟩

/-- **The root star of the library's located test holds the root block.** -/
theorem exists_mem_testRoot_iff (ϕ : Switching) :
    ∀ (C : Formula) (w : SequentVertex) {ℓ : StableSite},
      (∃ t, siteRay false ℓ t ∈ testRoot ϕ C w) ↔ rootSites ϕ C w ℓ
  | .atom _, w, ℓ => ⟨fun ⟨t, h⟩ => ((siteRay_inj (List.mem_singleton.mp h)).2.1),
      fun h => ⟨X, by rw [h]; exact List.mem_singleton.mpr rfl⟩⟩
  | .negAtom _, w, ℓ => ⟨fun ⟨t, h⟩ => ((siteRay_inj (List.mem_singleton.mp h)).2.1),
      fun h => ⟨X, by rw [h]; exact List.mem_singleton.mpr rfl⟩⟩
  | .tensor a b, w, ℓ => by
      simp only [testRoot, List.mem_append, exists_or, exists_mem_testRoot_iff ϕ a,
        exists_mem_testRoot_iff ϕ b]
      rfl
  | .par a b, w, ℓ => by
      unfold testRoot rootSites
      split
      · exact exists_mem_testRoot_iff ϕ b _
      · exact exists_mem_testRoot_iff ϕ a _

theorem starPartition_testRoot (ϕ : Switching) (C : Formula) (w : SequentVertex) :
    starPartition (RawConstellation.ofList [listStar (testRoot ϕ C w)]) (fun _ => false) =
      block (rootSites ϕ C w) := by
  funext x y
  apply propext
  unfold starPartition
  simp only [holdsSite_ofList_listStar]
  constructor
  · rintro ⟨k, ⟨-, hx⟩, ⟨-, hy⟩⟩
    exact ⟨(exists_mem_testRoot_iff ϕ C w).mp hx, (exists_mem_testRoot_iff ϕ C w).mp hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨0, ⟨rfl, (exists_mem_testRoot_iff ϕ C w).mpr hx⟩,
      ⟨rfl, (exists_mem_testRoot_iff ϕ C w).mpr hy⟩⟩

theorem starPartition_testRest (ϕ : Switching) : ∀ (C : Formula) (w : SequentVertex),
    starPartition (testRest ϕ C w) (fun _ => false) = restPartition ϕ C w
  | .atom _, _ => starPartition_empty _
  | .negAtom _, _ => starPartition_empty _
  | .tensor a b, w => by
      show starPartition ((testRest ϕ a _).disjointUnion (testRest ϕ b _)) _ = _
      rw [starPartition_disjointUnion, starPartition_testRest ϕ a, starPartition_testRest ϕ b]
      rfl
  | .par a b, w => by
      unfold testRest restPartition
      split
      · rw [starPartition_disjointUnion, starPartition_disjointUnion, starPartition_testRoot,
          starPartition_testRest ϕ a, starPartition_testRest ϕ b]
      · rw [starPartition_disjointUnion, starPartition_disjointUnion, starPartition_testRoot,
          starPartition_testRest ϕ a, starPartition_testRest ϕ b]

/-- **The star partition of the library's located test is the switching partition.** -/
theorem starPartition_locatedTest (ϕ : Switching) (C : Formula) (w : SequentVertex) :
    starPartition (locatedTest ϕ C w) (fun _ => false) = switchingPartition ϕ C w := by
  unfold locatedTest
  rw [starPartition_disjointUnion, starPartition_testRoot, starPartition_testRest]
  rfl

end Partitions

/-! ## Switching correctness under polarity -/

section Correctness

open SitePartition (Part)

/-- **The switching partition of a sequent's leaves**, its formulas at their roots from `m`. -/
def sequentSwitchingPartition (ϕ : Switching) : List Formula → Nat → Part
  | [], _ => SitePartition.empty
  | C :: Γ, m =>
      SitePartition.union (switchingPartition ϕ C (m, [])) (sequentSwitchingPartition ϕ Γ (m + 1))

theorem starPartition_placedAdaptedTest (ϕ : Switching) :
    ∀ (Γ : List Formula) (m : Nat) {σ : StableSite → Bool},
      (∀ c ∈ rootPlacement Γ m, ∀ ℓ, formulaSites c.1 c.2 ℓ → σ ℓ = isNegativeLeaf c.1 c.2 ℓ) →
        starPartition (placedAdaptedTest ϕ (rootPlacement Γ m)) σ = sequentSwitchingPartition ϕ Γ m
  | [], _, _, _ => starPartition_empty _
  | C :: Γ, m, σ, hσ => by
      show starPartition ((adaptedTest ϕ C (m, [])).disjointUnion
        (placedAdaptedTest ϕ (rootPlacement Γ (m + 1)))) σ = _
      rw [starPartition_disjointUnion, starPartition_adaptedTest ϕ C _ (hσ _ List.mem_cons_self),
        starPartition_placedAdaptedTest ϕ Γ (m + 1) fun c hc => hσ c (List.mem_cons_of_mem _ hc)]
      rfl

theorem starPartition_conclusionsTest (ϕ : Switching) : ∀ (Γ : List Formula) (m : Nat),
    starPartition (conclusionsTest ϕ (LocatedBasis.indexed Γ m)) (fun _ => false) =
      sequentSwitchingPartition ϕ Γ m
  | [], _ => starPartition_empty _
  | C :: Γ, m => by
      show starPartition ((locatedTest ϕ C (m, [])).disjointUnion
        (conclusionsTest ϕ (LocatedBasis.indexed Γ (m + 1)))) _ = _
      rw [starPartition_disjointUnion, starPartition_locatedTest,
        starPartition_conclusionsTest ϕ Γ (m + 1)]
      rfl

/-- **The flip moves the signs of the stars that hold a site.** -/
theorem holdsSite_flipAt {N : StableSite → Prop} {Φ : RawConstellation signature}
    {σ : StableSite → Bool} {k : Nat} {ℓ : StableSite} :
    HoldsSite (flipAt N Φ) σ k ℓ ↔ HoldsSite Φ (fun ℓ => flipPolarity N ℓ.colour (σ ℓ)) k ℓ := by
  unfold HoldsSite
  simp only [RawConstellation.rayRef_mapRays]
  constructor
  · rintro ⟨p, t, h⟩
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp h
    refine ⟨p, t, ?_⟩
    rw [hx, ← flipRay_flipRay (M := N) x, e]
    rfl
  · rintro ⟨p, t, h⟩
    refine ⟨p, t, ?_⟩
    rw [h]
    show some (flipRay N (colouredBy _ _ _ t)) = some (colouredBy _ _ _ t)
    rw [flipRay_colouredBy, flipPolarity_flipPolarity]

/-- **The flip moves the signs of the star partition.** -/
theorem starPartition_flipAt (N : StableSite → Prop) (Φ : RawConstellation signature)
    (σ : StableSite → Bool) :
    starPartition (flipAt N Φ) σ = starPartition Φ (fun ℓ => flipPolarity N ℓ.colour (σ ℓ)) := by
  funext x y
  exact propext ⟨fun ⟨k, hx, hy⟩ => ⟨k, holdsSite_flipAt.mp hx, holdsSite_flipAt.mp hy⟩,
    fun ⟨k, hx, hy⟩ => ⟨k, holdsSite_flipAt.mpr hx, holdsSite_flipAt.mpr hy⟩⟩

/-- **At a leaf, the polarised test's sign is the test sign**: `−` at a leaf of `Xᵢ`, `+` at one
of `Xᵢ^⊥`, flipping back to `−`. -/
theorem flipPolarity_testSign {Γ : List Formula} {x : SequentVertex} (hx : IsLeaf Γ x) :
    flipPolarity (negLeafSites Γ) (StableSite.address x).colour
      (!placedSign (rootPlacement Γ 0) (.address x)) = false := by
  obtain ⟨C, hC, hCa⟩ := hx
  cases C with
  | atom i =>
      have hn : ¬ negLeafSites Γ (.address x) := fun ⟨x', j, hx', e⟩ => by
        cases StableSite.address.inj e
        cases isVertex_functional hC hx'
      rw [placedSign_of_isVertex_atom hC, flipPolarity_of_not_mem hn]
      rfl
  | negAtom i =>
      rw [placedSign_of_isVertex_negAtom hC, flipPolarity_of_mem ⟨x, i, hC, rfl⟩]
      rfl
  | tensor _ _ => cases hCa
  | par _ _ => cases hCa

/-- **The rays of the library's polarised switching test**: one at each leaf, of the test sign,
where `seqStar` and `seqPos` put it. -/
theorem polarisedTest_rayRef {Γ : List Formula} {ϕ : Switching} {k p : Nat} {x : Term signature}
    (h : (polarisedTest Γ ϕ).rayRef k p = some x) :
    ∃ y, IsLeaf Γ y ∧ x = siteRay (!placedSign (rootPlacement Γ 0) (.address y)) (.address y) X ∧
      seqStar ϕ (LocatedBasis.indexed Γ 0) y = k ∧ seqPos ϕ (LocatedBasis.indexed Γ 0) y = p := by
  unfold polarisedTest at h
  rw [RawConstellation.rayRef_mapRays] at h
  obtain ⟨x₀, hx₀, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨y, hy, rfl, h1, h2⟩ := switchingTest_ref ϕ hx₀
  refine ⟨y, hy, ?_, h1, h2⟩
  show flipRay _ (colouredBy _ _ false X) = colouredBy _ _ _ X
  rw [flipRay_colouredBy]
  congr 1
  have e := flipPolarity_testSign hy
  calc flipPolarity (negLeafSites Γ) (StableSite.address y).colour false
      = flipPolarity (negLeafSites Γ) (StableSite.address y).colour
          (flipPolarity (negLeafSites Γ) (StableSite.address y).colour
            (!placedSign (rootPlacement Γ 0) (.address y))) := by rw [e]
    _ = !placedSign (rootPlacement Γ 0) (.address y) := flipPolarity_flipPolarity _ _

/-- **The two tests have one star partition**: the adapted test and the library's polarised
switching test, both with the test signs. -/
theorem starPartition_placedAdaptedTest_eq_polarisedTest (Γ : List Formula) (ϕ : Switching) :
    starPartition (placedAdaptedTest ϕ (rootPlacement Γ 0))
        (fun ℓ => !placedSign (rootPlacement Γ 0) ℓ) =
      starPartition (polarisedTest Γ ϕ) (fun ℓ => !placedSign (rootPlacement Γ 0) ℓ) := by
  rw [starPartition_placedAdaptedTest ϕ Γ 0 fun c hc ℓ hℓ => by
    rw [placedSign_eq_leafSign (rootPlacement_apart Γ 0) hc hℓ]; simp [leafSign]]
  unfold polarisedTest
  rw [starPartition_flipAt, ← starPartition_conclusionsTest ϕ Γ 0]
  symm
  apply starPartition_congr (S := leafSites Γ)
  · intro k p x hx
    obtain ⟨y, hy, rfl, -, -⟩ := switchingTest_ref ϕ hx
    exact .inl ⟨false, .address y, X, ⟨y, hy, rfl⟩, plainTerm_X, rfl⟩
  · rintro ℓ ⟨y, hy, rfl⟩
    exact flipPolarity_testSign hy

end Correctness

/-! ## Obligation B, switching correctness, and the combined theorem -/

section Completeness

theorem routes_ne_nil : ∀ A : Formula, ProofLikeStructure.routes A ≠ []
  | .atom _ => by simp [ProofLikeStructure.routes]
  | .negAtom _ => by simp [ProofLikeStructure.routes]
  | .tensor a _ => by
      simp only [ProofLikeStructure.routes, ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff]
      exact fun h => routes_ne_nil a h.1
  | .par a _ => by
      simp only [ProofLikeStructure.routes, ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff]
      exact fun h => routes_ne_nil a h.1

/-- **A member linking vehicle has a link**: an empty linking is that of the empty sequent, whose
only test is `∅`, and `∅ ⊎ ∅` has no class. -/
theorem linking_ne_nil_of_mem_sequent {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (h : sequent Γ (oneLinkingVehicle L)) : L ≠ [] := by
  rintro rfl
  have hΓ : Γ = [] := by
    cases Γ with
    | nil => rfl
    | cons C Γ' =>
      exfalso
      have e : ProofLikeStructure.leafVertices (C :: Γ') 0 = [] := by
        unfold IsLinking at hL
        simpa using hL.symm
      simp only [ProofLikeStructure.leafVertices, List.append_eq_nil_iff, List.map_eq_nil_iff]
        at e
      exact routes_ne_nil C e.1
  subst hΓ
  obtain ⟨⟨n, hn⟩⟩ :=
    (h.2 _ (placedAdaptedTest_mem_placedTests (fun _ => false) (rootPlacement [] 0))).2.nonempty
  simp only [RawConstellation.disjointUnion] at hn
  split at hn
  · exact absurd hn (by simp [rootPlacement, placedAdaptedTestWith, emptyConstellation])
  · exact absurd hn (by simp [oneLinkingVehicle, RawConstellation.ofList])

/-- **With polarity, the polarised vehicle is a vehicle side** with the member signs. -/
theorem oneLinkingVehicle_vehicleSide {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (hp : PolarityOriented Γ L) :
    VehicleSide (oneLinkingVehicle L) (placedSites (rootPlacement Γ 0))
      (placedSign (rootPlacement Γ 0)) := by
  have hnd : (L.flatMap fun e => [e.1, e.2]).Nodup :=
    hL.nodup_iff.mpr (ProofLikeStructure.leafVertices_nodup Γ 0)
  refine ⟨fun {k p x} hx => ?_, fun h h' => oneLinkingVehicle_site_unique hnd h h'⟩
  obtain ⟨hk, H⟩ := oneLinkingVehicle_rayRef hx
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hp _ (List.getElem_mem hk)
  rcases H with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨_, X, placedSites_of_isVertex hi rfl, plainTerm_X,
      by rw [placedSign_of_isVertex_atom hi]⟩
  · exact ⟨_, X, placedSites_of_isVertex hj rfl, plainTerm_X,
      by rw [placedSign_of_isVertex_negAtom hj]⟩

/-- **The library's polarised switching test is a test side** with the member signs. -/
theorem polarisedTest_testSide (Γ : List Formula) (ϕ : Switching) :
    TestSide (polarisedTest Γ ϕ) (placedSites (rootPlacement Γ 0))
      (placedSign (rootPlacement Γ 0)) := by
  refine ⟨fun k p x hx => ?_, fun {ℓ k p k' p' t t'} h h' => ?_,
    fun {ℓ k p k' p' t s} _ h' => ?_⟩
  · obtain ⟨y, hy, rfl, -, -⟩ := polarisedTest_rayRef hx
    rw [placedSites_rootPlacement]
    exact .inl ⟨_, _, _, ⟨y, hy, rfl⟩, plainTerm_X, rfl⟩
  · obtain ⟨y, -, e, rfl, rfl⟩ := polarisedTest_rayRef h
    obtain ⟨y', -, e', rfl, rfl⟩ := polarisedTest_rayRef h'
    obtain ⟨-, rfl, -⟩ := siteRay_inj e
    obtain ⟨-, e2, -⟩ := siteRay_inj e'
    cases StableSite.address.inj e2
    rfl
  · obtain ⟨y, -, e, -, -⟩ := polarisedTest_rayRef h'
    obtain ⟨e1, rfl, -⟩ := siteRay_inj e
    exact absurd e1 ((Bool.eq_not_self _).mp ·)

/-- **Obligation B in the polarised strict form.** For a linking of `⊢ Γ` whose pairs join a
positive leaf, first, to a negative one, membership of its polarised vehicle in `⟦⊢ Γ⟧ᵒ` puts it in
#356's `StrictOneP`: one class against every polarised switching test of the library. The adapted
switching test (`placedAdaptedTest`, a test of (V0)) has the library's test's star partition
(`starPartition_placedAdaptedTest_eq_polarisedTest`); against it the union is a tree
(`GenericSide.frame_tree`), hence a forest and connected at the partition level
(`GenericSide.siteMatched`), hence so is the union with the library's test
(`VehicleSide.siteMatched`), where every payload is `X`. -/
theorem strictOneP_of_mem_sequent {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (hp : PolarityOriented Γ L) (h : sequent Γ (oneLinkingVehicle L)) :
    StrictOneP Γ (oneLinkingVehicle L) := by
  have hΘ := rootPlacement_apart Γ 0
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded (rootPlacement Γ 0)
  have hV := oneLinkingVehicle_vehicleSide hL hp
  have hX : ∀ {k p : Nat} {x : Term signature}, (oneLinkingVehicle L).rayRef k p = some x →
      ∃ b ℓ, x = siteRay b ℓ X := fun hx => by
    obtain ⟨hk, H⟩ := oneLinkingVehicle_rayRef hx
    rcases H with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  refine ⟨⟨h.1.1, Locations.locatedAt_iff_refs.mpr fun a v ha _ => ?_⟩, fun ϕ => ?_⟩
  · obtain ⟨hk, H⟩ := oneLinkingVehicle_rayRef ha
    have hm := ProofLikeStructure.mem_leafVertices hL (List.getElem_mem hk)
    rcases H with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨_, ⟨_, ProofLikeStructure.mem_leafVertices_iff.mp hm.1, rfl⟩, stableRay_at true _⟩
    · exact ⟨_, ⟨_, ProofLikeStructure.mem_leafVertices_iff.mp hm.2, rfl⟩, stableRay_at false _⟩
  obtain ⟨gG, -, -⟩ := placedAdaptedTest_sides ϕ (rootPlacement Γ 0) hΘ
  have pV := oneLinkingVehicle_testSide hL (fun ℓ => !placedSign (rootPlacement Γ 0) ℓ)
  have hO := h.2 _ (placedAdaptedTest_mem_placedTests ϕ (rootPlacement Γ 0))
  obtain ⟨hac, hreach⟩ := gG.frame_tree pV hO
  have H₁ := gG.siteMatched pV hN
  have hf := H₁.forest hac
  have hc := H₁.connected hreach
  rw [starPartition_placedAdaptedTest_eq_polarisedTest] at hf hc
  have e : (fun ℓ => !(fun ℓ => !placedSign (rootPlacement Γ 0) ℓ) ℓ) =
      placedSign (rootPlacement Γ 0) :=
    funext fun ℓ => Bool.not_not _
  rw [e] at hf hc
  have hT := polarisedTest_testSide Γ ϕ
  have H₂ := hV.siteMatched hX hT hN
  have hac₂ := H₂.dependencyAcyclic (SitePartition.forest_symm hf)
  have hA : ∀ k, ((oneLinkingVehicle L) k).isSome →
      ∃ ℓ, HoldsSite (oneLinkingVehicle L) (placedSign (rootPlacement Γ 0)) k ℓ := fun k hk => by
    have hk' := (oneLinkingVehicle_isSome_iff L k).mp hk
    obtain ⟨⟨i, hi⟩, -⟩ := hp _ (List.getElem_mem hk')
    exact ⟨_, 0, X, by
      rw [placedSign_of_isVertex_atom hi]; exact rayRef_oneLinkingVehicle_zero L hk'⟩
  have hB : ∀ k, ((polarisedTest Γ ϕ) k).isSome →
      ∃ ℓ, HoldsSite (polarisedTest Γ ϕ) (fun ℓ => !placedSign (rootPlacement Γ 0) ℓ) k ℓ :=
    fun k hk => by
      have hk' : ((switchingTest Γ ϕ) k).isSome := by
        simpa [polarisedTest, RawConstellation.mapRays] using hk
      obtain ⟨v, hv⟩ := switchingTest_rayZero Γ ϕ k hk'
      have hv' : (polarisedTest Γ ϕ).rayRef k 0 = some (flipRay (negLeafSites Γ) v) := by
        unfold polarisedTest; rw [RawConstellation.rayRef_mapRays, hv]; rfl
      obtain ⟨y, -, e, -, -⟩ := polarisedTest_rayRef hv'
      exact ⟨_, 0, X, hv'.trans (congrArg some e)⟩
  have hreach₂ := H₂.linkReach (SitePartition.connected_symm hc) hA hB
  have hone : (frame (oneLinkingVehicle L) (polarisedTest Γ ϕ)).AtMostOnePartner selectStable :=
    frame_atMostOnePartner hV hT
  obtain ⟨NT, hNT⟩ := conclusionsTest_supportBelow ϕ (LocatedBasis.indexed Γ 0)
  have hNpT : (polarisedTest Γ ϕ).SupportBelow NT := fun n hn =>
    hNT n (by simpa [polarisedTest, RawConstellation.mapRays, switchingTest] using hn)
  have hNU := ProofStructure.supportBelow_disjointUnion (oneLinkingVehicle_supportBelow L) hNpT
  have allX : ∀ (a : Nat × Nat) (x : Term signature),
      (frame (oneLinkingVehicle L) (polarisedTest Γ ϕ)).rayRef a.1 a.2 = some x →
        ∃ b ℓ, x = siteRay b ℓ X := fun a x hx => by
    rw [RawConstellation.rayRef_disjointUnion] at hx
    split at hx
    · exact hX hx
    · obtain ⟨y, -, rfl, -, -⟩ := polarisedTest_rayRef hx
      exact ⟨_, _, rfl⟩
  have hκ : (frame (oneLinkingVehicle L) (polarisedTest Γ ϕ)).LinksSolvedBySubstitutions
      selectStable (fun _ _ => X) := by
    intro i j r s hd
    obtain ⟨b, ℓ, er⟩ := allX (i, r.index.val) r.value r.rayRef_eq
    obtain ⟨b', ℓ', es⟩ := allX (j, s.index.val) s.value s.rayRef_eq
    rw [er, es] at hd ⊢
    obtain ⟨-, rfl, -⟩ := (dual_siteRay_iff plainTerm_X plainTerm_X).mp hd
    rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ plainTerm_X]
  show (frame (oneLinkingVehicle L) (polarisedTest Γ ϕ)).SingleClass selectStable
  rw [hone.singleClass_iff_of_linksSolvedBySubstitutions hNU hκ hac₂]
  refine ⟨?_, hreach₂⟩
  obtain ⟨e₀, L', rfl⟩ : ∃ e₀ L', L = e₀ :: L' := by
    cases hL' : L with
    | nil => exact absurd hL' (linking_ne_nil_of_mem_sequent hL h)
    | cons e₀ L' => exact ⟨e₀, L', rfl⟩
  have h₀ : ((oneLinkingVehicle (e₀ :: L')).disjointUnion (polarisedTest Γ ϕ) (2 * 0)).isSome := by
    rw [RawConstellation.disjointUnion_even]
    exact (oneLinkingVehicle_isSome_iff _ 0).mpr (by simp)
  exact ⟨⟨_, h₀⟩⟩

/-- **Obligation B, switching correctness.** For a linking of `⊢ Γ` whose pairs join a positive
leaf, first, to a negative one, membership of its polarised vehicle in `⟦⊢ Γ⟧ᵒ` makes its structure
`CorrectMLL`: through `StrictOneP` (#356's `correctMLL_iff_strictOneP_of_linking`), the typing of
obligation A supplying `JoinsDual`. -/
theorem correctMLL_of_mem_sequent {Γ : List Formula} {L : Links} (hL : IsLinking Γ L)
    (hp : PolarityOriented Γ L) (h : sequent Γ (oneLinkingVehicle L)) :
    (structureOf Γ L).CorrectMLL = true := by
  have hd := joinsDual_of_mem_sequent hL hp h
  have ho : orient Γ L = L := orient_eq_self fun e he => (hp e he).1
  have key := (correctMLL_iff_strictOneP_of_linking hL hd).mpr
  rw [ho] at key
  exact key (strictOneP_of_mem_sequent hL hp h)

/-- **The combined theorem.** Let `V` present the polarised vehicle of a linking `L` of `⊢ Γ`
whose pairs join a positive leaf, first, to a negative one. If `V ∈ ⟦⊢ Γ⟧ᵒ`, then `L` joins dual
atoms, its structure is `CorrectMLL`, and some MIX-free derivation of `⊢ Γ` has the linking `L` up
to orientation and order, its polarised vehicle presenting `V`. -/
theorem completeness {Γ : List Formula} {L : Links} {V : RawConstellation signature}
    (hL : IsLinking Γ L) (hp : PolarityOriented Γ L)
    (hV : V.PresentationEquivalent (oneLinkingVehicle L)) (h : sequent Γ V) :
    JoinsDual Γ L ∧ (structureOf Γ L).CorrectMLL = true ∧
      ∃ d : Derivation Γ, d.MixFree ∧ LinkEquiv d.linking L ∧
        V.PresentationEquivalent d.oneVehicle := by
  obtain ⟨eV⟩ := hV
  have h' := sequent_of_equiv h eV
  have hd := joinsDual_of_mem_sequent hL hp h'
  have hc := correctMLL_of_mem_sequent hL hp h'
  have hne : Γ ≠ [] := by
    rintro rfl
    have e := linking_ne_nil_of_mem_sequent hL h'
    obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil L e
    have := (ProofLikeStructure.mem_leafVertices hL he₀).1
    simp [ProofLikeStructure.leafVertices] at this
  obtain ⟨d, hm, hdL⟩ := exists_mixFree_derivation_of_correctMLL hne hL hd hc
  obtain ⟨e⟩ := d.oneVehicle_orient hdL
  rw [orient_eq_self fun e he => (hp e he).1] at e
  exact ⟨hd, hc, d, hm, hdL, ⟨eV.trans e.symm⟩⟩

/-- **Polarised completeness, with soundness an equivalence**: for a polarised linking `L` of a
nonempty `⊢ Γ`, its polarised vehicle is in `⟦⊢ Γ⟧ᵒ` exactly when `L` joins dual atoms and its
structure is `CorrectMLL`. Typing is detected by the tests (`joinsDual_of_mem_sequent`), and
correctness by the switching tests (`correctMLL_of_mem_sequent`); the converse is soundness
(`vehicle_mem_sequent`). -/
theorem oneLinkingVehicle_mem_sequent_iff {Γ : List Formula} {L : Links} (hne : Γ ≠ [])
    (hL : IsLinking Γ L) (hp : PolarityOriented Γ L) :
    sequent Γ (oneLinkingVehicle L) ↔ JoinsDual Γ L ∧ (structureOf Γ L).CorrectMLL = true := by
  refine ⟨fun h => ⟨joinsDual_of_mem_sequent hL hp h, correctMLL_of_mem_sequent hL hp h⟩,
    fun ⟨hd, hc⟩ => ?_⟩
  have := vehicle_mem_sequent hne hL hd hc
  rwa [vehicle_of_oriented fun e he => (hp e he).1] at this

/-- **The same, for the canonical vehicle** `vehicle Γ L`, which for a polarised linking is its
polarised vehicle (`vehicle_of_oriented`). -/
theorem vehicle_mem_sequent_iff {Γ : List Formula} {L : Links} (hne : Γ ≠ [])
    (hL : IsLinking Γ L) (hp : PolarityOriented Γ L) :
    sequent Γ (vehicle Γ L) ↔ JoinsDual Γ L ∧ (structureOf Γ L).CorrectMLL = true := by
  rw [vehicle_of_oriented fun e he => (hp e he).1]
  exact oneLinkingVehicle_mem_sequent_iff hne hL hp

end Completeness

end TranscendentalSyntax.MLL.LocalisedStellar
