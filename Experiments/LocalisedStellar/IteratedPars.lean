import Experiments.LocalisedStellar.BracketingRelocation
import Experiments.LocalisedStellar.Freezing
import Experiments.LocalisedStellar.PartitionRelocation
import Experiments.LocalisedStellar.TestNormalForms

/-!
# The localised stellar model: the tests of iterated pars

The members and tests of an iterated par, along any bracketing of an apart placement, in the
localised stellar model ((V0) in #58, C3): what `LocalisedStellar.TestNormalForms` and
`LocalisedStellar.StarPartitions` prove of one formula. Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**What it proves.** Let `b` be an apart bracketing.
- *The interface* (`Bracketing.interface`): the iterated par has the interface of the iterated joins
  of the leaves' witnesses (`Bracketing.witness`), for every sign map with the leaf signs.
- *Test sides* (`Bracketing.testSide`): the tests of the iterated par are test sides, for every sign
  map with the leaf signs.
- *Star partitions* (`Bracketing.tests_starPartition_orth`): the star partition of a test is
  orthogonal to the witness partitions of `b`, for `N` bounding the keys of its sites; these are
  realised by generic witnesses (`Bracketing.exists_witness_starPartition`).
- *The tree of a member and a test* (`Bracketing.member_test_tree`): their union is acyclic, and
  every star reaches every star.
- *The sign normal form* (`Bracketing.signNormalForm`), for the placement's signs: where the sign is
  `+` the members carry no negative ray, and where it is `−` the tests carry none.
- *The partition theorem at a node* (`Bracketing.partition_tree_node`): for a bracketing of two or
  more formulas, a partition orthogonal to the witness partitions and one orthogonal to the dual
  witness partitions are orthogonal. No partition needs to be nonempty.

**The proof** (#58 issuecomment-7129265830). Two routes. *The interface*, by induction on the
bracketing: the `⅋` step of the soundness proof (`Interface.par`) is generic in its operands, so the
facts that an interface gives on every test hold of the iterated par (`Interface.test_facts`,
`Interface.tests_starPartition_orth`). *Relocation*: the iterated par and its tests are the images
of the interpretation and the tests of one formula (`LocalisedStellar.BracketingRelocation`), and
links, acyclicity and reach are kept along a relocation (the main library's
`SiteRelocation.linkCorrespondence`), so `member_test_tree`, `signNormalForm_and_dual` and the
partition theorem at a par move to it, the last along an involution (`partition_tree_relocate`).

**The key bound.** As in `LocalisedStellar.StarPartitions`, the statements on star partitions and
trees of partitions ask `N` to bound the keys of the sites.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the dependency graph of the library's ray-injective execution, its acyclicity and its
  reach.
- Item 2 [H4]: site rays and their links, through the frames and interfaces.
- Item 4 [H3, H4] and item 5 [H3]: the universe and orthogonality, through the interfaces.
- Items 6–8 [H1, H2]: relative negation, the basis, the local par and the interpretation of
  formulas, with their relocation.
Items 3, 9 and 10 (the selection, the sequents and the vehicles) are not used here. Nor are most
general unifiers (`hMGU`).

**Changes from the research proofs.** The statements are those of the probe, under the same names,
but for: the facts on relocated formulas (its `member_test_tree_ofImage` and
`signNormalForm_ofImage`), whose only use is proved directly; `MovesLeaves.wit` and
`MovesLeaves.witDual`, its `wit_comap_formula` and `witDual_comap_formula`; and the facts on an
interface's tests and on joined witnesses, which are general forms in
`LocalisedStellar.StarPartitions` (`Interface.tests_starPartition_orth`, its
`interface_tests_starPartition_orth`; `exists_parWitness_starPartition`, new), with the formula's
facts there as instances. The probe's block facts, of the interpretation of a placement given that
it is the iterated par, are not repeated: they are these facts, rewritten.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. `TestSide` keeps its exact strength: rays of
the member sign are neither excluded nor bounded in number by it.

**Not here.** That a test's rays and a member's unify at a site, or that the stars of a test hold a
site, which the research branch has and no later step uses. Statements of the research probes
`Probe/BlockFacts.lean`, `Probe/RelocParTransfer.lean` and `Probe/RelocParLeft.lean` (their general
parts), of branch `research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart Tree Orth Wit)

/-! ## The interface of an iterated par -/

section Interfaces

/-- **The witnesses of a bracketing**: the formula's witnesses at a leaf, the joins of the two
sides' witnesses at a node. -/
def Bracketing.witness :
    Bracketing → RawConstellation signature → RawConstellation signature → Prop
  | .leaf C w => FormulaWitness C w
  | .node l r => ParWitness l.witness r.witness

variable {σ : StableSite → Bool}

/-- **The interface of an iterated par**, for an apart bracketing and a sign map with the leaf
signs: the formulas' interfaces at the leaves, `Interface.par` at the nodes. -/
theorem Bracketing.interface : ∀ b : Bracketing, PlacedApart b.placement → b.LeafSigns σ →
    Interface b.iterPar b.sites σ b.witness
  | .leaf C w, _, h => interface_interp_of_hasLeafSigns C w h
  | .node l r, hap, ⟨hl, hr⟩ =>
      Interface.par (l.interface (placedApart_append_left hap) hl)
        (r.interface (placedApart_append_right hap) hr) (Bracketing.sites_apart hap)
        l.sites_nonempty r.sites_nonempty

/-- **Every witness partition of a bracketing is the star partition of a generic witness.** -/
theorem Bracketing.exists_witness_starPartition : ∀ b : Bracketing, PlacedApart b.placement →
    b.LeafSigns σ → ∀ {W : Part}, b.wit W → ∃ G, b.witness G G ∧ starPartition G σ = W
  | .leaf C w, _, h, _, hW => exists_formulaWitness_starPartition C w h hW
  | .node l r, hap, ⟨hl, hr⟩, _, ⟨_, _, _, _, w₁, w₂, hx, hy, rfl⟩ =>
      have hapl := placedApart_append_left hap
      have hapr := placedApart_append_right hap
      exists_parWitness_starPartition (l.interface hapl hl) (r.interface hapr hr)
        (l.exists_witness_starPartition hapl hl w₁) (r.exists_witness_starPartition hapr hr w₂)
        hx hy

/-- **The witness partitions of a bracketing are partitions of its sites.** -/
theorem Bracketing.onSites_wit : ∀ b : Bracketing, PlacedApart b.placement → OnSites b.wit b.sites
  | .leaf C w, _ => LocalisedStellar.onSites_wit C w
  | .node l r, hap => (l.onSites_wit (placedApart_append_left hap)).fuseFamily
      (r.onSites_wit (placedApart_append_right hap)) (Bracketing.sites_apart hap)

variable {b : Bracketing}

/-- **The tests of an iterated par are test sides**, for every sign map with the leaf signs. -/
theorem Bracketing.testSide (hap : PlacedApart b.placement) (hσ : b.LeafSigns σ)
    {u : RawConstellation signature} (hu : neg b.sites b.iterPar u) : TestSide u b.sites σ :=
  ((b.interface hap hσ).test_facts hu).1

/-- **The star partition of every test of an iterated par is orthogonal to the bracketing's witness
partitions**, with `N` bounding the keys of its sites. -/
theorem Bracketing.tests_starPartition_orth (hap : PlacedApart b.placement) (hσ : b.LeafSigns σ)
    {N : Nat} (hN : ∀ ℓ, b.sites ℓ → ℓ.key < N) {u : RawConstellation signature}
    (hu : neg b.sites b.iterPar u) : Orth N b.wit (starPartition u (fun ℓ => !σ ℓ)) :=
  (b.interface hap hσ).tests_starPartition_orth b.sites_nonempty
    (fun hW => b.exists_witness_starPartition hap hσ hW) hN hu

end Interfaces

/-! ## The relocated facts: the tree and the sign normal form -/

section Relocated

variable {b : Bracketing}

/-- **The tree of a member and a test of an iterated par**: their union is acyclic, and every star
reaches every star. The relocation of `member_test_tree` for the formula of the shape. -/
theorem Bracketing.member_test_tree (hap : PlacedApart b.placement)
    {Ψ u : RawConstellation signature} (hΨ : b.iterPar Ψ) (hu : neg b.sites b.iterPar u) :
    DependencyAcyclic (Ψ.disjointUnion u) selectStable ∧
      ∀ o o' : (Ψ.disjointUnion u).Occurrence,
        (Ψ.disjointUnion u).LinkReach selectStable o.val o'.val := by
  obtain ⟨ρ, v, -, h⟩ := b.exists_movesLeaves hap
  rw [← h.image_interp] at hΨ
  rw [← h.image_tests] at hu
  obtain ⟨M, hM, rfl⟩ := hΨ
  obtain ⟨T, hT, rfl⟩ := hu
  obtain ⟨hac, hr⟩ := LocalisedStellar.member_test_tree b.formula v hT hM
  have hc := linkCorrespondence_transfer
    (SiteRelocation.linkCorrespondence (ρ := ρ) (hT.2 M hM).1.objective)
  rw [← SiteRelocation.relocate_disjointUnion]
  exact ⟨hc.2.2.2.1.mpr hac, hc.2.2.2.2.mpr hr⟩

/-- **No negative ray at a site, relocated**: none at the image of the site. -/
theorem noNegativeRayAt_image {ρ : SiteRelocation} {X : PreBehaviour signature}
    {L : StableSite → Prop} (hX : ∀ Φ, X Φ → Located L Φ) {ℓ : StableSite}
    (h : NoNegativeRayAt X ℓ) :
    NoNegativeRayAt (PreBehaviour.image ρ.relocate X) (ρ.map ℓ) := by
  rintro _ ⟨Φ, hΦ, rfl⟩ k p q hq
  exact h Φ hΦ k p q ((rayRef_relocate_iff (hX Φ hΦ)).mp hq)

/-- **The sign normal form of an iterated par**, for the placement's signs: where the sign is `+`
its members carry no negative ray, and where it is `−` its tests carry none. The relocation of
`signNormalForm_and_dual` for the formula of the shape. -/
theorem Bracketing.signNormalForm (hap : PlacedApart b.placement) :
    (∀ ℓ, b.sites ℓ → placedSign b.placement ℓ = true → NoNegativeRayAt b.iterPar ℓ) ∧
      (∀ ℓ, b.sites ℓ → placedSign b.placement ℓ = false →
        NoNegativeRayAt (neg b.sites b.iterPar) ℓ) := by
  obtain ⟨ρ, v, -, h⟩ := b.exists_movesLeaves hap
  obtain ⟨h₁, h₂⟩ := (signNormalForm_and_dual b.formula).1 v
  rw [← h.image_tests, ← h.image_interp, ← h.imageSites]
  refine ⟨?_, ?_⟩ <;> rintro _ ⟨ℓ, hℓ, rfl⟩ hs <;> rw [h.placedSign_map] at hs
  · exact noNegativeRayAt_image (fun Φ hΦ => (interp_sub _ _ Φ hΦ).2) (h₁ ℓ hℓ (by
      simpa only [leafSign, Bool.not_eq_eq_eq_not, Bool.not_true] using hs))
  · exact noNegativeRayAt_image (fun _ hΦ => hΦ.1.2) (h₂ ℓ hℓ (by
      simpa only [leafSign, Bool.not_eq_eq_eq_not, Bool.not_false] using hs))

end Relocated

/-! ## The partition theorem at a node -/

section Node

variable {ρ : SiteRelocation}

/-- **The witness partitions of the formula of the shape go to those of the bracketing**, along an
involution moving the leaves. -/
theorem MovesLeaves.wit (hf : ∀ ℓ, ρ.map (ρ.map ℓ) = ℓ) :
    ∀ {b : Bracketing} {v : SequentVertex}, MovesLeaves ρ b v → ∀ {W : Part},
      Wit b.formula v W → b.wit (comapPart ρ.map W)
  | .leaf C _, _, h, _, hW => wit_comapPart hf C h hW
  | .node _ _, _, ⟨hl, hr⟩, _, ⟨_, _, x, y, w₁, w₂, hx, hy, rfl⟩ =>
      ⟨_, _, ρ.map x, ρ.map y, hl.wit hf w₁, hr.wit hf w₂,
        by simp only [comapPart, hf]; exact hx, by simp only [comapPart, hf]; exact hy,
        comapPart_fuse hf _ _ _ _⟩

/-- **And its dual witness partitions to the bracketing's dual ones.** -/
theorem MovesLeaves.witDual (hf : ∀ ℓ, ρ.map (ρ.map ℓ) = ℓ) :
    ∀ {b : Bracketing} {v : SequentVertex}, MovesLeaves ρ b v → ∀ {W : Part},
      Wit b.formula.dual v W → b.witDual (comapPart ρ.map W)
  | .leaf C _, _, h, _, hW => wit_comapPart hf C.dual h hW
  | .node _ _, _, ⟨hl, hr⟩, _, ⟨_, _, w₁, w₂, rfl⟩ =>
      ⟨_, _, hl.witDual hf w₁, hr.witDual hf w₂, rfl⟩

/-- **The partition theorem for a bracketing of two or more formulas**: for `N` bounding the keys of
its sites, every partition on its sites orthogonal to its witness partitions and every one
orthogonal to its dual witness partitions are orthogonal. They are pulled back along an involution
to the formula of the shape, whose top connective is a `⅋` (`partition_tree_relocate`), so no
partition is asked to be nonempty. -/
theorem Bracketing.partition_tree_node {l r : Bracketing}
    (hap : PlacedApart (Bracketing.node l r).placement) {N : Nat}
    (hN : ∀ ℓ, (Bracketing.node l r).sites ℓ → ℓ.key < N) {P Q : Part} (hP : IsPart P)
    (hQ : IsPart Q) (hPd : ∀ ℓ, P ℓ ℓ → (Bracketing.node l r).sites ℓ)
    (hQd : ∀ ℓ, Q ℓ ℓ → (Bracketing.node l r).sites ℓ)
    (hPo : Orth N (Bracketing.node l r).wit P) (hQo : Orth N (Bracketing.node l r).witDual Q) :
    Tree N P Q := by
  obtain ⟨ρ, v, hρ, h⟩ := (Bracketing.node l r).exists_movesLeaves hap
  exact partition_tree_relocate (A := l.formula) (B := r.formula) hρ h.imageSites
    (fun hW => h.wit hρ hW) (fun hW => h.witDual hρ hW) hN hP hQ hPd hQd hPo hQo

end Node

end TranscendentalSyntax.MLL.LocalisedStellar
