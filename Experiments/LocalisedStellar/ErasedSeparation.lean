import Experiments.LocalisedStellar.CompositionAgreement
import Experiments.LocalisedStellar.LinearPairings

/-!
# The localised stellar model: `~E` is complete on the sign-tested sector

**M2.9** (`erasedEquivalent_iff_orthogonal`). For a nonempty apart placement `Θ` with leaves `L`,
two sign-tested members of `Θ` are `~E`-equivalent exactly when every test in `𝒰ᵒ_L`
(`Universe (placedSites Θ)`) is orthogonal to both or to neither. On the sign-tested sector, `~E`
is exactly what the model's own tests can see. `(⇒)` is `orthogonal_erasedEquivalent_iff`.

**The partitions of a G-net** (`erasedEquivalent_iff_partitions`, Lemma 2.1 of the proof record).
Two G-nets are equal up to `~E` exactly when they have the same star partition (`starPartition`)
and the same class partition (`pairPart`: two leaves in one block when one star carries one
variable at both).
- `(⇒)`: an equivalence of presentations keeps both (`starPartition_presentationEquivalent` and
  `pairPart_presentationEquivalent`), and on G-nets `~E` is presentation equivalence
  (`GNet.presentationEquivalent_iff_erasedEquivalent`).
- `(⇐)`: an equivalence of presentations is built (`presentationEquivalent_of_partitions`): the
  stars matched by their leaves (`occBijection`), the rays of matched stars matched by their leaves
  (`rayBijection`), and the variables of each star by a permutation extending the matching of its
  classes (`exists_varPermutation`, by `VariablePermutation.exists_extending`).

**Different star partitions** (`exists_test_of_starPartition`). Take `a` and `b` in one star of
`Φ₂` and in different stars of `Φ₁`. The test is the colour tree, with one colour, of the
partition `oneBlockPart` of the leaves that puts `a`, `b` and the canonical member of every other
star of `Φ₁` in one block `q₀` (`transversalSites`) and every other leaf alone.
- `Φ₁` passes (`LeafPart.orthogonal_colourTree`): its star partition is a tree with that
  partition (`tree_oneBlockPart`, by the composition lemma `SitePartition.tree_of_compose` with the
  singletons contracted away), and the links are solved by one constant, so the union is one class
  (`singleClass_of_solvedTreeBySubstitutions`).
- `Φ₂` fails (`LeafPart.not_orthogonal_colourTree`): its star holding `a` and `b` is linked twice
  to `q₀`, a closed walk of two distinct links; every ray has exactly one partner and every diagram
  is correct, so the union has infinitely many classes
  (`not_finiteClasses_of_closedWalk_of_diagramsCorrect`) and leaves `𝒰ᵒ_L`.
- The test is in `𝒰ᵒ_L` (`LeafPart.colourTree_universe`): it has no link.

**The same star partitions and different class partitions** (`exists_test_of_pairPart`, which
needs no equality of the star partitions): with `x` and `y` in one class of `Φ₂` and not of `Φ₁`,
the colour test `blank ⊎ T_{W,c}` of `LocalisedStellar.LinearTests`, with `c` colouring `x`'s class
in `Φ₁` alone (`classColouring`). `Φ₁` fails, since no class of it is split
(`not_split_classColouring`); `Φ₂` passes, since its class of `x` and `y` is split
(`orthogonal_colourTreeTest_iff_split`).

M2.9 follows, since by the lemma on partitions the two cases are exhaustive. The colour trees of
`LocalisedStellar.LinearTests` are taken here on any partition of the leaves (`LeafPart`), with
the same proofs.

**The proof** (#58 issuecomment-7201175353, by hand; the proof record, with Lemma 2.1, is
issuecomment-7197822935), formalised by the route that issuecomment-7202126526 records.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.LinearPairings`, `LocalisedStellar.LinearTests`,
`LocalisedStellar.CompositionAgreement` and `LocalisedStellar.VariableMembers`, through their
theorems, and of the main library's `PartitionOrthogonality` (the composition lemma); item 1
[H3]: one class of a tree solved by one substitution per star (`ExecutionLinkPaths`), and
infinitely many classes from a closed walk when every diagram is correct (`DependencyCycles`).

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/ErasedSeparation.lean`, of branch `research/c3-linear-sector` at cc00813, unchanged but for
these:
- the namespace: the model's, `TranscendentalSyntax.MLL.LocalisedStellar`, for the probe's
  `TranscendentalSyntax.MLL.ProbeLinear`;
- the names of the double-link test: the probe's `tqSites` is `transversalSites` (it meets every
  block of the star partition once) and its `tqPart` is `oneBlockPart` (one block and
  singletons), in every name made from them (`transversalSites_site`, `exists_transversalSites`,
  `transversalSites_unique`, `leafPart_oneBlockPart`, `tree_oneBlockPart`);
- not ported, as no promoted result uses it: `LeafPart.of_dualWitFamily`;
- the imports: `LocalisedStellar.CompositionAgreement` and `LocalisedStellar.LinearPairings`, both
  used, where the probe imported its `Probe.LinearPairings` alone;
- docstrings no longer cite the research agents and labels; the header is new.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes,
on the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as
printed, and no equivalence with ES2022's semantics is claimed. MLL without units. The hypothesis
`Θ ≠ []` of `erasedEquivalent_iff_orthogonal` follows from sign-testedness
(`not_signTested_nil`); it is kept to state M2.9 as fixed.
-/
namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart Tree Forest BlockPath Dom DualWitFamily blockIndex canon
  canon_spec canon_eq rel_of_blockIndex blockIndex_eq dualWitFamily_basic union Setting NoEmpty comp
  tree_of_compose forest_of_singletons forest_symm)

open Classical

/-! ## The class partition does not depend on the presentation -/

section Invariance

variable {Ψ Ψ' : RawConstellation signature}

/-- **The class partition does not depend on the presentation**: a star carrying one variable at
two leaves moves to a star carrying one variable at them, and back. -/
theorem pairPart_presentationEquivalent (h : Ψ.PresentationEquivalent Ψ') :
    pairPart Ψ' = pairPart Ψ := by
  obtain ⟨e⟩ := h
  obtain ⟨κ, β, π, hf, hinj, hb, -⟩ := presentationEquiv_refMap e
  funext x y
  apply propext
  constructor
  · rintro ⟨k', p₁, p₂, b, b', z, h₁, h₂⟩
    obtain ⟨k₁, q₁, e₁, -, r₁⟩ := hb h₁
    obtain ⟨k₂, q₂, e₂, -, r₂⟩ := hb h₂
    obtain rfl := hinj (RawConstellation.isSome_of_rayRef r₁)
      (RawConstellation.isSome_of_rayRef r₂) (e₁.trans e₂.symm)
    exact ⟨k₁, q₁, q₂, b, b', (π k₁).backward z, r₁, r₂⟩
  · rintro ⟨k, p, p', b, b', z, h₁, h₂⟩
    exact ⟨κ k, β k p, β k p', b, b', (π k).forward z, hf h₁, hf h₂⟩

end Invariance

/-! ## Equal partitions give an equivalence of presentations -/

section Construction

variable {Θ : Placement} {Ψ Ψ' : RawConstellation signature}

/-- **The leaf of the ray at a position of a star**, chosen. -/
noncomputable def leafOfPos (Ψ : RawConstellation signature) (o : Ψ.Occurrence)
    (i : Fin (Ψ.starAt o).1) : StableSite :=
  Classical.epsilon fun ℓ => ∃ b z, (Ψ.starAt o).2 i = siteRay b ℓ (.var z)

/-- **The variable of the ray at a position of a star**, chosen. -/
noncomputable def varOfPos (Ψ : RawConstellation signature) (o : Ψ.Occurrence)
    (i : Fin (Ψ.starAt o).1) : Nat :=
  Classical.epsilon fun z => ∃ b, (Ψ.starAt o).2 i = siteRay b (leafOfPos Ψ o i) (.var z)

/-- **The position of the ray at a leaf in a star**, chosen. -/
noncomputable def posOfLeaf (Ψ : RawConstellation signature) (s : StableSite → Bool) (k : Nat)
    (ℓ : StableSite) : Nat :=
  Classical.epsilon fun p => ∃ t, Ψ.rayRef k p = some (siteRay (s ℓ) ℓ t)

theorem starAt_eq_siteRay (hv : VariableSide Θ Ψ) (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    (Ψ.starAt o).2 i =
      siteRay (placedSign Θ (leafOfPos Ψ o i)) (leafOfPos Ψ o i) (.var (varOfPos Ψ o i)) := by
  have hr := rayRef_starAt o i
  obtain ⟨b, ℓ, z, e⟩ := variableSide_varRays hv hr
  have h₁ : ∃ b z, (Ψ.starAt o).2 i = siteRay b (leafOfPos Ψ o i) (.var z) :=
    Classical.epsilon_spec (p := fun ℓ => ∃ b z, (Ψ.starAt o).2 i = siteRay b ℓ (.var z))
      ⟨ℓ, b, z, e⟩
  obtain ⟨b₁, z₁, e₁⟩ := h₁
  have h₂ : ∃ b, (Ψ.starAt o).2 i = siteRay b (leafOfPos Ψ o i) (.var (varOfPos Ψ o i)) :=
    Classical.epsilon_spec
      (p := fun z => ∃ b, (Ψ.starAt o).2 i = siteRay b (leafOfPos Ψ o i) (.var z))
      ⟨z₁, b₁, e₁⟩
  obtain ⟨b₂, e₂⟩ := h₂
  have hs := (hv.side.rayRef_siteRay (hr.trans (congrArg some e₂))).2.2
  rw [e₂, hs]

theorem holds_leafOfPos (hv : VariableSide Θ Ψ) (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    HoldsSite Ψ (placedSign Θ) o.val (leafOfPos Ψ o i) :=
  ⟨i.val, _, (rayRef_starAt o i).trans (congrArg some (starAt_eq_siteRay hv o i))⟩

theorem posOfLeaf_spec {s : StableSite → Bool} {k : Nat} {ℓ : StableSite} (h : HoldsSite Ψ s k ℓ) :
    ∃ t, Ψ.rayRef k (posOfLeaf Ψ s k ℓ) = some (siteRay (s ℓ) ℓ t) :=
  Classical.epsilon_spec (p := fun p => ∃ t, Ψ.rayRef k p = some (siteRay (s ℓ) ℓ t)) h

theorem posOfLeaf_lt {s : StableSite → Bool} {o : Ψ.Occurrence} {ℓ : StableSite}
    (h : HoldsSite Ψ s o.val ℓ) : posOfLeaf Ψ s o.val ℓ < (Ψ.starAt o).1 := by
  obtain ⟨t, ht⟩ := posOfLeaf_spec h
  obtain ⟨hp, -⟩ := (rayRef_starAt_iff o).mp ht
  exact hp

/-- **The leaf of the ray at the position of a leaf is that leaf.** -/
theorem leafOfPos_posOfLeaf (hv : VariableSide Θ Ψ) {o : Ψ.Occurrence} {ℓ : StableSite}
    (h : HoldsSite Ψ (placedSign Θ) o.val ℓ) :
    leafOfPos Ψ o ⟨posOfLeaf Ψ (placedSign Θ) o.val ℓ, posOfLeaf_lt h⟩ = ℓ := by
  obtain ⟨t, ht⟩ := posOfLeaf_spec h
  have e := (rayRef_starAt o ⟨_, posOfLeaf_lt h⟩).symm.trans ht
  rw [starAt_eq_siteRay hv] at e
  exact (siteRay_inj (Option.some.inj e)).2.1

/-- **The position of the leaf of a position is that position.** -/
theorem posOfLeaf_leafOfPos (hv : VariableSide Θ Ψ) (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    posOfLeaf Ψ (placedSign Θ) o.val (leafOfPos Ψ o i) = i.val := by
  obtain ⟨t, ht⟩ := posOfLeaf_spec (holds_leafOfPos hv o i)
  have e := hv.side.uniq ht ((rayRef_starAt o i).trans (congrArg some (starAt_eq_siteRay hv o i)))
  simp only [Prod.mk.injEq] at e
  exact e.2

theorem holds_isSome {s : StableSite → Bool} {k : Nat} {ℓ : StableSite}
    (h : HoldsSite Ψ s k ℓ) : (Ψ k).isSome :=
  let ⟨_, _, hp⟩ := h
  RawConstellation.isSome_of_rayRef hp

theorem holds_site (hv : VariableSide Θ Ψ) {k : Nat} {ℓ : StableSite}
    (h : HoldsSite Ψ (placedSign Θ) k ℓ) : placedSites Θ ℓ :=
  let ⟨_, _, hp⟩ := h
  (hv.side.rayRef_siteRay hp).2.1

/-- **The star of `Ψ'` holding the chosen leaf of a star of `Ψ`.** -/
noncomputable def transferOcc (hv : VariableSide Θ Ψ) (hv' : VariableSide Θ Ψ')
    (o : Ψ.Occurrence) : Ψ'.Occurrence :=
  ⟨Classical.choose
      (hv'.cover _ (holds_site hv (Classical.choose_spec (hv.holds o.val o.property)))),
    holds_isSome (Classical.choose_spec
      (hv'.cover _ (holds_site hv (Classical.choose_spec (hv.holds o.val o.property)))))⟩

variable (hv : VariableSide Θ Ψ) (hv' : VariableSide Θ Ψ')
  (hP : starPartition Ψ (placedSign Θ) = starPartition Ψ' (placedSign Θ))

include hP in
/-- **The transferred star holds every leaf of the star**: with equal star partitions. -/
theorem holds_transferOcc {o : Ψ.Occurrence} {ℓ : StableSite}
    (h : HoldsSite Ψ (placedSign Θ) o.val ℓ) :
    HoldsSite Ψ' (placedSign Θ) (transferOcc hv hv' o).val ℓ := by
  have hℓ := Classical.choose_spec (hv.holds o.val o.property)
  have hc := Classical.choose_spec (hv'.cover _ (holds_site hv hℓ))
  have hpart :
      starPartition Ψ' (placedSign Θ) ℓ (Classical.choose (hv.holds o.val o.property)) := by
    rw [← hP]
    exact ⟨o.val, h, hℓ⟩
  obtain ⟨k, h₁, h₂⟩ := hpart
  have e := AtMostOneRayPerSite.star_eq ⟨hv'.side.uniq⟩ h₂ hc
  have e' : (transferOcc hv hv' o).val = Classical.choose (hv'.cover _ (holds_site hv hℓ)) := rfl
  rw [e', ← e]
  exact h₁

include hP in
theorem transferOcc_transferOcc (o : Ψ.Occurrence) :
    transferOcc hv' hv (transferOcc hv hv' o) = o := by
  obtain ⟨ℓ, hℓ⟩ := hv.holds o.val o.property
  have h₁ := holds_transferOcc hv hv' hP hℓ
  have h₂ := holds_transferOcc hv' hv hP.symm h₁
  exact Subtype.ext (AtMostOneRayPerSite.star_eq ⟨hv.side.uniq⟩ h₂ hℓ)

include hP in
/-- **Back again**: a leaf of the transferred star is a leaf of the star. -/
theorem holds_of_transferOcc {o : Ψ.Occurrence} {ℓ : StableSite}
    (h : HoldsSite Ψ' (placedSign Θ) (transferOcc hv hv' o).val ℓ) :
    HoldsSite Ψ (placedSign Θ) o.val ℓ := by
  have h' := holds_transferOcc hv' hv hP.symm h
  rwa [transferOcc_transferOcc hv hv' hP] at h'

/-- **The stars, matched by their leaves.** -/
noncomputable def occBijection : IndexBijection Ψ.Occurrence Ψ'.Occurrence where
  forward := transferOcc hv hv'
  backward := transferOcc hv' hv
  leftInv := transferOcc_transferOcc hv hv' hP
  rightInv := transferOcc_transferOcc hv' hv hP.symm

/-- **The rays of matched stars, matched by their leaves.** -/
noncomputable def rayBijection (o : Ψ.Occurrence) :
    IndexBijection (Fin (Ψ.starAt o).1) (Fin (Ψ'.starAt (transferOcc hv hv' o)).1) where
  forward i := ⟨posOfLeaf Ψ' (placedSign Θ) (transferOcc hv hv' o).val (leafOfPos Ψ o i),
    posOfLeaf_lt (holds_transferOcc hv hv' hP (holds_leafOfPos hv o i))⟩
  backward j := ⟨posOfLeaf Ψ (placedSign Θ) o.val (leafOfPos Ψ' (transferOcc hv hv' o) j),
    posOfLeaf_lt (holds_of_transferOcc hv hv' hP (holds_leafOfPos hv' _ j))⟩
  leftInv i := by
    apply Fin.ext
    simp only
    rw [leafOfPos_posOfLeaf hv' (holds_transferOcc hv hv' hP (holds_leafOfPos hv o i))]
    exact posOfLeaf_leafOfPos hv o i
  rightInv j := by
    apply Fin.ext
    simp only
    rw [leafOfPos_posOfLeaf hv (holds_of_transferOcc hv hv' hP (holds_leafOfPos hv' _ j))]
    exact posOfLeaf_leafOfPos hv' _ j

theorem leafOfPos_rayBijection (o : Ψ.Occurrence) (i : Fin (Ψ.starAt o).1) :
    leafOfPos Ψ' (transferOcc hv hv' o) ((rayBijection hv hv' hP o).forward i) = leafOfPos Ψ o i :=
  leafOfPos_posOfLeaf hv' (holds_transferOcc hv hv' hP (holds_leafOfPos hv o i))

include hv in
/-- **Two leaves of one star share a variable exactly when they are in one class.** -/
theorem pairPart_leafOfPos_iff (o : Ψ.Occurrence) (i j : Fin (Ψ.starAt o).1) :
    pairPart Ψ (leafOfPos Ψ o i) (leafOfPos Ψ o j) ↔ varOfPos Ψ o i = varOfPos Ψ o j := by
  have ri := (rayRef_starAt o i).trans (congrArg some (starAt_eq_siteRay hv o i))
  have rj := (rayRef_starAt o j).trans (congrArg some (starAt_eq_siteRay hv o j))
  constructor
  · rintro ⟨k, p, p', b, b', z, h₁, h₂⟩
    have s₁ := (hv.side.rayRef_siteRay h₁).2.2
    have s₂ := (hv.side.rayRef_siteRay h₂).2.2
    subst s₁ s₂
    have e₁ := hv.side.uniq h₁ ri
    have e₂ := hv.side.uniq h₂ rj
    simp only [Prod.mk.injEq] at e₁ e₂
    obtain ⟨rfl, rfl⟩ := e₁
    obtain ⟨-, rfl⟩ := e₂
    rw [ri] at h₁
    rw [rj] at h₂
    have z₁ := (siteRay_inj (Option.some.inj h₁)).2.2
    have z₂ := (siteRay_inj (Option.some.inj h₂)).2.2
    exact (Term.var.inj z₁).trans (Term.var.inj z₂).symm
  · intro e
    refine ⟨o.val, i.val, j.val, placedSign Θ (leafOfPos Ψ o i), placedSign Θ (leafOfPos Ψ o j),
      varOfPos Ψ o i, ri, ?_⟩
    rw [e]
    exact rj

include hP in
theorem exists_varPermutation (hC : pairPart Ψ = pairPart Ψ') (o : Ψ.Occurrence) :
    ∃ ν : VariablePermutation, ∀ i, ν.forward (varOfPos Ψ o i) =
      varOfPos Ψ' (transferOcc hv hv' o) ((rayBijection hv hv' hP o).forward i) := by
  let L : List (Nat × Nat) := (List.finRange (Ψ.starAt o).1).map fun i =>
    (varOfPos Ψ o i, varOfPos Ψ' (transferOcc hv hv' o) ((rayBijection hv hv' hP o).forward i))
  have key : ∀ i j : Fin (Ψ.starAt o).1, varOfPos Ψ o i = varOfPos Ψ o j ↔
      varOfPos Ψ' (transferOcc hv hv' o) ((rayBijection hv hv' hP o).forward i) =
        varOfPos Ψ' (transferOcc hv hv' o) ((rayBijection hv hv' hP o).forward j) := by
    intro i j
    rw [← pairPart_leafOfPos_iff hv o, ← pairPart_leafOfPos_iff hv' (transferOcc hv hv' o),
      leafOfPos_rayBijection, leafOfPos_rayBijection, hC]
  obtain ⟨ν, hν⟩ := VariablePermutation.exists_extending L (by
    intro p hp q hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
    exact key i j)
  exact ⟨ν, fun i => hν _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)⟩

/-- **Matched stars are variants**: the rays matched by their leaves, the variables by a
permutation extending the matching of the classes. -/
noncomputable def starVariant (hC : pairPart Ψ = pairPart Ψ') (o : Ψ.Occurrence) :
    (Ψ.starAt o).VariantMap (Ψ'.starAt (transferOcc hv hv' o)) where
  rays := rayBijection hv hv' hP o
  permutation := Classical.choose (exists_varPermutation hv hv' hP hC o)
  maps i := by
    rw [starAt_eq_siteRay hv o i, starAt_eq_siteRay hv' _ ((rayBijection hv hv' hP o).forward i),
      leafOfPos_rayBijection, ← Classical.choose_spec (exists_varPermutation hv hv' hP hC o) i]
    rfl

include hv hv' hP in
/-- **Lemma 2.1 (⇐), on constellations**: two constellations satisfying (a), (b) and (d) with the
same star partition and the same class partition are equivalent presentations. -/
theorem presentationEquivalent_of_partitions (hC : pairPart Ψ = pairPart Ψ') :
    Ψ.PresentationEquivalent Ψ' :=
  ⟨⟨occBijection hv hv' hP, starVariant hv hv' hP hC⟩⟩

end Construction

/-! ## Lemma 2.1: `~E` on G-nets is the star partition and the class partition -/

section Lemma21

variable {Θ : Placement}

/-- **Lemma 2.1**: two G-nets are equal up to `~E` exactly when they have the same star partition
and the same class partition. -/
theorem erasedEquivalent_iff_partitions (N N' : GNet Θ) :
    ErasedEquivalent N.stars N'.stars ↔
      starPartition N.stars (placedSign Θ) = starPartition N'.stars (placedSign Θ) ∧
        pairPart N.stars = pairPart N'.stars := by
  rw [← GNet.presentationEquivalent_iff_erasedEquivalent]
  constructor
  · intro h
    exact ⟨(starPartition_presentationEquivalent h _).symm,
      (pairPart_presentationEquivalent h).symm⟩
  · rintro ⟨hP, hC⟩
    exact presentationEquivalent_of_partitions N.side N'.side hP hC

end Lemma21

/-! ## Colour trees on any partition of the leaves -/

section LeafPartitions

/-- **A partition of exactly the leaves of `Θ`.** -/
structure LeafPart (Θ : Placement) (Q : Part) : Prop where
  part : IsPart Q
  dom : ∀ ℓ, Q ℓ ℓ → placedSites Θ ℓ
  cover : ∀ ℓ, placedSites Θ ℓ → Q ℓ ℓ

variable {Θ : Placement} {Q : Part} {N : Nat} {c : StableSite → Branch}
  {Ψ : RawConstellation signature}

variable (hQ : LeafPart Θ Q) (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)

include hQ hN in
/-- **The colour tree of a partition of the leaves has bounded support.** -/
theorem LeafPart.colourTree_supportBelow : (colourTree Θ Q N c).SupportBelow N := fun m hm => by
  obtain ⟨ℓ, hl, rfl⟩ := colourTree_isSome.mp hm
  exact hN _ (hQ.dom _ (IsPart.left hQ.part (canon_spec hl)))

include hQ in
theorem LeafPart.colourTree_located : Located (placedSites Θ) (colourTree Θ Q N c) := by
  intro m i x hx
  rcases colourTree_rayRef hx with rfl | ⟨ℓ, hl, -, -, rfl⟩
  · exact .inr (PlainTerm.var 0)
  · exact .inl ⟨_, _, _, hQ.dom ℓ hl, plainTerm_branchTerm _, rfl⟩

include hQ in
/-- **The colour tree of a partition of the leaves is a test side.** -/
theorem LeafPart.colourTree_testSide :
    TestSide (colourTree Θ Q N c) (placedSites Θ) (placedSign Θ) where
  loc := hQ.colourTree_located
  uniq := fun {ℓ k p k' p' t t'} h h' => by
    obtain ⟨-, rfl, rfl, -⟩ := colourTree_siteRay h
    obtain ⟨-, rfl, rfl, -⟩ := colourTree_siteRay h'
    rfl
  free := fun {ℓ k p k' p' t s} _ h' => by
    obtain ⟨-, -, -, e, -⟩ := colourTree_siteRay h'
    cases hs : placedSign Θ ℓ <;> rw [hs] at e <;> simp at e

include hQ hN in
/-- **The star partition of the colour tree of `Q` is `Q`.** -/
theorem LeafPart.starPartition_colourTree :
    starPartition (colourTree Θ Q N c) (fun ℓ => !placedSign Θ ℓ) = Q := by
  funext x y
  apply propext
  rw [starPartition]
  constructor
  · rintro ⟨m, hx, hy⟩
    obtain ⟨hlx, rfl⟩ := (holdsSite_colourTree_iff hN hQ.dom).mp hx
    obtain ⟨hly, e⟩ := (holdsSite_colourTree_iff hN hQ.dom).mp hy
    exact rel_of_blockIndex hQ.part hlx hly e
  · intro hxy
    exact ⟨blockIndex Q x, (holdsSite_colourTree_iff hN hQ.dom).mpr ⟨hQ.part.left hxy, rfl⟩,
      (holdsSite_colourTree_iff hN hQ.dom).mpr ⟨hQ.part.right hxy, blockIndex_eq hQ.part hxy⟩⟩

include hQ hN in
theorem LeafPart.colourTree_holds {m : Nat} (hm : (colourTree Θ Q N c m).isSome) :
    ∃ ℓ, HoldsSite (colourTree Θ Q N c) (fun ℓ => !placedSign Θ ℓ) m ℓ := by
  obtain ⟨ℓ, hl, rfl⟩ := colourTree_isSome.mp hm
  exact ⟨ℓ, (holdsSite_colourTree_iff hN hQ.dom).mpr ⟨hl, rfl⟩⟩

include hQ hN in
/-- **The colour tree of a partition of the leaves is in the universe**: it has no link. -/
theorem LeafPart.colourTree_universe : Universe (placedSites Θ) (colourTree Θ Q N c) := by
  have ray : ∀ {n q : Nat} {x : Term signature}, (colourTree Θ Q N c).rayRef n q = some x →
      PlainTerm x ∨ ∃ ℓ, placedSites Θ ℓ ∧ x = siteRay (!placedSign Θ ℓ) ℓ (branchTerm (c ℓ)) :=
    fun {n q x} hx => by
      rcases colourTree_rayRef hx with rfl | ⟨ℓ, hl, -, -, rfl⟩
      · exact .inl (PlainTerm.var 0)
      · exact .inr ⟨ℓ, hQ.dom ℓ hl, rfl⟩
  refine ⟨RawConstellation.linearConstellations_of_noLink (fun a b x y hx hy hdl => ?_)
    (hQ.colourTree_supportBelow hN), fun k p x hx => ?_⟩
  · rcases ray hx with h | ⟨ℓ, -, rfl⟩
    · exact not_dual_plain_left h hdl
    · rcases ray hy with h | ⟨ℓ', -, rfl⟩
      · exact not_dual_plain_right h hdl
      · obtain ⟨e, rfl, -⟩ :=
          (dual_siteRay_iff (plainTerm_branchTerm _) (plainTerm_branchTerm _)).mp hdl
        cases hs : placedSign Θ ℓ <;> rw [hs] at e <;> simp at e
  · rcases ray hx with h | ⟨ℓ, hℓ, rfl⟩
    · exact .inr h
    · exact .inl ⟨_, ℓ, _, hℓ, plainTerm_branchTerm _, rfl⟩

include hQ hN in
/-- **A member's erased form beside the colour tree of a partition of the leaves**: site-matched,
with at most one partner and bounded support. -/
theorem LeafPart.frame_colourTree_facts (hv : VariableSide Θ Ψ) :
    SiteMatched Ψ (colourTree Θ Q N c) (placedSign Θ) (fun ℓ => !placedSign Θ ℓ) N ∧
      (frame Ψ (colourTree Θ Q N c)).AtMostOnePartner selectStable ∧
        ∃ M, (frame Ψ (colourTree Θ Q N c)).SupportBelow M := by
  have pT := hQ.colourTree_testSide (c := c) (N := N)
  obtain ⟨M, hM⟩ := hv.support
  exact ⟨siteMatched_of_varPayloads hv.side (variableSide_varRays hv) pT hN,
    frame_atMostOnePartner hv.side pT,
    ⟨_, ProofStructure.supportBelow_disjointUnion hM (hQ.colourTree_supportBelow hN)⟩⟩

include hQ hN in
/-- **The links beside an unsplit colouring are solved**, one substitution per star: in the
member's star `k`, a variable takes the colour of its chosen leaf. No tree is needed. -/
theorem LeafPart.frame_colourTree_solved (hv : VariableSide Θ Ψ) (hs : ¬ SplitBy c Ψ) :
    (frame Ψ (colourTree Θ Q N c)).LinksSolvedBySubstitutions selectStable
      (unsplitSubst Ψ c) := by
  obtain ⟨H, -, -⟩ := hQ.frame_colourTree_facts hN (c := c) hv
  have κ_even : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {z : Nat},
      Ψ.rayRef k p = some (siteRay b ℓ (.var z)) →
        unsplitSubst Ψ c (2 * k) z = branchTerm (c ℓ) := by
    intro k p b ℓ z hr
    obtain ⟨p', b', hr'⟩ := chosenLeaf_spec hr
    have e : c (chosenLeaf Ψ k z) = c ℓ :=
      Classical.byContradiction fun hne' => hs ⟨k, p', p, b', b, _, ℓ, z, hr', hr, hne'⟩
    show (if 2 * k % 2 = 0 then branchTerm (c (chosenLeaf Ψ (2 * k / 2) z)) else .var z) = _
    rw [ite_eq_left (show 2 * k % 2 = 0 by omega), show 2 * k / 2 = k by omega, e]
  have κ_odd : ∀ k, unsplitSubst Ψ c (2 * k + 1) = Term.var := fun k => by
    funext z
    show (if (2 * k + 1) % 2 = 0 then _ else Term.var z) = _
    rw [ite_eq_right (show ¬ (2 * k + 1) % 2 = 0 by omega)]
  intro i j r s hd
  have hl : (frame Ψ (colourTree Θ Q N c)).LinkedRefs selectStable (i, r.index.val)
      (j, s.index.val) := ⟨_, _, r.rayRef_eq, s.rayRef_eq, hd⟩
  obtain ⟨ℓ, k, p, k', p', t, t', hA, hB, hab⟩ := H.links hl
  obtain ⟨b₀, ℓ₀, z, e₀⟩ := variableSide_varRays hv hA
  obtain ⟨-, -, rfl⟩ := siteRay_inj e₀
  obtain ⟨-, -, -, -, rfl⟩ := colourTree_siteRay hB
  have hrA : (frame Ψ (colourTree Θ Q N c)).rayRef (2 * k) p =
      some (siteRay (placedSign Θ ℓ) ℓ (.var z)) := ProofStructure.rayRef_even hA
  have hrB : (frame Ψ (colourTree Θ Q N c)).rayRef (2 * k' + 1) p' =
      some (siteRay (!placedSign Θ ℓ) ℓ (branchTerm (c ℓ))) := rayRef_odd hB
  have side : ∀ {a : Nat} {q : IndexedRay (frame Ψ (colourTree Θ Q N c)) a} {n m : Nat}
      {x : Term signature}, (a, q.index.val) = (n, m) →
        (frame Ψ (colourTree Θ Q N c)).rayRef n m = some x → a = n ∧ q.value = x := by
    intro a q n m x e hx
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, hm⟩ := e
    have := q.rayRef_eq
    rw [hm, hx] at this
    exact ⟨rfl, (Option.some.inj this).symm⟩
  have value : Term.subst (unsplitSubst Ψ c (2 * k))
      (Term.underlying (siteRay (placedSign Θ ℓ) ℓ (.var z))) =
      Term.subst (unsplitSubst Ψ c (2 * k' + 1))
        (Term.underlying (siteRay (!placedSign Θ ℓ) ℓ (branchTerm (c ℓ)))) := by
    rw [subst_underlying_siteRay _ _ _ (PlainTerm.var z),
      subst_underlying_siteRay _ _ _ (plainTerm_branchTerm _), κ_odd, subst_branchTerm]
    show Term.app _ (fun _ => unsplitSubst Ψ c (2 * k) z) = _
    rw [κ_even hA]
  rcases hab with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · obtain ⟨hi, hrv⟩ := side e₁ hrA
    obtain ⟨hj, hsv⟩ := side e₂ hrB
    have ei : unsplitSubst Ψ c i = unsplitSubst Ψ c (2 * k) := by rw [hi]
    have ej : unsplitSubst Ψ c j = unsplitSubst Ψ c (2 * k' + 1) := by rw [hj]
    rw [hrv, hsv, ei, ej]
    exact value
  · obtain ⟨hi, hrv⟩ := side e₁ hrB
    obtain ⟨hj, hsv⟩ := side e₂ hrA
    have ei : unsplitSubst Ψ c i = unsplitSubst Ψ c (2 * k' + 1) := by rw [hi]
    have ej : unsplitSubst Ψ c j = unsplitSubst Ψ c (2 * k) := by rw [hj]
    rw [hrv, hsv, ei, ej]
    exact value.symm

include hQ hN in
/-- **An unsplit member beside the colour tree of a partition that its star partition is a tree
with has one class.** -/
theorem LeafPart.frame_colourTree_singleClass (hv : VariableSide Θ Ψ)
    (ht : Tree N (starPartition Ψ (placedSign Θ)) Q) (hne : ∃ k, (Ψ k).isSome)
    (hs : ¬ SplitBy c Ψ) : (frame Ψ (colourTree Θ Q N c)).SingleClass selectStable := by
  obtain ⟨H, hone, M, hsupp⟩ := hQ.frame_colourTree_facts hN (c := c) hv
  have hst := hQ.starPartition_colourTree hN (c := c)
  have hac : DependencyAcyclic (frame Ψ (colourTree Θ Q N c)) selectStable :=
    H.dependencyAcyclic (by rw [hst]; exact ht.forest)
  have hreach := H.linkReach (by rw [hst]; exact ht.connected) hv.holds
    (fun _ hm => hQ.colourTree_holds hN hm)
  obtain ⟨k, hk⟩ := hne
  have ho : ((frame Ψ (colourTree Θ Q N c)) (2 * k)).isSome := by
    show (Ψ.disjointUnion _ (2 * k)).isSome
    rw [RawConstellation.disjointUnion_even]
    exact hk
  exact singleClass_of_solvedTreeBySubstitutions hsupp hone hac ⟨⟨_, ho⟩⟩ hreach
    (hQ.frame_colourTree_solved hN hv hs)

end LeafPartitions

/-! ## The double-link test -/

section Transversal

variable {Θ : Placement} {P : Part} {a b : StableSite} {N : Nat}

/-- **The sites of `q₀`**: `a`, `b`, and the canonical member of every other block of `P`. -/
def transversalSites (Θ : Placement) (P : Part) (a b : StableSite) : StableSite → Prop :=
  fun x => x = a ∨ x = b ∨ (placedSites Θ x ∧ canon P x = x ∧ ¬ P x a ∧ ¬ P x b)

/-- **One block and singletons**: the sites `L₁` as one block, every other leaf alone. -/
def oneBlockPart (Θ : Placement) (L₁ : StableSite → Prop) : Part :=
  union (fun x y => L₁ x ∧ L₁ y) (fun x y => x = y ∧ placedSites Θ x ∧ ¬ L₁ x)

theorem transversalSites_site (ha : placedSites Θ a) (hb : placedSites Θ b) {x : StableSite}
    (h : transversalSites Θ P a b x) : placedSites Θ x := by
  rcases h with rfl | rfl | ⟨h, -⟩
  · exact ha
  · exact hb
  · exact h

/-- **Every leaf's block meets the sites of `q₀`.** -/
theorem exists_transversalSites (hP : IsPart P) (hdom : ∀ ℓ, P ℓ ℓ ↔ placedSites Θ ℓ)
    {z : StableSite} (hz : placedSites Θ z) : ∃ x, transversalSites Θ P a b x ∧ P x z := by
  by_cases hza : P z a
  · exact ⟨a, .inl rfl, hP.symm hza⟩
  by_cases hzb : P z b
  · exact ⟨b, .inr (.inl rfl), hP.symm hzb⟩
  have hc : P (canon P z) z := canon_spec ((hdom z).mpr hz)
  exact ⟨canon P z, .inr (.inr ⟨(hdom _).mp (hP.left hc), canon_eq hP hc,
    fun h => hza (hP.trans (hP.symm hc) h), fun h => hzb (hP.trans (hP.symm hc) h)⟩), hc⟩

/-- **The sites of `q₀` meet each block at most once.** -/
theorem transversalSites_unique (hP : IsPart P) (hab : ¬ P a b) {x y : StableSite}
    (hx : transversalSites Θ P a b x) (hy : transversalSites Θ P a b y) (hxy : P x y) : x = y := by
  rcases hx with rfl | rfl | ⟨-, hcx, hxa, hxb⟩ <;>
    rcases hy with rfl | rfl | ⟨-, hcy, hya, hyb⟩
  · rfl
  · exact absurd hxy hab
  · exact absurd (hP.symm hxy) hya
  · exact absurd (hP.symm hxy) hab
  · rfl
  · exact absurd (hP.symm hxy) hyb
  · exact absurd hxy hxa
  · exact absurd hxy hxb
  · rw [← hcx, ← hcy]
    exact canon_eq hP hxy

/-- **One block and singletons make a partition of the leaves.** -/
theorem leafPart_oneBlockPart {L₁ : StableSite → Prop} (hL₁ : ∀ x, L₁ x → placedSites Θ x) :
    LeafPart Θ (oneBlockPart Θ L₁) where
  part := by
    refine ⟨fun h => h.elim (fun h => .inl ⟨h.2, h.1⟩)
      (fun ⟨e, h, h'⟩ => .inr ⟨e.symm, e ▸ h, e ▸ h'⟩), fun {x y z} h h' => ?_⟩
    rcases h with ⟨hx, hy⟩ | ⟨rfl, hx, hx'⟩
    · rcases h' with ⟨-, hz⟩ | ⟨rfl, -, hy'⟩
      · exact .inl ⟨hx, hz⟩
      · exact absurd hy hy'
    · exact h'
  dom := fun ℓ h => h.elim (fun h => hL₁ ℓ h.1) (fun h => h.2.1)
  cover := fun ℓ h => (Classical.em (L₁ ℓ)).elim (fun h' => .inl ⟨h', h'⟩)
    (fun h' => .inr ⟨rfl, h, h'⟩)

/-- **Through singletons, a block path stays in one block.** -/
theorem blockPath_singletons {Y : Part} (hP : IsPart P) (hY : ∀ x y, Y x y → x = y) :
    ∀ {x y : StableSite}, BlockPath P Y x y → P x x → P x y := by
  intro x y h
  induction h with
  | left h => exact fun _ => h
  | right h =>
      intro hx
      rw [← hY _ _ h]
      exact hx
  | trans _ _ ih₁ ih₂ =>
      intro hx
      have h₁ := ih₁ hx
      exact hP.trans h₁ (ih₂ (hP.right h₁))

/-- **The star partition is a tree with one block and singletons** when the block meets each
block of the star partition exactly once: the composition lemma (`tree_of_compose`), the
singletons contracted away. -/
theorem tree_oneBlockPart (hP : IsPart P) (hdom : ∀ ℓ, P ℓ ℓ ↔ placedSites Θ ℓ)
    (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N) {L₁ : StableSite → Prop}
    (hex : ∀ z, placedSites Θ z → ∃ x, L₁ x ∧ P x z)
    (huniq : ∀ x y, L₁ x → L₁ y → P x y → x = y) (hne : ∃ x, L₁ x) :
    Tree N P (oneBlockPart Θ L₁) := by
  let X : Part := fun x y => L₁ x ∧ L₁ y
  let Y : Part := fun x y => x = y ∧ placedSites Θ x ∧ ¬ L₁ x
  have hX : IsPart X := ⟨fun h => ⟨h.2, h.1⟩, fun h h' => ⟨h.1, h'.2⟩⟩
  have hY : IsPart Y := ⟨fun ⟨e, h, h'⟩ => ⟨e.symm, e ▸ h, e ▸ h'⟩,
    fun ⟨e, h, h'⟩ ⟨e', _, _⟩ => ⟨e.trans e', h, h'⟩⟩
  have S : Setting L₁ P X Y := ⟨hP, hX, hY, fun _ h => h.1, fun _ h => h.2.2⟩
  have hNd : ∀ ℓ, Dom P Y ℓ → ℓ.key < N := fun ℓ h =>
    hN ℓ (h.elim (fun h => (hdom ℓ).mp h) (fun h => h.2.1))
  have hf : Forest N P Y := forest_of_singletons fun _ _ h => h.1
  have hne' : NoEmpty P Y L₁ := fun z hz => by
    obtain ⟨x, hx, hxz⟩ := hex z (hz.elim (fun h => (hdom z).mp h) (fun h => h.2.1))
    exact ⟨x, hx, hP.left hxz, .left hxz⟩
  have hc : ∀ x y, comp P Y L₁ x y → x = y := fun x y ⟨hx, hxx, hy, _, hp⟩ =>
    huniq x y hx hy (blockPath_singletons hP (fun _ _ h => h.1) hp hxx)
  have ht : Tree N (comp P Y L₁) X := by
    refine ⟨forest_symm (forest_of_singletons hc), fun x y hx hy => ?_, ?_⟩
    · exact .right ⟨hx.elim (fun h => h.1) (fun h => h.1), hy.elim (fun h => h.1) (fun h => h.1)⟩
    · obtain ⟨x, hx⟩ := hne
      exact ⟨x, .inr ⟨hx, hx⟩⟩
  exact tree_of_compose S hNd hf hne' ht

end Transversal

/-! ## The verdicts of the double-link test -/

section Verdicts

variable {Θ : Placement} {Q : Part} {N : Nat} {c : StableSite → Branch}
  {Ψ : RawConstellation signature}

variable (hQ : LeafPart Θ Q) (hN : ∀ ℓ, placedSites Θ ℓ → ℓ.key < N)

include hQ hN in
/-- **Every ray beside the colour tree that has a colour has exactly one partner**: a member's ray
the tree's ray at its leaf, a tree's site ray the member's ray at its leaf. -/
theorem LeafPart.frame_colourTree_uniquePartners (hv : VariableSide Θ Ψ) :
    (frame Ψ (colourTree Θ Q N c)).UniquePartners selectStable := by
  obtain ⟨H, hone, -⟩ := hQ.frame_colourTree_facts hN (c := c) hv
  intro i r hr
  have hx := r.rayRef_eq
  rw [RawConstellation.rayRef_disjointUnion] at hx
  split at hx
  · rename_i hi
    obtain ⟨b, ℓ, z, e⟩ := variableSide_varRays hv hx
    rw [e] at hx
    obtain ⟨-, hℓ, rfl⟩ := hv.side.rayRef_siteRay hx
    have hT := colourTree_ray (Θ := Θ) (c := c) (hQ.cover ℓ hℓ) (hN ℓ hℓ)
    obtain ⟨s, -, hs⟩ := RawConstellation.exists_ray_of_rayRef (rayRef_odd (Φ := Ψ) hT)
    have hd : Dual selectStable r.value s.value := by
      rw [e, hs]
      exact H.dual hx hT
    exact ⟨_, s, hd, fun j' s' hd' => by
      obtain ⟨e₁, e₂⟩ := hone r s s' hd hd'
      exact ⟨e₁.symm, e₂.symm⟩⟩
  · rcases colourTree_rayRef hx with e | ⟨ℓ, hl, -, -, e⟩
    · exact absurd (e ▸ hr) (PlainTerm.not_hasSelectedColour (PlainTerm.var 0))
    · obtain ⟨k, p, t, hk⟩ := hv.cover ℓ (hQ.dom ℓ hl)
      obtain ⟨s, -, hs⟩ := RawConstellation.exists_ray_of_rayRef
        (ProofStructure.rayRef_even (Ψ := colourTree Θ Q N c) hk)
      have hd : Dual selectStable r.value s.value := by
        rw [e, hs]
        exact (H.dual hk (colourTree_ray (Θ := Θ) (c := c) hl (hN ℓ (hQ.dom ℓ hl)))).symm
      exact ⟨_, s, hd, fun j' s' hd' => by
        obtain ⟨e₁, e₂⟩ := hone r s s' hd hd'
        exact ⟨e₁.symm, e₂.symm⟩⟩

include hQ hN in
/-- **A double link to one star of the colour tree gives infinitely many classes**: two leaves in
one star of the member and in one block of `Q` give a closed walk of two distinct links, and every
diagram is correct when the colouring splits no class. -/
theorem LeafPart.frame_colourTree_not_finiteClasses (hv : VariableSide Θ Ψ) (hs : ¬ SplitBy c Ψ)
    {x y : StableSite} (hxy : x ≠ y) (hQxy : Q x y)
    (hP : starPartition Ψ (placedSign Θ) x y) :
    ¬ (frame Ψ (colourTree Θ Q N c)).FiniteClasses selectStable := by
  obtain ⟨H, -, M, hsupp⟩ := hQ.frame_colourTree_facts hN (c := c) hv
  obtain ⟨k, ⟨px, tx, hx⟩, ⟨py, ty, hy⟩⟩ := hP
  have hlx := hQ.part.left hQxy
  have hly := hQ.part.right hQxy
  have hTx := colourTree_ray (Θ := Θ) (c := c) hlx (hN x (hQ.dom x hlx))
  have hTy := colourTree_ray (Θ := Θ) (c := c) hly (hN y (hQ.dom y hly))
  rw [← blockIndex_eq hQ.part hQxy] at hTy
  obtain ⟨rx, -, hrx⟩ := RawConstellation.exists_ray_of_rayRef
    (ProofStructure.rayRef_even (Ψ := colourTree Θ Q N c) hx)
  obtain ⟨sx, hsx₁, hsx⟩ := RawConstellation.exists_ray_of_rayRef (rayRef_odd (Φ := Ψ) hTx)
  obtain ⟨ry, -, hry⟩ := RawConstellation.exists_ray_of_rayRef
    (ProofStructure.rayRef_even (Ψ := colourTree Θ Q N c) hy)
  obtain ⟨sy, hsy₁, hsy⟩ := RawConstellation.exists_ray_of_rayRef (rayRef_odd (Φ := Ψ) hTy)
  let ex : DependencyEdge (frame Ψ (colourTree Θ Q N c)) selectStable :=
    ⟨_, _, rx, sx, by rw [hrx, hsx]; exact H.dual hx hTx⟩
  let ey : DependencyEdge (frame Ψ (colourTree Θ Q N c)) selectStable :=
    ⟨_, _, ry, sy, by rw [hry, hsy]; exact H.dual hy hTy⟩
  have hw : DependencyWalk (⟨ex, false⟩ : DependencyDart _ _) ⟨ey, true⟩ := by
    refine .cons rfl (fun hrev => hxy ?_) (.single _)
    have e := hrev.2.1
    simp only [DependencyDart.tailPosition, DependencyDart.headPosition, ↓reduceIte] at e
    exact StableSite.key_injective (hsx₁.symm.trans (e.symm.trans hsy₁))
  exact RawConstellation.not_finiteClasses_of_closedWalk_of_diagramsCorrect hsupp
    (hQ.frame_colourTree_uniquePartners hN hv)
    (RawConstellation.LinksSolvedBySubstitutions.diagramsCorrect
      (hQ.frame_colourTree_solved hN hv hs)) hw rfl

include hQ hN in
/-- **An unsplit member whose star partition is a tree with `Q` passes the colour tree of `Q`.** -/
theorem LeafPart.orthogonal_colourTree (hv : VariableSide Θ Ψ)
    (ht : Tree N (starPartition Ψ (placedSign Θ)) Q) (hne : ∃ k, (Ψ k).isSome)
    (hs : ¬ SplitBy c Ψ) : Orthogonal (placedSites Θ) (colourTree Θ Q N c) Ψ := by
  have hsc := hQ.frame_colourTree_singleClass hN hv ht hne hs
  obtain ⟨-, hone, M, hsupp⟩ := hQ.frame_colourTree_facts hN (c := c) hv
  have e := RawConstellation.disjointUnion_comm Ψ (colourTree Θ Q N c)
  have hu : Universe (placedSites Θ) (frame Ψ (colourTree Θ Q N c)) :=
    ⟨⟨⟨M, hsupp⟩, hone, hsc.finiteClasses⟩, frame_located hv.side hQ.colourTree_testSide⟩
  exact ⟨hu.of_equiv (fun _ h => h) e, hsc.of_presentationEquiv e⟩

include hQ hN in
/-- **A member with two leaves in one star and in one block of `Q` fails the colour tree of `Q`**,
when the colouring splits no class: the union has infinitely many classes. -/
theorem LeafPart.not_orthogonal_colourTree (hv : VariableSide Θ Ψ) (hs : ¬ SplitBy c Ψ)
    {x y : StableSite} (hxy : x ≠ y) (hQxy : Q x y)
    (hP : starPartition Ψ (placedSign Θ) x y) :
    ¬ Orthogonal (placedSites Θ) (colourTree Θ Q N c) Ψ := fun ho =>
  hQ.frame_colourTree_not_finiteClasses hN hv hs hxy hQxy hP
    (ho.1.1.2.2.of_presentationEquiv (RawConstellation.disjointUnion_comm _ _))

end Verdicts

/-! ## Case 1: different star partitions -/

section StarPartitions

variable {Θ : Placement} {Φ₁ Φ₂ : RawConstellation signature}

/-- **A constant colouring splits no class.** -/
theorem not_splitBy_const (Ψ : RawConstellation signature) : ¬ SplitBy (fun _ => .left) Ψ :=
  fun ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => h rfl

/-- **Different star partitions are separated** by the colour tree of a one-block partition. With
`a` and `b` in one star of `Φ₂` and in different stars of `Φ₁`, the block `q₀` holds `a`, `b` and
one leaf of every other star of `Φ₁` (`transversalSites`), every other leaf alone
(`oneBlockPart`): `Φ₁` beside it is one solved tree, and `Φ₂` beside it has a double link to `q₀`,
so infinitely many classes. -/
theorem exists_test_of_starPartition (hΘ : PlacedApart Θ) (h₁ : SignTested Θ Φ₁)
    (h₂ : SignTested Θ Φ₂) {a b : StableSite}
    (h₂ab : starPartition (erasePlain Φ₂) (placedSign Θ) a b)
    (h₁ab : ¬ starPartition (erasePlain Φ₁) (placedSign Θ) a b) :
    ∃ T, Universe (placedSites Θ) T ∧ Orthogonal (placedSites Θ) T Φ₁ ∧
      ¬ Orthogonal (placedSites Θ) T Φ₂ := by
  obtain ⟨hv₁, -⟩ := variableSide_of_signTested hΘ h₁
  obtain ⟨hv₂, -⟩ := variableSide_of_signTested hΘ h₂
  have hP : IsPart (starPartition (erasePlain Φ₁) (placedSign Θ)) :=
    isPart_starPartition ⟨hv₁.side.uniq⟩
  have hdom : ∀ ℓ, starPartition (erasePlain Φ₁) (placedSign Θ) ℓ ℓ ↔ placedSites Θ ℓ :=
    fun ℓ => ⟨fun ⟨_, h, _⟩ => holds_site hv₁ h,
      fun h => let ⟨k, hk⟩ := hv₁.cover ℓ h; ⟨k, hk, hk⟩⟩
  obtain ⟨k₂, ha₂, hb₂⟩ := h₂ab
  have ha : placedSites Θ a := holds_site hv₂ ha₂
  have hb : placedSites Θ b := holds_site hv₂ hb₂
  have hab : a ≠ b := fun e => h₁ab (e ▸ (hdom a).mpr ha)
  have hQ : LeafPart Θ (oneBlockPart Θ (transversalSites Θ
      (starPartition (erasePlain Φ₁) (placedSign Θ)) a b)) :=
    leafPart_oneBlockPart fun _ h => transversalSites_site ha hb h
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  have ht := tree_oneBlockPart (N := N) hP hdom hN (fun z hz => exists_transversalSites hP hdom hz)
    (fun x y hx hy hxy => transversalSites_unique hP h₁ab hx hy hxy) ⟨a, .inl rfl⟩
  have hQab : oneBlockPart Θ (transversalSites Θ (starPartition (erasePlain Φ₁) (placedSign Θ)) a b)
      a b := .inl ⟨.inl rfl, .inr (.inl rfl)⟩
  obtain ⟨k₁, hk₁⟩ := hv₁.cover a ha
  refine ⟨colourTree Θ _ N (fun _ => .left), hQ.colourTree_universe hN, ?_, ?_⟩
  · rw [orthogonal_erasedEquivalent_iff (erasedEquivalent_erasePlain Φ₁)]
    exact hQ.orthogonal_colourTree hN hv₁ ht ⟨k₁, holds_isSome hk₁⟩ (not_splitBy_const _)
  · rw [orthogonal_erasedEquivalent_iff (erasedEquivalent_erasePlain Φ₂)]
    exact hQ.not_orthogonal_colourTree hN hv₂ (not_splitBy_const _) hab hQab ⟨k₂, ha₂, hb₂⟩

end StarPartitions

/-! ## Case 2: different class partitions, and M2.9 -/

section M29

variable {Θ : Placement} {Φ₁ Φ₂ : RawConstellation signature}

/-- **Different class partitions are separated** by a colour test of `LinearTests`:
with `x` and `y` in one class of `Φ₂` and not of `Φ₁`, colour `x`'s class in `Φ₁` alone. Every
class of `Φ₁` is then one colour, and `Φ₁` fails; the class of `x` and `y` in `Φ₂` has both, and
`Φ₂` passes (`orthogonal_colourTreeTest_iff_split`). -/
theorem exists_test_of_pairPart (hΘ : PlacedApart Θ) (h₁ : SignTested Θ Φ₁)
    (h₂ : SignTested Θ Φ₂) {x y : StableSite} (h₂xy : pairPart (erasePlain Φ₂) x y)
    (h₁xy : ¬ pairPart (erasePlain Φ₁) x y) :
    ∃ T, Universe (placedSites Θ) T ∧ ¬ Orthogonal (placedSites Θ) T Φ₁ ∧
      Orthogonal (placedSites Θ) T Φ₂ := by
  obtain ⟨hv₁, -⟩ := variableSide_of_signTested hΘ h₁
  obtain ⟨hv₂, -⟩ := variableSide_of_signTested hΘ h₂
  obtain ⟨W, hW⟩ := SitePartition.exists_dualWitFamily Θ
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded Θ
  obtain ⟨k₂, p, p', b, b', z₂, hx₂, hy₂⟩ := h₂xy
  obtain ⟨k, q, t, hk⟩ := hv₁.cover x (hv₂.side.rayRef_siteRay hx₂).2.1
  obtain ⟨z, rfl⟩ := hv₁.vars hk
  refine ⟨blank.disjointUnion (colourTree Θ W N (classColouring (erasePlain Φ₁) k z)),
    colourTreeTest_universe hΘ hW hN, ?_, ?_⟩
  · rw [orthogonal_colourTreeTest_iff_split hΘ hW hN h₁]
    exact not_split_classColouring hv₁ k z
  · rw [orthogonal_colourTreeTest_iff_split hΘ hW hN h₂]
    refine ⟨k₂, p, p', b, b', x, y, z₂, hx₂, hy₂, fun e => ?_⟩
    have cx : classColouring (erasePlain Φ₁) k z x = .left := classColouring_eq_left.mpr ⟨q, _, hk⟩
    obtain ⟨q', b'', hy₁⟩ := classColouring_eq_left.mp (e ▸ cx)
    exact h₁xy ⟨k, q, q', _, b'', z, hk, hy₁⟩

/-- **Two relations that differ differ at a pair.** -/
theorem exists_ne_of_rel_ne {R R' : StableSite → StableSite → Prop} (h : R ≠ R') :
    ∃ x y, (R' x y ∧ ¬ R x y) ∨ (R x y ∧ ¬ R' x y) := by
  refine Classical.byContradiction fun hn => h (funext fun x => funext fun y => propext ?_)
  constructor
  · intro hr
    exact Classical.byContradiction fun hr' => hn ⟨x, y, .inr ⟨hr, hr'⟩⟩
  · intro hr'
    exact Classical.byContradiction fun hr => hn ⟨x, y, .inl ⟨hr', hr⟩⟩

/-- **M2.9**: for a nonempty apart placement `Θ`, two sign-tested members of `Θ` are equal up to
`~E` exactly when every test in the universe of the leaves is orthogonal to both or to neither.
`(⇒)` is `orthogonal_erasedEquivalent_iff`. `(⇐)`: by Lemma 2.1 the members' erased forms,
G-nets, differ in their star partitions or in their class partitions; the first case has the test of
`exists_test_of_starPartition`, the second that of `exists_test_of_pairPart`. The hypothesis
`Θ ≠ []` follows from sign-testedness (`not_signTested_nil`); it is kept to state M2.9 as fixed. -/
theorem erasedEquivalent_iff_orthogonal (hΘ : PlacedApart Θ) (_hne : Θ ≠ [])
    (h₁ : SignTested Θ Φ₁) (h₂ : SignTested Θ Φ₂) :
    ErasedEquivalent Φ₁ Φ₂ ↔ ∀ T, Universe (placedSites Θ) T →
      (Orthogonal (placedSites Θ) T Φ₁ ↔ Orthogonal (placedSites Θ) T Φ₂) := by
  constructor
  · exact fun h T _ => orthogonal_erasedEquivalent_iff h _ T
  · intro hT
    refine Classical.byContradiction fun hE => ?_
    have hpc : ¬ (starPartition (erasePlain Φ₁) (placedSign Θ) =
        starPartition (erasePlain Φ₂) (placedSign Θ) ∧
          pairPart (erasePlain Φ₁) = pairPart (erasePlain Φ₂)) := fun hpc =>
      hE ((erasedEquivalent_erasePlain Φ₁).trans
        (((erasedEquivalent_iff_partitions (GNet.ofSignTested hΘ h₁)
          (GNet.ofSignTested hΘ h₂)).mpr hpc).trans (erasedEquivalent_erasePlain Φ₂).symm))
    by_cases hP : starPartition (erasePlain Φ₁) (placedSign Θ) =
        starPartition (erasePlain Φ₂) (placedSign Θ)
    · obtain ⟨x, y, H⟩ := exists_ne_of_rel_ne fun hC => hpc ⟨hP, hC⟩
      rcases H with ⟨h₂xy, h₁xy⟩ | ⟨h₁xy, h₂xy⟩
      · obtain ⟨T, hU, h₁T, h₂T⟩ := exists_test_of_pairPart hΘ h₁ h₂ h₂xy h₁xy
        exact h₁T ((hT T hU).mpr h₂T)
      · obtain ⟨T, hU, h₂T, h₁T⟩ := exists_test_of_pairPart hΘ h₂ h₁ h₁xy h₂xy
        exact h₂T ((hT T hU).mp h₁T)
    · obtain ⟨a, b, H⟩ := exists_ne_of_rel_ne hP
      rcases H with ⟨h₂ab, h₁ab⟩ | ⟨h₁ab, h₂ab⟩
      · obtain ⟨T, hU, h₁T, h₂T⟩ := exists_test_of_starPartition hΘ h₁ h₂ h₂ab h₁ab
        exact h₂T ((hT T hU).mp h₁T)
      · obtain ⟨T, hU, h₂T, h₁T⟩ := exists_test_of_starPartition hΘ h₂ h₁ h₁ab h₂ab
        exact h₁T ((hT T hU).mpr h₂T)

end M29

end TranscendentalSyntax.MLL.LocalisedStellar
