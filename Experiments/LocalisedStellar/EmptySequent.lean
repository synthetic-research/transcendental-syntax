import Experiments.LocalisedStellar.StarPartitions
import TranscendentalSyntax.CellNetPartitions

/-!
# The localised stellar model: the empty sequent

The interpretation of the empty sequent holds the constellation with one star and no ray, and not
the empty constellation, in the localised stellar model ((V0) in #58, C3). It is the conclusion of
the closure theorems of the frozen-cut package when the contexts are empty, and it bounds their
partition theorems, which ask for a nonempty placement. Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**What it proves.**
- *One star with no rays* (`emptyStar`). It has exactly one class, for every selection
  (`emptyStar_singleClass`), so it is not the empty constellation, which has none, even up to
  presentation (`not_emptyStar_presentationEquivalent_empty`). Beside the empty constellation a
  constellation keeps its count of classes (`empty_union_singleClass_iff`).
- *Membership* (`emptyStar_mem_sequent_nil`, `not_empty_mem_sequent_nil`). The one test of the empty
  sequent is the empty constellation, and a member makes exactly one class with it: the empty star
  is a member of `⟦⊢⟧ᵒ`, and the empty constellation is not.
  ```lean
  theorem emptyStar_mem_sequent_nil : sequent [] (emptyStar : RawConstellation signature)
  ```
- *What it bounds* (`sequent_nil_star_holds_no_site`, `not_orth_dualWitFamily_nil`). The one star of
  the empty star holds no site, and its star partition is orthogonal to no member of the empty
  placement's family. So the nonempty placement of `placed_holdsSite` and
  `placed_starPartition_orth` (`LocalisedStellar.SequentStarPartitions`) cannot be dropped.

**The proof.** A star with no ray has no link, so it is one class (the main library's
`RawConstellation.singleClass_iff_of_noLink`); the empty constellation has no class
(`not_class_empty`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: correct saturated classes of the library's ray-injective execution, counted.
- Item 4 [H3, H4] and item 5 [H3]: the universe and orthogonality.
- Item 9: the n-ary interpretation of sequents, at the empty placement.
Items 2, 3, 6–8 and 10 are not used. No most general unifiers (`hMGU`) are used.

**Changes from the research proofs.** The statements are those of the probes, under the same names.
The probe's `empty_noClass` is the main library's `not_class_empty`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed.

**Not here.** The probe's executions of closed components, which give the empty star
(`closedPair_execution` and the facts beside it), are not promoted. Statements of the research
probes `Probe/EmptyStar.lean` (its one star with no rays), `Probe/SequentHoldsSite.lean` (its empty
sequent) and `Probe/SequentStarPartition.lean` (its `not_orth_dualWitFamily_nil`), of branch
`research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Orth DualWitFamily)

/-! ## One star with no rays, against no star -/

section EmptyStar

variable {σ : Signature}

/-- **The star with no rays.** -/
abbrev noRays : RawStar σ := ⟨0, Fin.elim0⟩

/-- **The constellation with one star and no ray.** -/
abbrev emptyStar : RawConstellation σ := RawConstellation.ofList [noRays]

theorem emptyStar_rayRef {k p : Nat} : (emptyStar : RawConstellation σ).rayRef k p = none := by
  unfold RawConstellation.rayRef
  rcases k with _ | k
  · rfl
  · rfl

theorem emptyStar_supportBelow : (emptyStar : RawConstellation σ).SupportBelow 1 := fun n hn => by
  have := RawConstellation.ofList_isSome_iff.mp hn
  simp at this
  omega

/-- **One star with no rays has exactly one class**, for every selection. -/
theorem emptyStar_singleClass (B : Bool → Nat → Prop) :
    (emptyStar : RawConstellation σ).SingleClass B := by
  refine (RawConstellation.singleClass_iff_of_noLink (fun a b x y hx _ => ?_)
    emptyStar_supportBelow).mpr ⟨⟨⟨0, rfl⟩⟩, fun o o' => ?_⟩
  · rw [emptyStar_rayRef] at hx
    cases hx
  · have h := RawConstellation.ofList_isSome_iff.mp o.property
    have h' := RawConstellation.ofList_isSome_iff.mp o'.property
    simp only [List.length_singleton, Nat.lt_one_iff] at h h'
    rw [h, h']

/-- **So one star with no rays is not the empty constellation, even up to presentation**: the empty
constellation has no class (the main library's `not_class_empty`). -/
theorem not_emptyStar_presentationEquivalent_empty :
    ¬ (emptyStar : RawConstellation σ).PresentationEquivalent (emptyConstellation σ) := by
  rintro ⟨e⟩
  exact not_class_empty (fun _ _ => True)
    ((emptyStar_singleClass (fun _ _ => True)).of_presentationEquiv e).choose

/-- **The empty constellation adds no class**: `∅ ⊎ Ψ` has exactly one class exactly when `Ψ` has
one. -/
theorem empty_union_singleClass_iff (Ψ : RawConstellation σ) (B : Bool → Nat → Prop) :
    ((emptyConstellation σ).disjointUnion Ψ).SingleClass B ↔ Ψ.SingleClass B :=
  ⟨fun h => h.of_presentationEquiv (RawConstellation.disjointUnion_empty_left Ψ),
    fun h => h.of_presentationEquiv (RawConstellation.disjointUnion_empty_left Ψ).symm⟩

end EmptyStar

/-! ## The members of the empty sequent -/

section Empty

/-- **The empty sequent holds the empty star**: one star with no ray. -/
theorem emptyStar_mem_sequent_nil : sequent [] (emptyStar : RawConstellation signature) := by
  have hU : Universe (placedSites (rootPlacement [] 0)) (emptyStar : RawConstellation signature) :=
    ⟨RawConstellation.linearConstellations_of_noLink
      (fun a b x y hx _ => by rw [emptyStar_rayRef] at hx; cases hx) emptyStar_supportBelow,
     fun k p x hx => by rw [emptyStar_rayRef] at hx; cases hx⟩
  refine ⟨hU, fun T hT => ?_⟩
  change T = emptyConstellation signature at hT
  subst hT
  exact ⟨hU.of_equiv (fun _ h => h) (RawConstellation.disjointUnion_empty_left _).symm,
    (empty_union_singleClass_iff _ _).mpr (emptyStar_singleClass _)⟩

/-- **The empty sequent does not hold the empty constellation**: `∅ ⊎ ∅` has no class. -/
theorem not_empty_mem_sequent_nil : ¬ sequent [] (emptyConstellation signature) := fun h =>
  not_class_empty _ ((empty_union_singleClass_iff _ _).mp (h.2 _ rfl).2).choose

/-- **A member of the empty sequent with a star that holds no site**: the empty star is a member,
and its one star holds no site. -/
theorem sequent_nil_star_holds_no_site :
    sequent [] (emptyStar : RawConstellation signature) ∧
      ((emptyStar : RawConstellation signature) 0).isSome ∧
      ∀ ℓ, ¬ HoldsSite (emptyStar : RawConstellation signature) (placedSign (rootPlacement [] 0))
        0 ℓ :=
  ⟨emptyStar_mem_sequent_nil, rfl, fun _ ⟨_, _, h⟩ => by rw [emptyStar_rayRef] at h; cases h⟩

/-- **So the star partitions of the members of the empty sequent need not be orthogonal to its
family**: the empty star's is orthogonal to no member of the empty placement's family, for any `N`.
-/
theorem not_orth_dualWitFamily_nil (N : Nat) :
    ¬ Orth N (DualWitFamily (rootPlacement [] 0))
      (starPartition (emptyStar : RawConstellation signature) (placedSign (rootPlacement [] 0))) :=
  fun ho => by
    obtain ⟨x, hx⟩ := (ho SitePartition.empty rfl).nonempty
    rcases hx with hx | ⟨_, ⟨_, _, h⟩, -⟩
    · exact hx
    · rw [emptyStar_rayRef] at h
      cases h

end Empty

end TranscendentalSyntax.MLL.LocalisedStellar
