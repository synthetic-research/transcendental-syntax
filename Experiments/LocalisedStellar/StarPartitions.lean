import Experiments.LocalisedStellar.FormulaInterfaces

/-!
# The localised stellar model: star partitions

The star partitions of the soundness proof of the localised stellar model ((V0) in #58, C3): the
partition of a constellation's sites by the stars that hold its rays of given signs, and the
site-matched unions, whose dependency graph is the bipartite incidence multigraph of two star
partitions. Through them, the star partition of every test of a formula is orthogonal to every
witness partition of the formula, in the sense of the main library's `PartitionOrthogonality`.
Like the rest of the model, this is an experimental alternative in the blueprint's sense (role X),
not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it provides to the soundness proof.**
- Star partitions. The star `k` of `Φ` holds the site `ℓ` for the signs `s` when it has a ray of
  sign `s ℓ` at `ℓ` (`HoldsSite`), and two sites lie in one block of the star partition
  `starPartition Φ s` when one star holds both. With at most one ray of each sign at each site
  (`AtMostOneRayPerSite`) it is a partition (`isPart_starPartition`); its domain lies in the
  location (`Located.mem_of_starPartition`), and it depends on the signs only there
  (`starPartition_congr`). The star partition of a union is the union of the star partitions
  (`starPartition_disjointUnion`), that of `[cℓ(X)]` is the one block `{ℓ}`
  (`starPartition_oneRay`), and that of a joined union fuses the blocks of two sites held by the
  joined stars, which are then both present (`starPartition_joinedUnion`).
- Site-matched unions (`SiteMatched A B sA sB N`): `A` and `B` with at most one ray of the given
  signs at each site, the links of `A ⊎ B` exactly the pairs of `A`'s ray and `B`'s ray at one
  site, every such pair dual, and the sites' keys below `N`. Their dependency graph is the
  bipartite incidence multigraph `G(P_A, P_B)` of their star partitions, both ways: acyclicity
  (`SiteMatched.dependencyAcyclic`, `SiteMatched.forest`, along the library's
  `SitePartition.acyclic_map`) and connectivity (`SiteMatched.linkReach`, when every star holds a
  site, and `SiteMatched.connected`).
- Witness partitions realised. Every witness partition of `C` (`SitePartition.Wit`) is the star
  partition of a generic twin that is itself a witness of `C`'s interface (`FormulaWitness`), for
  every sign map with the leaf signs (`exists_formulaWitness_starPartition`). At a `⅋`, the fusion
  of two partitions realised by two interfaces is realised by the join of two witnesses
  (`exists_parWitness_starPartition`).
- Tests. A generic side and a test side make a site-matched union (`GenericSide.siteMatched`). So
  every star of a test of `C` holds a ray of the test sign (`tests_holdsSite`), and the star
  partition of a test of `C`, for the test signs, lies in `W(C)^⊥` (`tests_starPartition_orth`):
  the test makes a tree with each generic twin (`GenericSide.frame_tree`, through
  `Interface.test_facts`), and the tree goes up to the partitions. That is so for the tests of every
  interface and every family of partitions that its generic witnesses realise
  (`Interface.tests_starPartition_orth`).

**What it provides to the members of sequents** (`LocalisedStellar.SequentMembers`,
`LocalisedStellar.SignedSides`).
- Weakly site-matched unions (`WeakSiteMatched A B sA sB N`): as site-matched ones, without the
  duality of the pairs, so that `A`'s ray and `B`'s ray at one site need not be linked; every
  site-matched union is one (`SiteMatched.weak`). That every link is such a pair is enough for
  acyclicity to come down from the partitions (`WeakSiteMatched.dependencyAcyclic`, of which
  `SiteMatched.dependencyAcyclic` is an instance). Connectivity needs the duality: a pair whose
  payloads do not unify is an edge of the multigraph with no link behind it.
- The links of two test sides (`designated_links`). Let `A` be a test side for the signs `!σ` and
  `B` one for `σ`, at the same sites, and let a ray of `A` of sign `!σ ℓ` and one of `B` of sign
  `σ ℓ` never be at one site. Then every link of `A ⊎ B` is at a *designated pair*: `A`'s ray of
  sign `σ ℓ` and `B`'s ray of sign `!σ ℓ` at one site. The other rays of the two sides are in no
  link.

**The key bound.** The main library's incidence constellation puts the ray of a site `ℓ` at the
position `ℓ.key`, below a bound `N`. The statements that use it keep `ℓ.key < N` explicit:
`SiteMatched` and `WeakSiteMatched` ask it of the sites of both sides (their fields `keyA` and
`keyB`), and `Interface.tests_starPartition_orth` and `tests_starPartition_orth` ask `N` to bound
the keys of the sites (`SitePartition.keys_bounded` gives one for every formula). It cannot be
dropped: below the keys a ray has no position and its link is lost, so that `{a, b}` against itself,
two blocks joined by two links, passes for a tree
(`PartitionOrthogonalityExamples.double_tree_below_keys`, in `Calibration`, which the model's
modules do not import).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the dependency graph of the library's ray-injective execution: acyclicity
  (`DependencyAcyclic`), carried along a relabelling of references by `SitePartition.acyclic_map`,
  and reachability (`RawConstellation.LinkReach`).
- Item 2 [H4]: site rays and their links, through the frames of `LocalisedStellar.TestFrames`.
- Item 4 [H3, H4] and item 5 [H3]: the universe and orthogonality, through `Interface.test_facts`:
  a test orthogonal to a generic member makes a tree with it.
- Items 6–8 [H1, H2]: relative negation, the basis and the interpretation of every formula, in the
  tests `neg (formulaSites C w) (interp C w)` and the interfaces of
  `LocalisedStellar.FormulaInterfaces`; relocation is not used.
Items 3, 9 and 10 (the selection, the sequents and the vehicles) are not used here.

**Changes from the research proofs.** The statements are those of the probe, under new names, with
one structure's fields renamed: `SiteMatched.uniqueA` and `SiteMatched.uniqueB` are the probe's
`uA` and `uB`. Three statements mention definitions that changed form earlier in the promotion,
whose renaming of variables is the library's structural `Term.rename`, not the probe's `ren`
(`LocalisedStellar.Interface`): the join, in `holdsSite_joinedUnion` and
`starPartition_joinedUnion`, and the witness family, in `exists_formulaWitness_starPartition`. The
probe's `fuse` and `WitF` agree with `joinedUnion` and `FormulaWitness` (`Term.rename_eq_subst`),
so these change form, not content. The other changes are in proofs only:
- the probe's lemmas on the rays and stars of a union give way to the library's
  (`RawConstellation.rayRef_disjointUnion`, `RawConstellation.disjointUnion_even` and
  `disjointUnion_odd`, `ProofStructure.rayRef_even`, `rayRef_odd`,
  `RawConstellation.isSome_of_rayRef`);
- the probe's partition module is the main library's `SitePartition` (#364), under its names
  (`incidence`, `blockIndex`, `incidence_dual_lt`, `formulaSites_nonempty`).

`WeakSiteMatched`, `WeakSiteMatched.side_of_dual`, `WeakSiteMatched.dependencyAcyclic` and
`designated_links` come from a later probe, `Probe/WeakSiteMatched.lean`, under the same names;
`SiteMatched.weak` is its `weakSiteMatched_of_siteMatched`. There the acyclicity of weakly
site-matched unions is a copy of the proof of `SiteMatched.dependencyAcyclic`. Here that proof is
the weak form's, and `SiteMatched.side_of_dual` and `SiteMatched.dependencyAcyclic` are its
instances.

`Interface.tests_starPartition_orth` (the probe's `interface_tests_starPartition_orth`) and
`exists_parWitness_starPartition` are the general forms, for the bracketings of
`LocalisedStellar.IteratedPars`, of the proofs of `tests_starPartition_orth` and of the `⅋` case of
`exists_formulaWitness_starPartition`, which are their instances. The first is from
`Probe/RelocParTransfer.lean` (branch `research/c3-v0-formula-associativity`), the second is new.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. Orthogonality of partitions is
`PartitionOrthogonality`'s, on partial partitions. The star partitions of the tests of `C` lie in
`W(C)^⊥`; the converse, that every partition there is a test's, is not claimed.

**Not here.** Soundness itself (`LocalisedStellar.Soundness`), which uses these on the tests of a
sequent; the members' side of the partition argument (`member_facts`) and the tree of a
member–test union (`member_test_tree`, the probe's `tree_glue`), which are in
`LocalisedStellar.TestNormalForms`; and the partition route to identity (`jointlySolved_all`,
`identity_osequent_all`), which stays on the research branch. The members' side at placements is in
`LocalisedStellar.SequentMembers` and `LocalisedStellar.SequentStarPartitions`. Statements of the
research probes `Probe/V0Partitions.lean` (its sections A–D; branch `research/c3-v0-completeness`,
unchanged) and `Probe/WeakSiteMatched.lean` (branch `research/c3-v0-formula-associativity`,
unchanged), under the names here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart Tree Forest Connected BlockPath Dom Orth Wit incidence blockIndex
  canon canon_spec siteOf siteOf_key incidence_left incidence_right incidence_dual_lt
  dual_site_stable acyclic_map blockIndex_eq)

/-! ## The star partition of a constellation -/

section Blocks

/-- **The star `k` of `Φ` holds the ray of sign `s ℓ` at `ℓ`.** -/
def HoldsSite (Φ : RawConstellation signature) (s : StableSite → Bool) (k : Nat)
    (ℓ : StableSite) : Prop :=
  ∃ p t, Φ.rayRef k p = some (siteRay (s ℓ) ℓ t)

theorem holds_isSome {Ψ : RawConstellation signature} {s : StableSite → Bool} {k : Nat}
    {ℓ : StableSite} (h : HoldsSite Ψ s k ℓ) : (Ψ k).isSome :=
  let ⟨_, _, hp⟩ := h
  RawConstellation.isSome_of_rayRef hp

/-- **The star partition of `Φ` for the signs `s`**: two sites in one block when one star holds
the rays of sign `s` at both. -/
def starPartition (Φ : RawConstellation signature) (s : StableSite → Bool) : Part :=
  fun x y => ∃ k, HoldsSite Φ s k x ∧ HoldsSite Φ s k y

/-- **At most one ray of sign `s ℓ` at each site `ℓ`.** -/
structure AtMostOneRayPerSite (Φ : RawConstellation signature) (s : StableSite → Bool) :
    Prop where
  eq : ∀ {ℓ : StableSite} {k p k' p' : Nat} {t t' : Term signature},
    Φ.rayRef k p = some (siteRay (s ℓ) ℓ t) → Φ.rayRef k' p' = some (siteRay (s ℓ) ℓ t') →
      (k, p) = (k', p')

variable {Φ : RawConstellation signature} {s s' : StableSite → Bool}

theorem AtMostOneRayPerSite.star_eq (hu : AtMostOneRayPerSite Φ s) {k k' : Nat} {ℓ : StableSite}
    (h : HoldsSite Φ s k ℓ) (h' : HoldsSite Φ s k' ℓ) : k = k' := by
  obtain ⟨p, t, h⟩ := h
  obtain ⟨p', t', h'⟩ := h'
  exact congrArg Prod.fst (hu.eq h h')

theorem isPart_starPartition (hu : AtMostOneRayPerSite Φ s) : IsPart (starPartition Φ s) :=
  ⟨fun ⟨k, h, h'⟩ => ⟨k, h', h⟩, fun ⟨k, h₁, h₂⟩ ⟨_, h₂', h₃⟩ =>
    ⟨k, h₁, by rw [hu.star_eq h₂ h₂']; exact h₃⟩⟩

theorem starPartition_self {k : Nat} {ℓ : StableSite} (h : HoldsSite Φ s k ℓ) :
    starPartition Φ s ℓ ℓ :=
  ⟨k, h, h⟩

/-- **The domain of a located constellation's star partition lies in its location.** -/
theorem Located.mem_of_starPartition {S : StableSite → Prop} (hl : Located S Φ) {ℓ : StableSite}
    (h : starPartition Φ s ℓ ℓ) : S ℓ := by
  obtain ⟨_, ⟨_, _, h⟩, -⟩ := h
  exact (hl.rayRef_siteRay h).2

/-- **Signs that agree at the sites of `Φ` give the same partition.** -/
theorem starPartition_congr {S : StableSite → Prop} (hl : Located S Φ)
    (h : ∀ ℓ, S ℓ → s ℓ = s' ℓ) : starPartition Φ s = starPartition Φ s' := by
  have hh : ∀ k ℓ, HoldsSite Φ s k ℓ ↔ HoldsSite Φ s' k ℓ := fun k ℓ => by
    constructor
    · rintro ⟨p, t, e⟩
      have := h ℓ (hl.rayRef_siteRay e).2
      exact ⟨p, t, by rw [← this]; exact e⟩
    · rintro ⟨p, t, e⟩
      have := h ℓ (hl.rayRef_siteRay e).2
      exact ⟨p, t, by rw [this]; exact e⟩
  funext x y
  exact propext ⟨fun ⟨k, a, b⟩ => ⟨k, (hh k x).mp a, (hh k y).mp b⟩,
    fun ⟨k, a, b⟩ => ⟨k, (hh k x).mpr a, (hh k y).mpr b⟩⟩

/-- **A site held by the star `k`**, if there is one. -/
noncomputable def heldSite (Φ : RawConstellation signature) (s : StableSite → Bool) (k : Nat) :
    StableSite :=
  Classical.epsilon (HoldsSite Φ s k)

theorem holdsSite_heldSite {k : Nat} {ℓ : StableSite} (h : HoldsSite Φ s k ℓ) :
    HoldsSite Φ s k (heldSite Φ s k) :=
  Classical.epsilon_spec ⟨ℓ, h⟩

theorem blockIndex_heldSite (hu : AtMostOneRayPerSite Φ s) {k : Nat} {ℓ : StableSite}
    (h : HoldsSite Φ s k ℓ) :
    blockIndex (starPartition Φ s) (heldSite Φ s k) = blockIndex (starPartition Φ s) ℓ :=
  blockIndex_eq (isPart_starPartition hu) ⟨k, holdsSite_heldSite h, h⟩

/-- **The site of the ray at `(n, p)`.** -/
noncomputable def siteAt (Φ : RawConstellation signature) (n p : Nat) : StableSite :=
  Classical.epsilon fun ℓ => ∃ b t, Φ.rayRef n p = some (siteRay b ℓ t)

theorem siteAt_eq {n p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature}
    (h : Φ.rayRef n p = some (siteRay b ℓ t)) : siteAt Φ n p = ℓ := by
  obtain ⟨b', t', h'⟩ := Classical.epsilon_spec
    (p := fun ℓ => ∃ b t, Φ.rayRef n p = some (siteRay b ℓ t)) ⟨ℓ, b, t, h⟩
  exact (siteRay_inj (Option.some.inj (h'.symm.trans h))).2.1

/-- **The reference of the ray of sign `s ℓ` at `ℓ`.** -/
noncomputable def siteRef (Φ : RawConstellation signature) (s : StableSite → Bool)
    (ℓ : StableSite) : Nat × Nat :=
  Classical.epsilon fun a => ∃ t, Φ.rayRef a.1 a.2 = some (siteRay (s ℓ) ℓ t)

theorem siteRef_eq (hu : AtMostOneRayPerSite Φ s) {k p : Nat} {ℓ : StableSite}
    {t : Term signature} (h : Φ.rayRef k p = some (siteRay (s ℓ) ℓ t)) :
    siteRef Φ s ℓ = (k, p) := by
  obtain ⟨t', h'⟩ := Classical.epsilon_spec
    (p := fun a : Nat × Nat => ∃ t, Φ.rayRef a.1 a.2 = some (siteRay (s ℓ) ℓ t)) ⟨(k, p), t, h⟩
  exact hu.eq h' h

end Blocks

/-! ## Site-matched unions: their links are the incidence multigraph of their star partitions -/

section Matched

/-- **A site-matched union `A ⊎ B`**: `A` has at most one ray of sign `sA ℓ` at each site, `B` one
of sign `sB ℓ`; the links are exactly such pairs at one site, and their keys are below `N`. -/
structure SiteMatched (A B : RawConstellation signature) (sA sB : StableSite → Bool) (N : Nat) :
    Prop where
  uniqueA : AtMostOneRayPerSite A sA
  uniqueB : AtMostOneRayPerSite B sB
  links : ∀ {a b : Nat × Nat}, (A.disjointUnion B).LinkedRefs selectStable a b →
    ∃ ℓ k p k' p' t t', A.rayRef k p = some (siteRay (sA ℓ) ℓ t) ∧
      B.rayRef k' p' = some (siteRay (sB ℓ) ℓ t') ∧
        ((a = (2 * k, p) ∧ b = (2 * k' + 1, p')) ∨ (a = (2 * k' + 1, p') ∧ b = (2 * k, p)))
  dual : ∀ {ℓ : StableSite} {k p k' p' : Nat} {t t' : Term signature},
    A.rayRef k p = some (siteRay (sA ℓ) ℓ t) → B.rayRef k' p' = some (siteRay (sB ℓ) ℓ t') →
      Dual selectStable (siteRay (sA ℓ) ℓ t) (siteRay (sB ℓ) ℓ t')
  keyA : ∀ {k : Nat} {ℓ : StableSite}, HoldsSite A sA k ℓ → ℓ.key < N
  keyB : ∀ {k : Nat} {ℓ : StableSite}, HoldsSite B sB k ℓ → ℓ.key < N

/-- **A weakly site-matched union `A ⊎ B`**: `A` has at most one ray of sign `sA ℓ` at each site,
`B` one of sign `sB ℓ`; every link is such a pair at one site, and their keys are below `N`.
`SiteMatched` without its field `dual`: a pair at one site need not be a link. -/
structure WeakSiteMatched (A B : RawConstellation signature) (sA sB : StableSite → Bool)
    (N : Nat) : Prop where
  uniqueA : AtMostOneRayPerSite A sA
  uniqueB : AtMostOneRayPerSite B sB
  links : ∀ {a b : Nat × Nat}, (A.disjointUnion B).LinkedRefs selectStable a b →
    ∃ ℓ k p k' p' t t', A.rayRef k p = some (siteRay (sA ℓ) ℓ t) ∧
      B.rayRef k' p' = some (siteRay (sB ℓ) ℓ t') ∧
        ((a = (2 * k, p) ∧ b = (2 * k' + 1, p')) ∨ (a = (2 * k' + 1, p') ∧ b = (2 * k, p)))
  keyA : ∀ {k : Nat} {ℓ : StableSite}, HoldsSite A sA k ℓ → ℓ.key < N
  keyB : ∀ {k : Nat} {ℓ : StableSite}, HoldsSite B sB k ℓ → ℓ.key < N

variable {A B : RawConstellation signature} {sA sB : StableSite → Bool} {N : Nat}

/-- **A site-matched union is weakly site-matched.** -/
theorem SiteMatched.weak (H : SiteMatched A B sA sB N) : WeakSiteMatched A B sA sB N :=
  ⟨H.uniqueA, H.uniqueB, H.links, H.keyA, H.keyB⟩

/-- **A ray of `A ⊎ B` with a partner** is a ray of `A` of sign `sA ℓ`, or of `B` of sign `sB ℓ`. -/
theorem WeakSiteMatched.side_of_dual (H : WeakSiteMatched A B sA sB N) {a a₀ : Nat × Nat}
    {v v₀ : Term signature} (ha : (A.disjointUnion B).rayRef a.1 a.2 = some v)
    (ha₀ : (A.disjointUnion B).rayRef a₀.1 a₀.2 = some v₀) (hd : Dual selectStable v v₀) :
    ∃ ℓ, (∃ k p t, A.rayRef k p = some (siteRay (sA ℓ) ℓ t) ∧ a = (2 * k, p)) ∨
      (∃ k p t, B.rayRef k p = some (siteRay (sB ℓ) ℓ t) ∧ a = (2 * k + 1, p)) := by
  obtain ⟨ℓ, k, p, k', p', t, t', hA, hB, H'⟩ := H.links ⟨v, v₀, ha, ha₀, hd⟩
  rcases H' with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨ℓ, .inl ⟨k, p, t, hA, rfl⟩⟩
  · exact ⟨ℓ, .inr ⟨k', p', t', hB, rfl⟩⟩

/-- **Acyclicity comes down from the partitions, without duality**: if `G(P_A, P_B)` is a forest,
so is a weakly site-matched `A ⊎ B`. -/
theorem WeakSiteMatched.dependencyAcyclic (H : WeakSiteMatched A B sA sB N)
    (hf : Forest N (starPartition A sA) (starPartition B sB)) :
    DependencyAcyclic (A.disjointUnion B) selectStable := by
  let f : Nat × Nat → Nat × Nat := fun a =>
    (if a.1 % 2 = 0 then 2 * blockIndex (starPartition A sA) (heldSite A sA (a.1 / 2))
      else 2 * blockIndex (starPartition B sB) (heldSite B sB (a.1 / 2)) + 1,
      (siteAt (A.disjointUnion B) a.1 a.2).key)
  have fA : ∀ {ℓ k p t}, A.rayRef k p = some (siteRay (sA ℓ) ℓ t) →
      f (2 * k, p) = (2 * blockIndex (starPartition A sA) ℓ, ℓ.key) := fun {ℓ k p t} h => by
    have hΦ : (A.disjointUnion B).rayRef (2 * k) p = some (siteRay (sA ℓ) ℓ t) :=
      ProofStructure.rayRef_even h
    simp only [f, show 2 * k % 2 = 0 by omega, ↓reduceIte, show 2 * k / 2 = k by omega,
      siteAt_eq hΦ, blockIndex_heldSite H.uniqueA ⟨p, t, h⟩]
  have fB : ∀ {ℓ k p t}, B.rayRef k p = some (siteRay (sB ℓ) ℓ t) →
      f (2 * k + 1, p) = (2 * blockIndex (starPartition B sB) ℓ + 1, ℓ.key) :=
    fun {ℓ k p t} h => by
      have hΦ : (A.disjointUnion B).rayRef (2 * k + 1) p = some (siteRay (sB ℓ) ℓ t) :=
        rayRef_odd h
      simp only [f, show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show (2 * k + 1) / 2 = k by omega, siteAt_eq hΦ, blockIndex_heldSite H.uniqueB ⟨p, t, h⟩]
  refine acyclic_map (R' := incidence N (starPartition A sA) (starPartition B sB)) f ?_ ?_ ?_ hf
  · intro a b v w ha hb hd
    obtain ⟨ℓ, k, p, k', p', t, t', hA, hB, H'⟩ := H.links ⟨v, w, ha, hb, hd⟩
    have hlA : starPartition A sA ℓ ℓ := starPartition_self ⟨p, t, hA⟩
    have hlB : starPartition B sB ℓ ℓ := starPartition_self ⟨p', t', hB⟩
    have hN := H.keyA ⟨p, t, hA⟩
    rcases H' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [fA hA, fB hB]
      exact ⟨_, _, incidence_left hlA hN, incidence_right hlB hN, dual_site_stable ℓ⟩
    · rw [fB hB, fA hA]
      exact ⟨_, _, incidence_right hlB hN, incidence_left hlA hN, (dual_site_stable ℓ).symm⟩
  · intro a b h
    simp only [f, h]
  · intro a b a₀ b₀ v w v₀ w₀ ha hb ha₀ hb₀ hd hd' e
    obtain ⟨ℓ, ⟨k, p, t, hA, rfl⟩ | ⟨k, p, t, hB, rfl⟩⟩ := H.side_of_dual ha ha₀ hd <;>
      obtain ⟨ℓ', ⟨k', p', t', hA', rfl⟩ | ⟨k', p', t', hB', rfl⟩⟩ := H.side_of_dual hb hb₀ hd'
    · rw [fA hA, fA hA'] at e
      obtain rfl : ℓ = ℓ' := StableSite.key_injective (congrArg Prod.snd e)
      have := H.uniqueA.eq hA hA'
      simp only [Prod.mk.injEq] at this ⊢
      omega
    · rw [fA hA, fB hB'] at e
      have := congrArg Prod.fst e
      simp only at this
      omega
    · rw [fB hB, fA hA'] at e
      have := congrArg Prod.fst e
      simp only at this
      omega
    · rw [fB hB, fB hB'] at e
      obtain rfl : ℓ = ℓ' := StableSite.key_injective (congrArg Prod.snd e)
      have := H.uniqueB.eq hB hB'
      simp only [Prod.mk.injEq] at this ⊢
      omega

/-- **A ray of `A ⊎ B` with a partner** is a ray of `A` of sign `sA ℓ`, or of `B` of sign `sB ℓ`. -/
theorem SiteMatched.side_of_dual (H : SiteMatched A B sA sB N) {a a₀ : Nat × Nat}
    {v v₀ : Term signature} (ha : (A.disjointUnion B).rayRef a.1 a.2 = some v)
    (ha₀ : (A.disjointUnion B).rayRef a₀.1 a₀.2 = some v₀) (hd : Dual selectStable v v₀) :
    ∃ ℓ, (∃ k p t, A.rayRef k p = some (siteRay (sA ℓ) ℓ t) ∧ a = (2 * k, p)) ∨
      (∃ k p t, B.rayRef k p = some (siteRay (sB ℓ) ℓ t) ∧ a = (2 * k + 1, p)) :=
  H.weak.side_of_dual ha ha₀ hd

/-- **Acyclicity comes down from the partitions**: if `G(P_A, P_B)` is a forest, so is `A ⊎ B`. -/
theorem SiteMatched.dependencyAcyclic (H : SiteMatched A B sA sB N)
    (hf : Forest N (starPartition A sA) (starPartition B sB)) :
    DependencyAcyclic (A.disjointUnion B) selectStable :=
  H.weak.dependencyAcyclic hf

/-- **Acyclicity goes up to the partitions**: if `A ⊎ B` is acyclic, `G(P_A, P_B)` is a forest. -/
theorem SiteMatched.forest (H : SiteMatched A B sA sB N)
    (hac : DependencyAcyclic (A.disjointUnion B) selectStable) :
    Forest N (starPartition A sA) (starPartition B sB) := by
  let g : Nat × Nat → Nat × Nat := fun a =>
    if a.1 % 2 = 0 then (2 * (siteRef A sA (siteOf (a.1 / 2))).1, (siteRef A sA (siteOf a.2)).2)
    else (2 * (siteRef B sB (siteOf (a.1 / 2))).1 + 1, (siteRef B sB (siteOf a.2)).2)
  -- the canonical member of a block is held by the same star
  have canA : ∀ {ℓ k p t}, A.rayRef k p = some (siteRay (sA ℓ) ℓ t) →
      (siteRef A sA (canon (starPartition A sA) ℓ)).1 = k := fun {ℓ k p t} h => by
    obtain ⟨k₀, ⟨p₀, t₀, h₀⟩, h₁⟩ := canon_spec (starPartition_self (s := sA) ⟨p, t, h⟩)
    rw [siteRef_eq H.uniqueA h₀]
    exact H.uniqueA.star_eq h₁ ⟨p, t, h⟩
  have canB : ∀ {ℓ k p t}, B.rayRef k p = some (siteRay (sB ℓ) ℓ t) →
      (siteRef B sB (canon (starPartition B sB) ℓ)).1 = k := fun {ℓ k p t} h => by
    obtain ⟨k₀, ⟨p₀, t₀, h₀⟩, h₁⟩ := canon_spec (starPartition_self (s := sB) ⟨p, t, h⟩)
    rw [siteRef_eq H.uniqueB h₀]
    exact H.uniqueB.star_eq h₁ ⟨p, t, h⟩
  have gA : ∀ {ℓ k p t}, A.rayRef k p = some (siteRay (sA ℓ) ℓ t) →
      g (2 * blockIndex (starPartition A sA) ℓ, ℓ.key) = (2 * k, p) := fun {ℓ k p t} h => by
    have e₁ : 2 * blockIndex (starPartition A sA) ℓ % 2 = 0 := by omega
    have e₂ : 2 * blockIndex (starPartition A sA) ℓ / 2 = blockIndex (starPartition A sA) ℓ := by
      omega
    simp only [g, e₁, ↓reduceIte, e₂]
    rw [show siteOf (blockIndex (starPartition A sA) ℓ) = canon (starPartition A sA) ℓ from
      siteOf_key _, canA h, siteOf_key, siteRef_eq H.uniqueA h]
  have gB : ∀ {ℓ k p t}, B.rayRef k p = some (siteRay (sB ℓ) ℓ t) →
      g (2 * blockIndex (starPartition B sB) ℓ + 1, ℓ.key) = (2 * k + 1, p) :=
    fun {ℓ k p t} h => by
      have e₁ : (2 * blockIndex (starPartition B sB) ℓ + 1) % 2 ≠ 0 := by omega
      have e₂ : (2 * blockIndex (starPartition B sB) ℓ + 1) / 2 =
          blockIndex (starPartition B sB) ℓ := by omega
      simp only [g, e₁, ↓reduceIte, e₂]
      rw [show siteOf (blockIndex (starPartition B sB) ℓ) = canon (starPartition B sB) ℓ from
        siteOf_key _, canB h, siteOf_key, siteRef_eq H.uniqueB h]
  refine acyclic_map (R' := A.disjointUnion B) g ?_ ?_ ?_ hac
  · intro a b v w ha hb hd
    obtain ⟨ℓ, ⟨k₁, ⟨p₁, t₁, hA⟩, -⟩, ⟨k₂, ⟨p₂, t₂, hB⟩, -⟩, -, H'⟩ := incidence_dual_lt ha hb hd
    have hd' := H.dual hA hB
    rcases H' with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
    · rw [gA hA, gB hB]
      exact ⟨_, _, ProofStructure.rayRef_even hA, rayRef_odd hB, hd'⟩
    · rw [gB hB, gA hA]
      exact ⟨_, _, rayRef_odd hB, ProofStructure.rayRef_even hA, hd'.symm⟩
  · intro a b h
    simp only [g, h]
    split <;> rfl
  · intro a b a₀ b₀ v w v₀ w₀ ha hb ha₀ hb₀ hd hd' e
    obtain ⟨ℓ, ⟨k₁, ⟨p₁, t₁, hA₁⟩, -⟩, ⟨k₂, ⟨p₂, t₂, hB₁⟩, -⟩, -, H₁⟩ :=
      incidence_dual_lt ha ha₀ hd
    obtain ⟨ℓ', ⟨k₃, ⟨p₃, t₃, hA₂⟩, -⟩, ⟨k₄, ⟨p₄, t₄, hB₂⟩, -⟩, -, H₂⟩ :=
      incidence_dual_lt hb hb₀ hd'
    rcases H₁ with ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, -⟩ <;>
      rcases H₂ with ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, -⟩
    · rw [gA hA₁, gA hA₂] at e
      simp only [Prod.mk.injEq] at e
      obtain ⟨e₁, rfl⟩ := e
      obtain rfl : k₁ = k₃ := by omega
      rw [hA₁] at hA₂
      obtain ⟨-, rfl, -⟩ := siteRay_inj (Option.some.inj hA₂)
      rfl
    · rw [gA hA₁, gB hB₂] at e
      have := congrArg Prod.fst e
      simp only at this
      omega
    · rw [gB hB₁, gA hA₂] at e
      have := congrArg Prod.fst e
      simp only at this
      omega
    · rw [gB hB₁, gB hB₂] at e
      simp only [Prod.mk.injEq] at e
      obtain ⟨e₁, rfl⟩ := e
      obtain rfl : k₂ = k₄ := by omega
      rw [hB₁] at hB₂
      obtain ⟨-, rfl, -⟩ := siteRay_inj (Option.some.inj hB₂)
      rfl

/-- **The star `o` of `A ⊎ B` holds `ℓ`**, on its side. -/
def UnionHoldsSite (A B : RawConstellation signature) (sA sB : StableSite → Bool) (o : Nat)
    (ℓ : StableSite) : Prop :=
  (o % 2 = 0 ∧ HoldsSite A sA (o / 2) ℓ) ∨ (o % 2 = 1 ∧ HoldsSite B sB (o / 2) ℓ)

theorem SiteMatched.linked (H : SiteMatched A B sA sB N) {ℓ : StableSite} {k k' : Nat}
    (hA : HoldsSite A sA k ℓ) (hB : HoldsSite B sB k' ℓ) :
    (A.disjointUnion B).Linked selectStable (2 * k) (2 * k' + 1) := by
  obtain ⟨p, t, hA⟩ := hA
  obtain ⟨p', t', hB⟩ := hB
  exact RawConstellation.linked_of_rayRef (a := (2 * k, p)) (b := (2 * k' + 1, p'))
    (ProofStructure.rayRef_even hA) (rayRef_odd hB) (H.dual hA hB)

theorem SiteMatched.linkReach_left (H : SiteMatched A B sA sB N) {ℓ : StableSite} {k o : Nat}
    (h : HoldsSite A sA k ℓ) (ho : UnionHoldsSite A B sA sB o ℓ) :
    (A.disjointUnion B).LinkReach selectStable o (2 * k) := by
  rcases ho with ⟨e, ho⟩ | ⟨e, ho⟩
  · rw [H.uniqueA.star_eq h ho, show 2 * (o / 2) = o by omega]
    exact .refl
  · rw [show o = 2 * (o / 2) + 1 by omega]
    exact .single (H.linked h ho).symm

theorem SiteMatched.linkReach_right (H : SiteMatched A B sA sB N) {ℓ : StableSite} {k o : Nat}
    (h : HoldsSite B sB k ℓ) (ho : UnionHoldsSite A B sA sB o ℓ) :
    (A.disjointUnion B).LinkReach selectStable o (2 * k + 1) := by
  rcases ho with ⟨e, ho⟩ | ⟨e, ho⟩
  · rw [show o = 2 * (o / 2) by omega]
    exact .single (H.linked ho h)
  · rw [H.uniqueB.star_eq h ho, show 2 * (o / 2) + 1 = o by omega]
    exact .refl

theorem exists_unionHoldsSite_of_dom {ℓ : StableSite}
    (h : Dom (starPartition A sA) (starPartition B sB) ℓ) :
    ∃ o, UnionHoldsSite A B sA sB o ℓ ∧ ((A.disjointUnion B) o).isSome := by
  rcases h with ⟨k, ⟨p, t, h⟩, -⟩ | ⟨k, ⟨p, t, h⟩, -⟩
  · exact ⟨2 * k, .inl ⟨by omega, by rw [show 2 * k / 2 = k by omega]; exact ⟨p, t, h⟩⟩,
      by simpa only [RawConstellation.disjointUnion_even] using
        RawConstellation.isSome_of_rayRef h⟩
  · exact ⟨2 * k + 1, .inr ⟨by omega, by rw [show (2 * k + 1) / 2 = k by omega]; exact ⟨p, t, h⟩⟩,
      by simpa only [RawConstellation.disjointUnion_odd] using
        RawConstellation.isSome_of_rayRef h⟩

theorem UnionHoldsSite.dom {ℓ : StableSite} {o : Nat} (h : UnionHoldsSite A B sA sB o ℓ) :
    Dom (starPartition A sA) (starPartition B sB) ℓ :=
  h.elim (fun ⟨_, h⟩ => .inl (starPartition_self h)) (fun ⟨_, h⟩ => .inr (starPartition_self h))

/-- **Connectivity comes down**: if `G(P_A, P_B)` is connected and every star holds a site, every
star of `A ⊎ B` reaches every star. -/
theorem SiteMatched.linkReach (H : SiteMatched A B sA sB N)
    (hc : Connected (starPartition A sA) (starPartition B sB))
    (hA : ∀ k, (A k).isSome → ∃ ℓ, HoldsSite A sA k ℓ)
    (hB : ∀ k, (B k).isSome → ∃ ℓ, HoldsSite B sB k ℓ) :
    ∀ o o' : (A.disjointUnion B).Occurrence,
      (A.disjointUnion B).LinkReach selectStable o.val o'.val := by
  have main : ∀ {z z' : StableSite}, BlockPath (starPartition A sA) (starPartition B sB) z z' →
      ∀ o o', UnionHoldsSite A B sA sB o z → UnionHoldsSite A B sA sB o' z' →
        (A.disjointUnion B).LinkReach selectStable o o' := by
    intro z z' h
    induction h with
    | left h =>
        intro o o' ho ho'
        obtain ⟨k, h, h'⟩ := h
        exact (H.linkReach_left h ho).trans (H.linkReach_left h' ho').symm
    | right h =>
        intro o o' ho ho'
        obtain ⟨k, h, h'⟩ := h
        exact (H.linkReach_right h ho).trans (H.linkReach_right h' ho').symm
    | trans h₁ _ ih₁ ih₂ =>
        intro o o' ho ho'
        obtain ⟨o'', ho'', -⟩ := exists_unionHoldsSite_of_dom
          (h₁.dom (isPart_starPartition H.uniqueA) (isPart_starPartition H.uniqueB)).2
        exact (ih₁ o o'' ho ho'').trans (ih₂ o'' o' ho'' ho')
  have site : ∀ o : (A.disjointUnion B).Occurrence, ∃ ℓ, UnionHoldsSite A B sA sB o.val ℓ := by
    rintro ⟨o, ho⟩
    by_cases e : o % 2 = 0
    · have h : (A (o / 2)).isSome := by
        rw [show o = 2 * (o / 2) by omega, RawConstellation.disjointUnion_even] at ho
        exact ho
      obtain ⟨ℓ, hℓ⟩ := hA _ h
      exact ⟨ℓ, .inl ⟨e, hℓ⟩⟩
    · have h : (B (o / 2)).isSome := by
        rw [show o = 2 * (o / 2) + 1 by omega, RawConstellation.disjointUnion_odd] at ho
        exact ho
      have e' : o % 2 = 1 := by omega
      obtain ⟨ℓ, hℓ⟩ := hB _ h
      exact ⟨ℓ, .inr ⟨e', hℓ⟩⟩
  intro o o'
  obtain ⟨ℓ, hℓ⟩ := site o
  obtain ⟨ℓ', hℓ'⟩ := site o'
  exact main (hc ℓ ℓ' hℓ.dom hℓ'.dom) _ _ hℓ hℓ'

/-- **Connectivity goes up**: if every star of `A ⊎ B` reaches every star, `G(P_A, P_B)` is
connected. -/
theorem SiteMatched.connected (H : SiteMatched A B sA sB N)
    (hr : ∀ o o' : (A.disjointUnion B).Occurrence,
      (A.disjointUnion B).LinkReach selectStable o.val o'.val) :
    Connected (starPartition A sA) (starPartition B sB) := by
  have same : ∀ {o : Nat} {z z' : StableSite}, UnionHoldsSite A B sA sB o z →
      UnionHoldsSite A B sA sB o z' → BlockPath (starPartition A sA) (starPartition B sB) z z' := by
    intro o z z' h h'
    rcases h with ⟨e, h⟩ | ⟨e, h⟩ <;> rcases h' with ⟨e', h'⟩ | ⟨e', h'⟩
    · exact .left ⟨_, h, h'⟩
    · omega
    · omega
    · exact .right ⟨_, h, h'⟩
  have main : ∀ {o o' : Nat}, (A.disjointUnion B).LinkReach selectStable o o' →
      ∀ z z', UnionHoldsSite A B sA sB o z → UnionHoldsSite A B sA sB o' z' →
        BlockPath (starPartition A sA) (starPartition B sB) z z' := by
    intro o o' h
    induction h with
    | refl => exact fun z z' h h' => same h h'
    | @tail j o' _ hl ih =>
        intro z z' hz hz'
        obtain ⟨r, s, hd⟩ := hl
        obtain ⟨ℓ, k, p, k', p', t, t', hA, hB, H'⟩ :=
          H.links (a := (j, r.index.val)) (b := (o', s.index.val))
            ⟨_, _, r.rayRef_eq, s.rayRef_eq, hd⟩
        have hjA : ∀ {k}, HoldsSite A sA k ℓ → j = 2 * k → UnionHoldsSite A B sA sB j ℓ :=
          fun {k} h e => .inl ⟨by omega, by rw [e, show 2 * k / 2 = k by omega]; exact h⟩
        have hjB : ∀ {k}, HoldsSite B sB k ℓ → j = 2 * k + 1 → UnionHoldsSite A B sA sB j ℓ :=
          fun {k} h e => .inr ⟨by omega, by rw [e, show (2 * k + 1) / 2 = k by omega]; exact h⟩
        have hoA : ∀ {k}, HoldsSite A sA k ℓ → o' = 2 * k → UnionHoldsSite A B sA sB o' ℓ :=
          fun {k} h e => .inl ⟨by omega, by rw [e, show 2 * k / 2 = k by omega]; exact h⟩
        have hoB : ∀ {k}, HoldsSite B sB k ℓ → o' = 2 * k + 1 → UnionHoldsSite A B sA sB o' ℓ :=
          fun {k} h e => .inr ⟨by omega, by rw [e, show (2 * k + 1) / 2 = k by omega]; exact h⟩
        rcases H' with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
        · have e₁' : j = 2 * k := congrArg Prod.fst e₁
          have e₂' : o' = 2 * k' + 1 := congrArg Prod.fst e₂
          exact (ih z ℓ hz (hjA ⟨p, t, hA⟩ e₁')).trans (same (hoB ⟨p', t', hB⟩ e₂') hz')
        · have e₁' : j = 2 * k' + 1 := congrArg Prod.fst e₁
          have e₂' : o' = 2 * k := congrArg Prod.fst e₂
          exact (ih z ℓ hz (hjB ⟨p', t', hB⟩ e₁')).trans (same (hoA ⟨p, t, hA⟩ e₂') hz')
  intro z z' hz hz'
  obtain ⟨o, ho, ho'⟩ := exists_unionHoldsSite_of_dom hz
  obtain ⟨o', hp, hp'⟩ := exists_unionHoldsSite_of_dom hz'
  exact main (hr ⟨o, ho'⟩ ⟨o', hp'⟩) z z' ho hp

end Matched

/-! ## The links of two test sides -/

section Designated

variable {S : StableSite → Prop} {σ : StableSite → Bool} {A B : RawConstellation signature}

/-- **The links of two test sides with opposite signs are the designated pairs.** Let `A` be a test
side for the signs `!σ` and `B` one for `σ`, at the same sites, and let a ray of `B` of sign `σ ℓ`
never meet a ray of `A` of sign `!σ ℓ` at one site. Then every link of `A ⊎ B` joins `A`'s ray of
sign `σ ℓ` and `B`'s ray of sign `!σ ℓ` at one site `ℓ`. No link is inside `A` or inside `B`
(`TestSide.free`). Rays of `A` of sign `!σ ℓ`, and of `B` of sign `σ ℓ`, are allowed: only their
meeting is excluded. -/
theorem designated_links (pA : TestSide A S (fun ℓ => !σ ℓ)) (pB : TestSide B S σ)
    (hw : ∀ {ℓ : StableSite} {k p k' p' : Nat} {t s : Term signature},
      B.rayRef k p = some (siteRay (σ ℓ) ℓ t) → A.rayRef k' p' = some (siteRay (!σ ℓ) ℓ s) →
        False)
    {a b : Nat × Nat} (hl : (A.disjointUnion B).LinkedRefs selectStable a b) :
    ∃ ℓ k p k' p' t t', A.rayRef k p = some (siteRay (σ ℓ) ℓ t) ∧
      B.rayRef k' p' = some (siteRay (!σ ℓ) ℓ t') ∧
        ((a = (2 * k, p) ∧ b = (2 * k' + 1, p')) ∨ (a = (2 * k' + 1, p') ∧ b = (2 * k, p))) := by
  have hU : Located S (A.disjointUnion B) := fun n q x hx => by
    rw [RawConstellation.rayRef_disjointUnion] at hx
    split at hx
    · exact pA.loc _ _ _ hx
    · exact pB.loc _ _ _ hx
  obtain ⟨x, y, hx, hy, hd⟩ := hl
  obtain ⟨c, ℓ, t₁, t₂, -, -, -, -, rfl, rfl, hu⟩ := dual_located (hU _ _ _ hx) (hU _ _ _ hy) hd
  have Afree : ∀ {k p k' p' : Nat} {t s : Term signature},
      A.rayRef k p = some (siteRay (σ ℓ) ℓ t) →
        A.rayRef k' p' = some (siteRay (!σ ℓ) ℓ s) → ¬ Unifiable t s :=
    fun h1 h2 => pA.free (by rw [Bool.not_not]; exact h1) h2
  have hc : c = σ ℓ ∨ c = !σ ℓ := by
    cases c <;> cases σ ℓ <;> simp
  rw [RawConstellation.rayRef_disjointUnion] at hx hy
  split at hx <;> split at hy <;> rcases hc with rfl | rfl
  · exact (Afree hx hy hu).elim
  · rw [Bool.not_not] at hy
    exact (Afree hy hx hu.symm).elim
  · exact ⟨ℓ, _, _, _, _, _, _, hx, hy, .inl ⟨Prod.ext (by simp only; omega) rfl,
      Prod.ext (by simp only; omega) rfl⟩⟩
  · rw [Bool.not_not] at hy
    exact (hw hy hx).elim
  · exact (hw hx hy).elim
  · rw [Bool.not_not] at hy
    exact ⟨ℓ, _, _, _, _, _, _, hy, hx, .inr ⟨Prod.ext (by simp only; omega) rfl,
      Prod.ext (by simp only; omega) rfl⟩⟩
  · exact (pB.free hy hx hu.symm).elim
  · rw [Bool.not_not] at hy
    exact (pB.free hx hy hu).elim

end Designated

/-! ## Every witness partition is the star partition of a generic twin -/

section Realise

variable {σ : StableSite → Bool}

theorem holdsSite_disjointUnion_even {A B : RawConstellation signature} {s : StableSite → Bool}
    {k : Nat} {ℓ : StableSite} : HoldsSite (A.disjointUnion B) s (2 * k) ℓ ↔ HoldsSite A s k ℓ := by
  unfold HoldsSite
  simp only [RawConstellation.rayRef_disjointUnion, show 2 * k % 2 = 0 by omega,
    show 2 * k / 2 = k by omega, ↓reduceIte]

theorem holdsSite_disjointUnion_odd {A B : RawConstellation signature} {s : StableSite → Bool}
    {k : Nat} {ℓ : StableSite} :
    HoldsSite (A.disjointUnion B) s (2 * k + 1) ℓ ↔ HoldsSite B s k ℓ := by
  unfold HoldsSite
  simp only [RawConstellation.rayRef_disjointUnion, show (2 * k + 1) % 2 ≠ 0 by omega,
    show (2 * k + 1) / 2 = k by omega, ↓reduceIte]

/-- **The star partition of a union** is the union of the star partitions. -/
theorem starPartition_disjointUnion (A B : RawConstellation signature) (s : StableSite → Bool) :
    starPartition (A.disjointUnion B) s =
      SitePartition.union (starPartition A s) (starPartition B s) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨n, hx, hy⟩
    rcases Nat.mod_two_eq_zero_or_one n with e | e
    · rw [show n = 2 * (n / 2) by omega] at hx hy
      exact .inl ⟨n / 2, holdsSite_disjointUnion_even.mp hx, holdsSite_disjointUnion_even.mp hy⟩
    · rw [show n = 2 * (n / 2) + 1 by omega] at hx hy
      exact .inr ⟨n / 2, holdsSite_disjointUnion_odd.mp hx, holdsSite_disjointUnion_odd.mp hy⟩
  · rintro (⟨k, hx, hy⟩ | ⟨k, hx, hy⟩)
    · exact ⟨2 * k, holdsSite_disjointUnion_even.mpr hx, holdsSite_disjointUnion_even.mpr hy⟩
    · exact ⟨2 * k + 1, holdsSite_disjointUnion_odd.mpr hx, holdsSite_disjointUnion_odd.mpr hy⟩

/-- **The star partition of `[cℓ(X)]`** is the one block `{ℓ}`. -/
theorem starPartition_oneRay {c : Bool} {ℓ : StableSite} (h : σ ℓ = c) :
    starPartition (oneRay c ℓ X) σ = SitePartition.single ℓ := by
  have hh : ∀ k ℓ', HoldsSite (oneRay c ℓ X) σ k ℓ' ↔ k = 0 ∧ ℓ' = ℓ := fun k ℓ' => by
    constructor
    · rintro ⟨p, t, e⟩
      obtain ⟨rfl, -, e⟩ := rayRef_ofList_unaryStar e
      exact ⟨rfl, (siteRay_inj e).2.1⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, X, by rw [h]; rfl⟩
  funext x y
  exact propext ⟨fun ⟨k, hx, hy⟩ => ⟨((hh k x).mp hx).2, ((hh k y).mp hy).2⟩,
    fun ⟨hx, hy⟩ => ⟨0, (hh 0 x).mpr ⟨rfl, hx⟩, (hh 0 y).mpr ⟨rfl, hy⟩⟩⟩

/-- **The stars of a joined union that hold a site**: a site held at the joined star `2a` is held
by `G₁`'s star `a` or by `G₂`'s star `b`, and one held at another star by that star of `G₁` or of
`G₂`. An inversion, which asks no star to be present (an absent star leaves `2a` empty). -/
theorem holdsSite_joinedUnion {G₁ G₂ : RawConstellation signature} {S₁ S₂ : StableSite → Prop}
    (v₁ : VehicleSide G₁ S₁ σ) (v₂ : VehicleSide G₂ S₂ σ) {a b n : Nat} {ℓ : StableSite}
    (h : HoldsSite (joinedUnion G₁ a G₂ b) σ n ℓ) :
    (n = 2 * a ∧ (HoldsSite G₁ σ a ℓ ∨ HoldsSite G₂ σ b ℓ)) ∨
      (n % 2 = 0 ∧ n ≠ 2 * a ∧ HoldsSite G₁ σ (n / 2) ℓ) ∨
        (n % 2 = 1 ∧ n ≠ 2 * b + 1 ∧ HoldsSite G₂ σ (n / 2) ℓ) := by
  obtain ⟨p, t, h⟩ := h
  rcases rayRef_joinedUnion h with ⟨k, x₀, hx, rfl, e⟩ | ⟨k, q, y₀, hy, H⟩
  · obtain ⟨ℓ₀, w₀, -, -, rfl⟩ := v₁.isSiteRay hx
    by_cases hk : k = a
    · subst hk
      simp only [↓reduceIte, rename_siteRay] at e
      obtain ⟨-, rfl, -⟩ := siteRay_inj e
      exact .inl ⟨rfl, .inl ⟨p, w₀, hx⟩⟩
    · simp only [hk, ↓reduceIte] at e
      obtain ⟨-, rfl, -⟩ := siteRay_inj e
      exact .inr (.inl ⟨by omega, by omega,
        by rw [show 2 * k / 2 = k by omega]; exact ⟨p, w₀, hx⟩⟩)
  · obtain ⟨ℓ₀, w₀, -, -, rfl⟩ := v₂.isSiteRay hy
    rcases H with ⟨rfl, rfl, -, e⟩ | ⟨hk, rfl, rfl, e⟩
    · rw [rename_siteRay] at e
      obtain ⟨-, rfl, -⟩ := siteRay_inj e
      exact .inl ⟨rfl, .inr ⟨q, w₀, hy⟩⟩
    · obtain ⟨-, rfl, -⟩ := siteRay_inj e
      exact .inr (.inr ⟨by omega, by omega,
        by rw [show (2 * k + 1) / 2 = k by omega]; exact ⟨p, w₀, hy⟩⟩)

/-- **The star partition of a joined union** fuses the block of `x` with that of `y`
(`SitePartition.fuse`), for a site `x` held by `G₁`'s star `a` and a site `y` held by `G₂`'s star
`b`: so both joined stars are present. -/
theorem starPartition_joinedUnion {G₁ G₂ : RawConstellation signature} {S₁ S₂ : StableSite → Prop}
    (v₁ : VehicleSide G₁ S₁ σ) (v₂ : VehicleSide G₂ S₂ σ) {a b : Nat} {x y : StableSite}
    (ha : HoldsSite G₁ σ a x) (hb : HoldsSite G₂ σ b y) :
    starPartition (joinedUnion G₁ a G₂ b) σ =
      SitePartition.fuse (starPartition G₁ σ) (starPartition G₂ σ) x y := by
  have u₁ : AtMostOneRayPerSite G₁ σ := ⟨v₁.uniq⟩
  have u₂ : AtMostOneRayPerSite G₂ σ := ⟨v₂.uniq⟩
  have oa : (G₁ a).isSome := by obtain ⟨p, t, h⟩ := ha; exact RawConstellation.isSome_of_rayRef h
  have ob : (G₂ b).isSome := by obtain ⟨p, t, h⟩ := hb; exact RawConstellation.isSome_of_rayRef h
  have upA : ∀ {ℓ}, HoldsSite G₁ σ a ℓ → HoldsSite (joinedUnion G₁ a G₂ b) σ (2 * a) ℓ :=
    fun {ℓ} h => by
      obtain ⟨p, t, h⟩ := h
      exact ⟨p, Term.rename evenVar t, by
        rw [rayRef_joinedUnion_joined_left ob h, rename_siteRay]⟩
  have upB : ∀ {ℓ}, HoldsSite G₂ σ b ℓ → HoldsSite (joinedUnion G₁ a G₂ b) σ (2 * a) ℓ :=
    fun {ℓ} h => by
      obtain ⟨q, t, h⟩ := h
      exact ⟨starSize G₁ a + q, Term.rename oddVar t, by
        rw [rayRef_joinedUnion_joined_right oa h, rename_siteRay]⟩
  have up₁ : ∀ {k ℓ}, k ≠ a → HoldsSite G₁ σ k ℓ →
      HoldsSite (joinedUnion G₁ a G₂ b) σ (2 * k) ℓ := fun {k ℓ} hk h => by
    obtain ⟨p, t, h⟩ := h
    exact ⟨p, t, by rw [rayRef_joinedUnion_left hk]; exact h⟩
  have up₂ : ∀ {k ℓ}, k ≠ b → HoldsSite G₂ σ k ℓ →
      HoldsSite (joinedUnion G₁ a G₂ b) σ (2 * k + 1) ℓ := fun {k ℓ} hk h => by
    obtain ⟨p, t, h⟩ := h
    exact ⟨p, t, by rw [rayRef_joinedUnion_right hk]; exact h⟩
  funext u v
  apply propext
  constructor
  · rintro ⟨n, hu₀, hv₀⟩
    rcases holdsSite_joinedUnion v₁ v₂ hu₀ with ⟨rfl, hu⟩ | ⟨e, ne, hu⟩ | ⟨e, ne, hu⟩ <;>
      rcases holdsSite_joinedUnion v₁ v₂ hv₀ with ⟨e', hv⟩ | ⟨e', ne', hv⟩ | ⟨e', ne', hv⟩
    · rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact .inl ⟨a, hu, hv⟩
      · exact .inr (.inr (.inl ⟨⟨a, hu, ha⟩, ⟨b, hv, hb⟩⟩))
      · exact .inr (.inr (.inr ⟨⟨b, hu, hb⟩, ⟨a, hv, ha⟩⟩))
      · exact .inr (.inl ⟨b, hu, hv⟩)
    · omega
    · omega
    · omega
    · exact .inl ⟨n / 2, hu, hv⟩
    · omega
    · omega
    · omega
    · exact .inr (.inl ⟨n / 2, hu, hv⟩)
  · rintro (⟨k, hu, hv⟩ | ⟨k, hu, hv⟩ | ⟨⟨k, hu, hx⟩, ⟨k', hv, hy⟩⟩ | ⟨⟨k, hu, hy⟩, ⟨k', hv, hx⟩⟩)
    · by_cases hk : k = a
      · subst hk; exact ⟨2 * k, upA hu, upA hv⟩
      · exact ⟨2 * k, up₁ hk hu, up₁ hk hv⟩
    · by_cases hk : k = b
      · subst hk; exact ⟨2 * a, upB hu, upB hv⟩
      · exact ⟨2 * k + 1, up₂ hk hu, up₂ hk hv⟩
    · obtain rfl := u₁.star_eq hx ha
      obtain rfl := u₂.star_eq hy hb
      exact ⟨2 * k, upA hu, upB hv⟩
    · obtain rfl := u₂.star_eq hy hb
      obtain rfl := u₁.star_eq hx ha
      exact ⟨2 * k', upB hu, upA hv⟩

/-- **A fusion of two realised partitions is realised**: if two interfaces realise `W₁` and `W₂` as
star partitions of generic witnesses, the join of the two stars that hold `x` and `y` realises the
fusion of `W₁` and `W₂` at `x` and `y`. -/
theorem exists_parWitness_starPartition {M₁ M₂ : PreBehaviour signature}
    {S₁ S₂ : StableSite → Prop}
    {F₁ F₂ : RawConstellation signature → RawConstellation signature → Prop}
    (I₁ : Interface M₁ S₁ σ F₁) (I₂ : Interface M₂ S₂ σ F₂) {W₁ W₂ : Part} {x y : StableSite}
    (h₁ : ∃ G, F₁ G G ∧ starPartition G σ = W₁) (h₂ : ∃ G, F₂ G G ∧ starPartition G σ = W₂)
    (hx : W₁ x x) (hy : W₂ y y) :
    ∃ G, ParWitness F₁ F₂ G G ∧ starPartition G σ = SitePartition.fuse W₁ W₂ x y := by
  obtain ⟨G₁, g₁, e₁⟩ := h₁
  obtain ⟨G₂, g₂, e₂⟩ := h₂
  have hx' : starPartition G₁ σ x x := by rw [e₁]; exact hx
  have hy' : starPartition G₂ σ y y := by rw [e₂]; exact hy
  obtain ⟨k₁, hk₁, -⟩ := hx'
  obtain ⟨k₂, hk₂, -⟩ := hy'
  have o₁ : (G₁ k₁).isSome := by
    obtain ⟨p, t, h⟩ := hk₁; exact RawConstellation.isSome_of_rayRef h
  have o₂ : (G₂ k₂).isSome := by
    obtain ⟨p, t, h⟩ := hk₂; exact RawConstellation.isSome_of_rayRef h
  refine ⟨joinedUnion G₁ k₁ G₂ k₂, ⟨G₁, G₁, G₂, G₂, k₁, k₂, g₁, g₂, o₁, o₂, rfl, rfl⟩, ?_⟩
  rw [starPartition_joinedUnion (I₁.generic g₁).2.vehicleSide (I₂.generic g₂).2.vehicleSide hk₁ hk₂,
    e₁, e₂]

/-- **Every witness partition of `C` is the star partition of a generic twin** that is itself a
witness of `C`'s interface (`FormulaWitness`): one-ray members at the literals, unions at `⊗`,
joins of the stars holding the two chosen sites at `⅋`. -/
theorem exists_formulaWitness_starPartition : ∀ (C : Formula) (w : SequentVertex),
    HasLeafSigns σ C w → ∀ {W : Part}, Wit C w W →
      ∃ G, FormulaWitness C w G G ∧ starPartition G σ = W
  | .atom i, w, h, _, rfl => by
      obtain ⟨G, hG⟩ := (interface_interp_of_hasLeafSigns (.atom i) w h).base
      refine ⟨G, hG, ?_⟩
      rw [hG.1]
      exact starPartition_oneRay h
  | .negAtom i, w, h, _, rfl => by
      obtain ⟨G, hG⟩ := (interface_interp_of_hasLeafSigns (.negAtom i) w h).base
      refine ⟨G, hG, ?_⟩
      rw [hG.1]
      exact starPartition_oneRay h
  | .tensor a b, w, ⟨ha, hb⟩, _, ⟨_, _, h₁, h₂, rfl⟩ => by
      obtain ⟨G₁, g₁, e₁⟩ := exists_formulaWitness_starPartition a _ ha h₁
      obtain ⟨G₂, g₂, e₂⟩ := exists_formulaWitness_starPartition b _ hb h₂
      exact ⟨G₁.disjointUnion G₂, ⟨G₁, G₁, G₂, G₂, g₁, g₂, rfl, rfl⟩, by
        rw [starPartition_disjointUnion, e₁, e₂]⟩
  | .par a b, w, ⟨ha, hb⟩, _, ⟨W₁, W₂, x, y, h₁, h₂, hx, hy, rfl⟩ =>
      exists_parWitness_starPartition (interface_interp_of_hasLeafSigns a _ ha)
        (interface_interp_of_hasLeafSigns b _ hb) (exists_formulaWitness_starPartition a _ ha h₁)
        (exists_formulaWitness_starPartition b _ hb h₂) hx hy

end Realise

/-! ## The star partition of a test is orthogonal to every witness partition -/

section Tests

variable {σ : StableSite → Bool}

/-- **A generic side and a test side make a site-matched union** (`frameLink_of_linkedRefs`; a
variable payload unifies with every payload). -/
theorem GenericSide.siteMatched {S : StableSite → Prop} {G T : RawConstellation signature}
    (gG : GenericSide G S σ) (hT : TestSide T S σ) {N : Nat} (hN : ∀ ℓ, S ℓ → ℓ.key < N) :
    SiteMatched G T σ (fun ℓ => !σ ℓ) N where
  uniqueA := ⟨gG.vehicleSide.uniq⟩
  uniqueB := ⟨hT.uniq⟩
  links := fun h => by
    rcases frameLink_of_linkedRefs gG.vehicleSide hT h with
      ⟨ℓ, k, p, k', p', w, t, h1, h2, -, rfl, rfl⟩ | ⟨ℓ, k, p, k', p', w, t, h1, h2, -, rfl, rfl⟩
    · exact ⟨ℓ, k, p, k', p', w, t, h1, h2, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨ℓ, k, p, k', p', w, t, h1, h2, .inr ⟨rfl, rfl⟩⟩
  dual := fun hv ht => frame_dual gG.vehicleSide hT hv ht (gG.pairwiseUnifiable hv ht)
  keyA := fun ⟨_, _, h⟩ => hN _ (gG.vehicleSide.rayRef_siteRay h).2.1
  keyB := fun ⟨_, _, h⟩ => hN _ (hT.loc.rayRef_siteRay h).2

/-- **The last link of a reach between two different stars.** -/
theorem exists_linked_of_linkReach {Ψ : RawConstellation signature} {o j : Nat}
    (h : Ψ.LinkReach selectStable o j) (hne : o ≠ j) : ∃ i, Ψ.Linked selectStable i j := by
  cases h with
  | refl => exact absurd rfl hne
  | tail _ hl => exact ⟨_, hl⟩

/-- **Every star of a test of `C` holds a ray of the test sign**: it reaches a star of a generic
member (`GenericSide.frame_tree`), so it has a link, and a test's links are at its test-sign
rays. -/
theorem tests_holdsSite {C : Formula} {w : SequentVertex} (hσ : HasLeafSigns σ C w)
    {T : RawConstellation signature} (hT : neg (formulaSites C w) (interp C w) T) {k : Nat}
    (hk : (T k).isSome) : ∃ ℓ, HoldsSite T (fun ℓ => !σ ℓ) k ℓ := by
  have I := interface_interp_of_hasLeafSigns C w hσ
  obtain ⟨hpre, htree, -⟩ := I.test_facts hT
  obtain ⟨G, hG⟩ := I.base
  obtain ⟨-, gG⟩ := I.generic hG
  obtain ⟨ℓ₀, hℓ₀⟩ := SitePartition.formulaSites_nonempty C w
  obtain ⟨g, q, v, hgq⟩ := gG.cover ℓ₀ hℓ₀
  obtain ⟨-, hreach⟩ := htree hG
  obtain ⟨i, r, s', hd⟩ := exists_linked_of_linkReach
    (hreach ⟨2 * g, by simpa only [RawConstellation.disjointUnion_even] using
      RawConstellation.isSome_of_rayRef hgq⟩
      ⟨2 * k + 1, by simpa only [RawConstellation.disjointUnion_odd] using hk⟩)
    (by simp only; omega)
  rcases frameLink_of_linkedRefs gG.vehicleSide hpre (a := (i, r.index.val))
      (b := (2 * k + 1, s'.index.val)) ⟨_, _, r.rayRef_eq, s'.rayRef_eq, hd⟩ with
    ⟨ℓ, k₁, p₁, k₂, p₂, w₁, t₁, -, h2, -, -, e⟩ | ⟨ℓ, k₁, p₁, k₂, p₂, w₁, t₁, -, -, -, e, -⟩
  · simp only [Prod.mk.injEq] at e
    obtain ⟨e₁, -⟩ := e
    obtain rfl : k₂ = k := by omega
    exact ⟨ℓ, p₂, t₁, h2⟩
  · simp only [Prod.mk.injEq] at e
    omega

/-- **The star partitions of the tests of an interface lie in the orthogonal of every family of
partitions that its generic witnesses realise**, at nonempty sites whose keys `N` bounds. For a
partition of the family, a generic witness realises it; the test is a tree with that witness
(`GenericSide.frame_tree`, through `Interface.test_facts`), and the tree goes up to the partitions
(`SiteMatched.forest`, `SiteMatched.connected`). Below the keys the incidence constellation loses
links (`PartitionOrthogonalityExamples.double_tree_below_keys`, in `Calibration`). -/
theorem Interface.tests_starPartition_orth {M : PreBehaviour signature} {S : StableSite → Prop}
    {F : RawConstellation signature → RawConstellation signature → Prop} (I : Interface M S σ F)
    (hne : ∃ ℓ, S ℓ) {𝒲 : Part → Prop}
    (hreal : ∀ {W : Part}, 𝒲 W → ∃ G, F G G ∧ starPartition G σ = W) {N : Nat}
    (hN : ∀ ℓ, S ℓ → ℓ.key < N) {T : RawConstellation signature} (hT : neg S M T) :
    Orth N 𝒲 (starPartition T (fun ℓ => !σ ℓ)) := by
  intro W hW
  obtain ⟨hpre, htree, -⟩ := I.test_facts hT
  obtain ⟨G, hG, e⟩ := hreal hW
  obtain ⟨-, gG⟩ := I.generic hG
  obtain ⟨hac, hreach⟩ := htree hG
  have H := gG.siteMatched hpre hN
  obtain ⟨ℓ₀, hℓ₀⟩ := hne
  obtain ⟨g, q, v, hgq⟩ := gG.cover ℓ₀ hℓ₀
  rw [← e]
  exact ⟨H.forest hac, H.connected hreach, ⟨ℓ₀, .inl (starPartition_self ⟨q, .var v, hgq⟩)⟩⟩

/-- **The star partition of a test of `C` is in `W(C)^⊥`**, with `N` bounding the keys of `C`'s
sites: `C`'s interface realises its witness partitions (`exists_formulaWitness_starPartition`). -/
theorem tests_starPartition_orth {C : Formula} {w : SequentVertex} (hσ : HasLeafSigns σ C w)
    {N : Nat} (hN : ∀ ℓ, formulaSites C w ℓ → ℓ.key < N) {T : RawConstellation signature}
    (hT : neg (formulaSites C w) (interp C w) T) :
    Orth N (Wit C w) (starPartition T (fun ℓ => !σ ℓ)) :=
  (interface_interp_of_hasLeafSigns C w hσ).tests_starPartition_orth
    (SitePartition.formulaSites_nonempty C w)
    (fun hW => exists_formulaWitness_starPartition C w hσ hW) hN hT

end Tests

end TranscendentalSyntax.MLL.LocalisedStellar
