import Experiments.LocalisedStellar.Interface
import TranscendentalSyntax.LocatedOneClassOrientation
import TranscendentalSyntax.PartitionOrthogonality

/-!
# The localised stellar model: the interfaces of every formula

The `⅋` step of the soundness proof of the localised stellar model ((V0) in #58, C3), and with it
an interaction interface for every formula, over an explicit family of witnesses. From these,
every test of a formula is free at its negative leaves. Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**What it provides to the soundness proof.**
- The `⅋` gluing. Let `G₁` and `G₂` be generic sides at disjoint sites `SA` and `SB`, members of
  `𝒰ᵒ`, and `a` and `b` stars of `G₁` and `G₂`, both present (`(G₁ a).isSome`, `(G₂ b).isSome`).
  Then their join `joinedUnion G₁ a G₂ b` is orthogonal to `tA ⊎ tB` for all test sides `tA` and
  `tB` in `𝒰ᵒ` orthogonal to `G₁` and to `G₂` (`GenericSide.orthogonal_joinedUnion`). Its frame
  is a tree. Each half of it, the frame with one half of the test emptied (`emptySide`), has only
  links of `G₁ ⊎ tA` or of `G₂ ⊎ tB`, relabelled, so it is acyclic as they are
  (`dependencyAcyclic_frame_joinedUnion_left`, `dependencyAcyclic_frame_joinedUnion_right`); the
  halves meet only at the joined star, and every star reaches the joined star through its half.
  For twins `W₁` and `W₂` of `G₁` and `G₂`, pairwise unifiable and jointly solvable against `tA`
  and `tB`, the join `joinedUnion W₁ a W₂ b` is orthogonal to `tA ⊎ tB` too
  (`orthogonal_joinedUnion`): one substitution per star solves the whole from the halves'
  solutions, and the bridge of `LocalisedStellar.Interface` gives one class.
- The `⅋` step (`Interface.par`). Interfaces of `A` at `SA` and of `B` at `SB`, on disjoint
  nonempty sites, give one of `A ⅋ B = (¬A ⊗ ¬B)^⊥` at `SA ∪ SB`, generically in `A` and `B`. Its
  witnesses join a witness of `A` and one of `B` at two stars present in their generic twins, any
  two (`ParWitness`). A join of members of `A` and of `B` at two such stars, each a twin of a
  generic member and pairwise unifiable against every test of its operand, is a member of
  `A ⅋ B` (`joinedUnion_mem_par`); and a payload change of a generic member is pairwise unifiable
  against every test side orthogonal to both (`pairwiseUnifiable_of_payloadChange`).
- The interface of every formula. The witness family `FormulaWitness C w` (one-ray members at the
  atoms, unions at `⊗`, joins at `⅋`), and with it an interface of `⟦C⟧ᵒ_w` at the formula's
  sites for every sign map with the leaf signs (`interface_interp_of_hasLeafSigns`), in
  particular for the leaf signs (`interface_interp`). Every witness has a ray at every site
  (`Interface.witness_cover`).
- Free tests. For ground plain payloads `g`, prescribed at the sites, `C` has a witness each of
  whose rays is at a leaf of `C` and carries, at a leaf of `Xᵢ`, `i·y` with `y` a variable, and at
  a leaf `ℓ` of `Xᵢ^⊥`, `i·g ℓ` (`PayloadPattern`, `Patterned`,
  `exists_formulaWitness_patterned`). So, for every test `T` of `C`, one substitution per star of
  `T` sends each ray of `T` of the test sign at a leaf `ℓ` with the literal `L` to a value of
  `PayloadValue g ℓ L`: `i·g ℓ` at a leaf of `Xᵢ^⊥`, some `i·r` at a leaf of `Xᵢ` (`tests_free`),
  and the values can be taken ground and plain (`tests_free_ground`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: correct saturated classes of the library's ray-injective execution, read through
  one substitution per star: one class on a solved tree
  (`singleClass_of_solvedTreeBySubstitutions`), and through the bridge of
  `LocalisedStellar.Interface` its converse; acyclicity from two sides
  (`DependencyAcyclic.of_sides`) and along a relabelling of references
  (`SitePartition.acyclic_map`), and reachability along a map of stars
  (`RawConstellation.LinkReach.lift`).
- Item 2 [H4]: site rays and their links, through the frames of `LocalisedStellar.TestFrames` and
  the links of a joined frame of `LocalisedStellar.Interface`.
- Item 4 [H3, H4] and item 5 [H3]: the universe `𝒰ᵒ_S` and orthogonality, between joined members
  and unions of tests.
- Item 6 [H1]: relative negation, in the tests of each operand of the par, taken at its own
  sites, and in the par.
- Item 7 [H2]: the basis at a leaf site, in the atoms' witnesses; relocation is not used.
- Item 8 [H1]: the interpretation of every formula, with the local par.
Items 3, 9 and 10 (the selection, the sequents and the vehicles) are not used here.

**Changes from the research proofs.** The statements are those of the probes, under new names,
with two changes of form, both adopted earlier in the promotion.
- The renaming of variables is the library's structural `Term.rename`, not the probe's
  `ren f t := Term.subst (fun x => .var (f x)) t` (as in `LocalisedStellar.Interface`). The two
  agree on every term (`Term.rename_eq_subst`), so the five statements that mention it
  (`unifiable_rename`, `unifiable_of_rename`, `rename_eq_self_of_ground`, `rename_dot_indexTerm`,
  `payloadPattern_rename`) change form, not content. The statements that mention the join
  (`joinedUnion`, `leftPayload`) inherit the same change from `LocalisedStellar.Interface`.
- A ground term is the library's structural `Term.Ground`, not the probes'
  `Ground g := ∀ θ, Term.subst θ g = g` (as in `LocalisedStellar.TestFrames`). The two agree on
  every term of the model's signature (`ground_iff_forall_subst_eq`), so the eight statements
  that mention them (`rename_eq_self_of_ground`, `payloadPattern_rename`,
  `payloadPattern_leftPayload`, `exists_formulaWitness_patterned`,
  `payloadValue_of_payloadPattern`, `payloadValue_groundPlainPart`, `tests_free`,
  `tests_free_ground`) change form, not content.
The other changes are in proofs only:
- the probes' lemmas on the rays and stars of a union give way to the library's
  (`RawConstellation.rayRef_disjointUnion`, `RawConstellation.disjointUnion_even` and
  `disjointUnion_odd`, `ProofStructure.rayRef_even`, `rayRef_odd`), and their bound on the support
  of a union to the library's `ProofStructure.supportBelow_disjointUnion`;
- one class on a solved tree, with its finiteness of classes, comes from the library
  (`singleClass_of_solvedTreeBySubstitutions`, `RawConstellation.SingleClass.finiteClasses`),
  not from the probes' `tree_singleClass`;
- the probes' copies of library lemmas are the library's (`SitePartition.acyclic_map`,
  `RawConstellation.LinkReach.lift`, `SitePartition.formulaSites_nonempty`);
- a renaming is unfolded by `Term.rename_eq_subst` and composed by `Term.subst_rename`, and a
  ground term is fixed by every substitution by `subst_eq_self_of_ground`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed
(not its Def 6.1, Def 6.13 or Thm 6.14), and no equivalence with ES2022's semantics is claimed.
A join `joinedUnion X a Y b` is defined for all `a` and `b`, but it joins `X`'s star `a` and `Y`'s
star `b` only when both are present: otherwise it has no star at `2a`, and whichever of the two is
present is dropped. So the gluing, the members of `A ⅋ B` and its witnesses take both stars
present, as hypotheses, as the probes do; only the acyclicity of the halves holds without them,
an absent star removing links. The conditions on tests are necessary ones: it is not claimed that
the witnesses are all the members, nor that the conditions characterise the tests.

**Not here.** Soundness and identity (`LocalisedStellar.Soundness`, `LocalisedStellar.Identity`),
which use these interfaces and free tests on the tests of a sequent, the interfaces through the
star partitions of `LocalisedStellar.StarPartitions`; nor the probes' checks of the steps against
their earlier shape lemmas, which the promotion does not use. Statements of the research probes
`Probe/V0Generic.lean` (its sections L and M, and two lemmas of O), `Probe/V0SoundnessScope.lean`
(its sections A and B) and `Probe/V0Transport.lean` (its section A) (branch
`research/c3-v0-completeness`, unchanged), under the names here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Renamed payloads -/

section Renaming

/-- **Renaming a payload by a map with a left inverse keeps it unifiable** with any payload it
unified with. -/
theorem unifiable_rename (f g : Nat → Nat) (hg : ∀ x, g (f x) = x) {w t : Term signature}
    (h : Unifiable w t) : Unifiable (Term.rename f w) t := by
  obtain ⟨α, β, e⟩ := h
  refine ⟨fun y => α (g y), β, ?_⟩
  rw [Term.subst_rename]
  simp only [hg]
  exact e

/-- **The payload map of a join keeps unifiability.** -/
theorem unifiable_leftPayload (a k : Nat) {w t : Term signature} (h : Unifiable w t) :
    Unifiable (leftPayload a k w) t := by
  unfold leftPayload; split
  · exact unifiable_rename evenVar (· / 2) (fun x => by simp only [evenVar]; omega) h
  · exact h

/-- **A renamed payload unifies only where the payload does.** -/
theorem unifiable_of_rename {f : Nat → Nat} {w t : Term signature}
    (h : Unifiable (Term.rename f w) t) : Unifiable w t := by
  obtain ⟨α, β, e⟩ := h
  exact ⟨fun x => α (f x), β, by rw [← e, Term.subst_rename]⟩

/-- **Renaming leaves a ground term alone.** -/
theorem rename_eq_self_of_ground {f : Nat → Nat} {g : Term signature} (hg : Term.Ground g) :
    Term.rename f g = g :=
  (Term.rename_eq_subst f g).trans (subst_eq_self_of_ground hg _)

/-- **Renaming an index payload `i·t` renames `t`.** -/
theorem rename_dot_indexTerm (f : Nat → Nat) (i : Nat) (t : Term signature) :
    Term.rename f (dot (indexTerm i) t) = dot (indexTerm i) (Term.rename f t) := by
  rw [Term.rename_eq_subst, Term.rename_eq_subst, subst_dot, subst_indexTerm]

end Renaming

/-! ## The `⅋` gluing: a joined generic member against a union of tests -/

section ParGlue

variable {G₁ G₂ tA tB : RawConstellation signature} {a b : Nat} {SA SB : StableSite → Prop}
  {σ : StableSite → Bool}

/-- **The empty side**: the empty constellation, for a half of a test side with no star. -/
abbrev emptySide : RawConstellation signature := emptyConstellation signature

/-- **The empty side has no ray.** -/
theorem rayRef_emptySide {k p : Nat} : (emptySide : RawConstellation signature).rayRef k p = none :=
  rfl

/-- **The empty side is a test side** at any sites, with any signs. -/
theorem testSide_emptySide {S : StableSite → Prop} : TestSide emptySide S σ :=
  ⟨fun _ _ _ h => by simp [rayRef_emptySide] at h, fun h => by simp [rayRef_emptySide] at h,
    fun h => by simp [rayRef_emptySide] at h⟩

/-- **A union of tests located at `SA` and at `SB` is split by sites.** -/
theorem split_disjointUnion (lA : Located SA tA) (lB : Located SB tB) :
    Split (tA.disjointUnion tB) SA SB := fun {k p c ℓ t} h => by
  rw [RawConstellation.rayRef_disjointUnion] at h
  split at h
  · exact .inl ⟨(lA.rayRef_siteRay h).2, by assumption⟩
  · exact .inr ⟨(lB.rayRef_siteRay h).2, by omega⟩

/-- **Away from `tB`'s stars, `F ⊎ (tA ⊎ tB)` has the rays of `F ⊎ (tA ⊎ ∅)`.** -/
theorem rayRef_frame_disjointUnion_left {F : RawConstellation signature} {n p : Nat}
    (h : n % 4 ≠ 3) :
    (frame F (tA.disjointUnion tB)).rayRef n p =
      (frame F (tA.disjointUnion emptySide)).rayRef n p := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · rw [RawConstellation.rayRef_disjointUnion, ite_eq_left e, RawConstellation.rayRef_disjointUnion,
      ite_eq_left e]
  · rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega),
      RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega),
      RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega),
      RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega)]

/-- **Away from `tA`'s stars, `F ⊎ (tA ⊎ tB)` has the rays of `F ⊎ (∅ ⊎ tB)`.** -/
theorem rayRef_frame_disjointUnion_right {F : RawConstellation signature} {n p : Nat}
    (h : n % 4 ≠ 1) :
    (frame F (tA.disjointUnion tB)).rayRef n p =
      (frame F (emptySide.disjointUnion tB)).rayRef n p := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · rw [RawConstellation.rayRef_disjointUnion, ite_eq_left e, RawConstellation.rayRef_disjointUnion,
      ite_eq_left e]
  · rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega),
      RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega),
      RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega),
      RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega)]

/-- **The `A` half of the joined frame is acyclic**: every link of
`joinedUnion G₁ a G₂ b ⊎ (tA ⊎ ∅)` is a link of `G₁ ⊎ tA`, relabelled injectively, so a cycle
would be one of `G₁ ⊎ tA`. No star needs to be present: an absent one only removes links. -/
theorem dependencyAcyclic_frame_joinedUnion_left (gA : GenericSide G₁ SA σ)
    (vB : VehicleSide G₂ SB σ) (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) (pA : TestSide tA SA σ)
    (hac : DependencyAcyclic (frame G₁ tA) selectStable) :
    DependencyAcyclic (frame (joinedUnion G₁ a G₂ b) (tA.disjointUnion emptySide))
      selectStable := by
  have pT : TestSide (tA.disjointUnion emptySide) (sitesUnion SA SB) σ :=
    TestSide.union pA testSide_emptySide hdis fun _ h => h
  have hsp : Split (tA.disjointUnion emptySide) SA SB :=
    split_disjointUnion pA.loc (testSide_emptySide (σ := σ)).loc
  have noB : ∀ {c d}, ¬ JoinedLinkRight G₁ G₂ (tA.disjointUnion emptySide) a b σ c d := fun h => by
    obtain ⟨k, q, j, p', ℓ, w, t, h1, h2, hrest⟩ := h
    rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega)] at h2
    simp [rayRef_emptySide] at h2
  have keyA : ∀ {c d}, JoinedLinkLeft G₁ (tA.disjointUnion emptySide) a σ c d →
      ∃ v w, (frame G₁ tA).rayRef (2 * (c.1 / 4)) c.2 = some v ∧
        (frame G₁ tA).rayRef (2 * (d.1 / 4) + 1) d.2 = some w ∧ Dual selectStable v w := by
    rintro c d ⟨k, p, j, p', ℓ, w, t, h1, h2, -, rfl, rfl⟩
    rw [RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega)] at h2
    simp only [show 4 * k / 4 = k by omega, show (4 * j + 1) / 4 = j by omega,
      show 2 * j / 2 = j by omega] at h2 ⊢
    exact ⟨_, _, ProofStructure.rayRef_even h1, rayRef_odd h2,
      frame_dual gA.vehicleSide pA h1 h2 (gA.pairwiseUnifiable h1 h2)⟩
  let f : Nat × Nat → Nat × Nat := fun c =>
    (if c.1 % 2 = 1 then 2 * (c.1 / 4) + 1 else 2 * (c.1 / 4), c.2)
  have zone : ∀ (c c₀ : Nat × Nat) (v v₀ : Term signature),
      (frame (joinedUnion G₁ a G₂ b) (tA.disjointUnion emptySide)).rayRef c.1 c.2 = some v →
      (frame (joinedUnion G₁ a G₂ b) (tA.disjointUnion emptySide)).rayRef c₀.1 c₀.2 = some v₀ →
      Dual selectStable v v₀ → c.1 % 4 = 0 ∨ c.1 % 4 = 1 := by
    intro c c₀ v v₀ h h₀ hd
    rcases joinedLink_of_linkedRefs gA.vehicleSide vB hdis pT hsp ⟨v, v₀, h, h₀, hd⟩ with
      H | H | H | H
    · exact .inl H.zone.1
    · exact (noB H).elim
    · exact .inr H.zone.2
    · exact (noB H).elim
  refine SitePartition.acyclic_map f (fun c d v w hc hd hvw => ?_)
    (fun c d h => by simp only [f, h]) (fun c d c₀ d₀ v w v₀ w₀ hc hd hc₀ hd₀ hv hw he => ?_) hac
  · rcases joinedLink_of_linkedRefs gA.vehicleSide vB hdis pT hsp ⟨v, w, hc, hd, hvw⟩ with
      H | H | H | H
    · have z := H.zone
      obtain ⟨v', w', h1, h2, hd'⟩ := keyA H
      refine ⟨v', w', ?_, ?_, hd'⟩
      · simp only [f, show c.1 % 2 ≠ 1 by omega, ↓reduceIte]; exact h1
      · simp only [f, show d.1 % 2 = 1 by omega, ↓reduceIte]; exact h2
    · exact (noB H).elim
    · have z := H.zone
      obtain ⟨v', w', h1, h2, hd'⟩ := keyA H
      refine ⟨w', v', ?_, ?_, hd'.symm⟩
      · simp only [f, show c.1 % 2 = 1 by omega, ↓reduceIte]; exact h2
      · simp only [f, show d.1 % 2 ≠ 1 by omega, ↓reduceIte]; exact h1
    · exact (noB H).elim
  · have z1 := zone c c₀ v v₀ hc hc₀ hv
    have z2 := zone d d₀ w w₀ hd hd₀ hw
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨e1, e2⟩ := he
    refine Prod.ext ?_ e2
    split at e1 <;> split at e1 <;> omega

/-- **The `B` half of the joined frame is acyclic**: every link of
`joinedUnion G₁ a G₂ b ⊎ (∅ ⊎ tB)` is a link of `G₂ ⊎ tB`, relabelled injectively (the joined
star's `B` part shifted back by `starSize G₁ a`), so a cycle would be one of `G₂ ⊎ tB`. No star
needs to be present: an absent one only removes links. -/
theorem dependencyAcyclic_frame_joinedUnion_right (vA : VehicleSide G₁ SA σ)
    (gB : GenericSide G₂ SB σ) (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) (pB : TestSide tB SB σ)
    (hac : DependencyAcyclic (frame G₂ tB) selectStable) :
    DependencyAcyclic (frame (joinedUnion G₁ a G₂ b) (emptySide.disjointUnion tB))
      selectStable := by
  have pT : TestSide (emptySide.disjointUnion tB) (sitesUnion SA SB) σ :=
    TestSide.union testSide_emptySide pB hdis fun _ h => h
  have hsp : Split (emptySide.disjointUnion tB) SA SB :=
    split_disjointUnion (testSide_emptySide (σ := σ)).loc pB.loc
  have noA : ∀ {c d}, ¬ JoinedLinkLeft G₁ (emptySide.disjointUnion tB) a σ c d := fun h => by
    obtain ⟨k, q, j, p', ℓ, w, t, h1, h2, hrest⟩ := h
    rw [RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega)] at h2
    simp [rayRef_emptySide] at h2
  let f : Nat × Nat → Nat × Nat := fun c =>
    if c.1 % 2 = 1 then (2 * (c.1 / 4) + 1, c.2)
    else if c.1 = 4 * a then (2 * b, c.2 - starSize G₁ a)
    else (2 * (c.1 / 4), c.2)
  have keyB : ∀ {c d}, JoinedLinkRight G₁ G₂ (emptySide.disjointUnion tB) a b σ c d →
      (∃ k q, c = joinedRefRight G₁ a b k q ∧ (k = b → q + starSize G₁ a = c.2)) ∧
        d.1 % 4 = 3 ∧
      ∃ v w, (frame G₂ tB).rayRef (f c).1 (f c).2 = some v ∧
        (frame G₂ tB).rayRef (f d).1 (f d).2 = some w ∧ Dual selectStable v w := by
    rintro c d ⟨k, q, j, p', ℓ, w, t, h1, h2, -, rfl, rfl⟩
    rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega)] at h2
    simp only [show (2 * j + 1) / 2 = j by omega] at h2
    refine ⟨⟨k, q, rfl, fun hk => by simp [joinedRefRight, hk]; omega⟩, by simp only; omega, ?_⟩
    have e1 : f (joinedRefRight G₁ a b k q) = (2 * k, q) := by
      unfold joinedRefRight
      split
      · rename_i hk; subst hk
        simp only [f, show 4 * a % 2 ≠ 1 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      · simp only [f, show (4 * k + 2) % 2 ≠ 1 by omega, show 4 * k + 2 ≠ 4 * a by omega,
          show (4 * k + 2) / 4 = k by omega, ↓reduceIte]
    have e2 : f (4 * j + 3, p') = (2 * j + 1, p') := by
      simp only [f, show (4 * j + 3) % 2 = 1 by omega, show (4 * j + 3) / 4 = j by omega,
        ↓reduceIte]
    rw [e1, e2]
    exact ⟨_, _, ProofStructure.rayRef_even h1, rayRef_odd h2,
      frame_dual gB.vehicleSide pB h1 h2 (gB.pairwiseUnifiable h1 h2)⟩
  have zone : ∀ (c c₀ : Nat × Nat) (v v₀ : Term signature),
      (frame (joinedUnion G₁ a G₂ b) (emptySide.disjointUnion tB)).rayRef c.1 c.2 = some v →
      (frame (joinedUnion G₁ a G₂ b) (emptySide.disjointUnion tB)).rayRef c₀.1 c₀.2 = some v₀ →
      Dual selectStable v v₀ →
        (∃ k q, c = joinedRefRight G₁ a b k q ∧ (k = b → q + starSize G₁ a = c.2)) ∨
          c.1 % 4 = 3 := by
    intro c c₀ v v₀ h h₀ hd
    rcases joinedLink_of_linkedRefs vA gB.vehicleSide hdis pT hsp ⟨v, v₀, h, h₀, hd⟩ with
      H | H | H | H
    · exact (noA H).elim
    · exact .inl (keyB H).1
    · exact (noA H).elim
    · exact .inr (keyB H).2.1
  refine SitePartition.acyclic_map f (fun c d v w hc hd hvw => ?_) (fun c d h => by
      obtain ⟨c1, c2⟩ := c; obtain ⟨d1, d2⟩ := d
      simp only at h; subst h
      simp only [f]; split <;> (try split) <;> rfl)
    (fun c d c₀ d₀ v w v₀ w₀ hc hd hc₀ hd₀ hv hw he => ?_) hac
  · rcases joinedLink_of_linkedRefs vA gB.vehicleSide hdis pT hsp ⟨v, w, hc, hd, hvw⟩ with
      H | H | H | H
    · exact (noA H).elim
    · exact (keyB H).2.2
    · exact (noA H).elim
    · obtain ⟨v', w', h1, h2, hd'⟩ := (keyB H).2.2
      exact ⟨w', v', h2, h1, hd'.symm⟩
  · have fpos : ∀ k q, f (joinedRefRight G₁ a b k q) = (2 * k, q) := fun k q => by
      unfold joinedRefRight
      split
      · rename_i hk; subst hk
        simp only [f, show 4 * a % 2 ≠ 1 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      · simp only [f, show (4 * k + 2) % 2 ≠ 1 by omega, show 4 * k + 2 ≠ 4 * a by omega,
          show (4 * k + 2) / 4 = k by omega, ↓reduceIte]
    have f3 : ∀ c : Nat × Nat, c.1 % 4 = 3 → f c = (2 * (c.1 / 4) + 1, c.2) := fun c h => by
      simp only [f, show c.1 % 2 = 1 by omega, ↓reduceIte]
    rcases zone c c₀ v v₀ hc hc₀ hv with ⟨k, q, rfl, -⟩ | z1 <;>
      rcases zone d d₀ w w₀ hd hd₀ hw with ⟨k', q', rfl, -⟩ | z2
    · rw [fpos, fpos] at he
      simp only [Prod.mk.injEq] at he
      obtain ⟨e1, rfl⟩ := he
      obtain rfl : k = k' := by omega
      rfl
    · rw [fpos, f3 _ z2] at he
      simp only [Prod.mk.injEq] at he; omega
    · rw [fpos, f3 _ z1] at he
      simp only [Prod.mk.injEq] at he; omega
    · rw [f3 _ z1, f3 _ z2] at he
      simp only [Prod.mk.injEq] at he
      exact Prod.ext (by omega) he.2

/-- **The joined generic member is orthogonal to every union of tests.** Let `G₁` and `G₂` be
generic sides at disjoint sites, in `𝒰ᵒ`, with their stars `a` and `b` both present, and `tA` and
`tB` test sides in `𝒰ᵒ` orthogonal to `G₁` and to `G₂`. Then `joinedUnion G₁ a G₂ b` is orthogonal
to `tA ⊎ tB`. The generic solution solves their frame (`GenericSide.jointlySolvable`); it is
acyclic by the library's two-sided lemma (`DependencyAcyclic.of_sides`), the halves meeting only at
the joined star (`dependencyAcyclic_frame_joinedUnion_left`,
`dependencyAcyclic_frame_joinedUnion_right`); every star reaches the joined star through its half's
tree. -/
theorem GenericSide.orthogonal_joinedUnion (gA : GenericSide G₁ SA σ) (gB : GenericSide G₂ SB σ)
    (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) (hG₁a : (G₁ a).isSome) (hG₂b : (G₂ b).isSome)
    (uG₁ : Universe SA G₁) (uG₂ : Universe SB G₂) (uA : Universe SA tA) (uB : Universe SB tB)
    (pA : TestSide tA SA σ) (pB : TestSide tB SB σ) (oA : Orthogonal SA G₁ tA)
    (oB : Orthogonal SB G₂ tB) :
    Orthogonal (sitesUnion SA SB) (joinedUnion G₁ a G₂ b) (tA.disjointUnion tB) := by
  let F := joinedUnion G₁ a G₂ b
  let T := tA.disjointUnion tB
  have gF : GenericSide F (sitesUnion SA SB) σ := genericSide_joinedUnion gA gB hdis hG₁a hG₂b
  have pT : TestSide T (sitesUnion SA SB) σ := TestSide.union pA pB hdis fun _ h => h
  have hsp : Split T SA SB := split_disjointUnion pA.loc pB.loc
  have hone : (frame F T).AtMostOnePartner selectStable := frame_atMostOnePartner gF.vehicleSide pT
  obtain ⟨κ, hκ⟩ := gF.jointlySolvable pT
  have hsol : (frame F T).LinksSolvedBySubstitutions selectStable κ :=
    frame_linksSolvedBySubstitutions gF.vehicleSide pT κ (JointlySolvable.solves hκ)
  obtain ⟨NF, hNF⟩ :=
    (universe_joinedUnion (a := a) (b := b) gA.vehicleSide gB.vehicleSide hdis uG₁ uG₂).1.1
  obtain ⟨NA, hNA⟩ := uA.1.1
  obtain ⟨NB, hNB⟩ := uB.1.1
  have hN := ProofStructure.supportBelow_disjointUnion hNF
    (ProofStructure.supportBelow_disjointUnion hNA hNB)
  obtain ⟨acA, reachA⟩ := gA.frame_tree pA oA
  obtain ⟨acB, reachB⟩ := gB.frame_tree pB oB
  -- acyclicity, from the two halves
  let PA : DependencyDart (frame F T) selectStable → Prop := fun t =>
    JoinedLinkLeft G₁ T a σ t.tailRef t.headRef ∨ JoinedLinkLeft G₁ T a σ t.headRef t.tailRef
  have hlinks := fun {c d} (h : (frame F T).LinkedRefs selectStable c d) =>
    joinedLink_of_linkedRefs gA.vehicleSide gB.vehicleSide hdis pT hsp h
  have zA : ∀ t, PA t → (t.tail % 4 = 0 ∨ t.tail % 4 = 1) ∧ (t.head % 4 = 0 ∨ t.head % 4 = 1) :=
    fun t h => by
      rcases h with h | h
      · have := h.zone; exact ⟨.inl this.1, .inr this.2⟩
      · have := h.zone; exact ⟨.inr this.2, .inl this.1⟩
  have zB : ∀ t, ¬ PA t → (t.tail % 4 = 2 ∨ t.tail % 4 = 3 ∨ t.tail = 4 * a) ∧
      (t.head % 4 = 2 ∨ t.head % 4 = 3 ∨ t.head = 4 * a) := fun t h => by
    obtain ⟨v, w, hv, hw, hd⟩ := t.linkedRefs
    rcases hlinks ⟨v, w, hv, hw, hd⟩ with H | H | H | H
    · exact (h (.inl H)).elim
    · have := H.zone
      exact ⟨this.1.elim .inl (fun e => .inr (.inr e)), .inr (.inl this.2)⟩
    · exact (h (.inr H)).elim
    · have := H.zone
      exact ⟨.inr (.inl this.2), this.1.elim .inl (fun e => .inr (.inr e))⟩
  have same : ∀ {Ψ : RawConstellation signature} (t : DependencyDart (frame F T) selectStable),
      (∀ n p, (n = t.tail ∨ n = t.head) → (frame F T).rayRef n p = Ψ.rayRef n p) →
      ∃ t' : DependencyDart Ψ selectStable, t.Same t' := fun {Ψ} t he => by
    obtain ⟨v, w, hv, hw, hd⟩ := t.linkedRefs
    have hv' := (he t.tailRef.1 t.tailRef.2 (.inl rfl)).symm.trans hv
    have hw' := (he t.headRef.1 t.headRef.2 (.inr rfl)).symm.trans hw
    obtain ⟨d, h1, h2⟩ := DependencyDart.exists_of_linked hv' hw' hd
    exact ⟨d, congrArg Prod.fst h1, congrArg Prod.fst h2, congrArg Prod.snd h1,
      congrArg Prod.snd h2⟩
  have hm₁ : ∀ t, PA t →
      ∃ t' : DependencyDart (frame F (tA.disjointUnion emptySide)) selectStable, t.Same t' :=
    fun t h => same t fun n p hn => rayRef_frame_disjointUnion_left (by
      have := zA t h; rcases hn with rfl | rfl <;> omega)
  have hm₂ : ∀ t, ¬ PA t →
      ∃ t' : DependencyDart (frame F (emptySide.disjointUnion tB)) selectStable, t.Same t' :=
    fun t h => same t fun n p hn => rayRef_frame_disjointUnion_right (by
      have := zB t h; rcases hn with rfl | rfl <;> omega)
  have h₁ := dependencyAcyclic_frame_joinedUnion_left (a := a) (b := b) gA gB.vehicleSide hdis pA
    acA
  have h₂ := dependencyAcyclic_frame_joinedUnion_right (a := a) (b := b) gA.vehicleSide gB hdis pB
    acB
  have hmeet : ∀ n m, (n % 4 = 0 ∨ n % 4 = 1) → (n % 4 = 2 ∨ n % 4 = 3 ∨ n = 4 * a) →
      ((frame F T) n).isSome → (m % 4 = 0 ∨ m % 4 = 1) → (m % 4 = 2 ∨ m % 4 = 3 ∨ m = 4 * a) →
      ((frame F T) m).isSome → n = m := fun n m h1 h2 _ h3 h4 _ => by omega
  have hac : DependencyAcyclic (frame F T) selectStable := by
    intro t l w hcl
    by_cases ht : PA t
    · exact DependencyAcyclic.of_sides (P := PA) (P' := fun t => ¬ PA t)
        (Z := fun n => n % 4 = 0 ∨ n % 4 = 1) (Z' := fun n => n % 4 = 2 ∨ n % 4 = 3 ∨ n = 4 * a)
        (fun t => Classical.em _) zA zB hmeet hm₁ hm₂ h₁ h₂ t l w ht hcl
    · exact DependencyAcyclic.of_sides (P := fun t => ¬ PA t) (P' := PA)
        (Z := fun n => n % 4 = 2 ∨ n % 4 = 3 ∨ n = 4 * a) (Z' := fun n => n % 4 = 0 ∨ n % 4 = 1)
        (fun t => (Classical.em (PA t)).symm) zB zA
        (fun n m h1 h2 hn h3 h4 hm => hmeet n m h2 h1 hn h4 h3 hm) hm₂ hm₁ h₂ h₁ t l w ht hcl
  -- every star reaches the joined star
  let gA' : Nat → Nat := fun n => 2 * n - n % 2
  let gB' : Nat → Nat := fun n => if n % 2 = 1 then 2 * n + 1 else if n = 2 * b then 4 * a
    else 2 * n + 2
  have mapA : ∀ i j, (frame G₁ tA).Linked selectStable i j →
      (frame F T).Linked selectStable (gA' i) (gA' j) := by
    have key : ∀ c d, FrameLink G₁ tA σ c d →
        (frame F T).Linked selectStable (gA' c.1) (gA' d.1) := by
      rintro _ _ ⟨ℓ, k, p, k', p', w, t, h1, h2, -, rfl, rfl⟩
      have r1 := rayRef_joinedUnion_leftPayload (a := a) hG₂b h1
      rw [leftPayload_siteRay] at r1
      have r2 : T.rayRef (2 * k') p' = some (siteRay (!σ ℓ) ℓ t) := ProofStructure.rayRef_even h2
      have := frame_linked gF.vehicleSide pT r1 r2 (gF.pairwiseUnifiable r1 r2)
      simp only [gA']
      rwa [show 2 * (2 * k) - 2 * k % 2 = 2 * (2 * k) by omega,
        show 2 * (2 * k' + 1) - (2 * k' + 1) % 2 = 2 * (2 * k') + 1 by omega]
    rintro i j ⟨r, s, hd⟩
    rcases frameLink_of_linkedRefs gA.vehicleSide pA (a := (i, r.index.val))
      (b := (j, s.index.val)) ⟨_, _, r.rayRef_eq, s.rayRef_eq, hd⟩ with H | H
    · exact key _ _ H
    · exact (key _ _ H).symm
  have mapB : ∀ i j, (frame G₂ tB).Linked selectStable i j →
      (frame F T).Linked selectStable (gB' i) (gB' j) := by
    have key : ∀ c d, FrameLink G₂ tB σ c d →
        (frame F T).Linked selectStable (gB' c.1) (gB' d.1) := by
      rintro _ _ ⟨ℓ, k, p, k', p', w, t, h1, h2, -, rfl, rfl⟩
      have r2 : T.rayRef (2 * k' + 1) p' = some (siteRay (!σ ℓ) ℓ t) := rayRef_odd h2
      have e2 : gB' (2 * k' + 1) = 2 * (2 * k' + 1) + 1 := by
        simp only [gB', show (2 * k' + 1) % 2 = 1 by omega, ↓reduceIte]
      by_cases hk : k = b
      · rw [hk] at h1
        have r1 := rayRef_joinedUnion_joined_right (X := G₁) (a := a) hG₁a h1
        rw [rename_siteRay] at r1
        have := frame_linked gF.vehicleSide pT (k := 2 * a) r1 r2 (gF.pairwiseUnifiable r1 r2)
        have e1 : gB' (2 * k) = 2 * (2 * a) := by
          rw [hk]
          simp only [gB', show 2 * b % 2 ≠ 1 by omega, ↓reduceIte]
          omega
        simp only at e1 ⊢
        rwa [e1, e2]
      · have r1 : F.rayRef (2 * k + 1) p = some (siteRay (σ ℓ) ℓ w) :=
          (rayRef_joinedUnion_right hk).trans h1
        have := frame_linked gF.vehicleSide pT r1 r2 (gF.pairwiseUnifiable r1 r2)
        have e1 : gB' (2 * k) = 2 * (2 * k + 1) := by
          simp only [gB', show 2 * k % 2 ≠ 1 by omega, show 2 * k ≠ 2 * b by omega, ↓reduceIte]
          omega
        simp only at e1 ⊢
        rwa [e1, e2]
    rintro i j ⟨r, s, hd⟩
    rcases frameLink_of_linkedRefs gB.vehicleSide pB (a := (i, r.index.val))
      (b := (j, s.index.val)) ⟨_, _, r.rayRef_eq, s.rayRef_eq, hd⟩ with H | H
    · exact key _ _ H
    · exact (key _ _ H).symm
  have oF : ((frame F T) (2 * (2 * a))).isSome := by
    simpa only [RawConstellation.disjointUnion_even] using
      ((isSome_joinedUnion_iff (X := G₁) (Y := G₂) (a := a) (b := b) (2 * a)).mpr
        (.inl ⟨rfl, hG₁a, hG₂b⟩))
  have oA₀ : ((frame G₁ tA) (2 * a)).isSome := by
    simpa only [RawConstellation.disjointUnion_even] using hG₁a
  have oB₀ : ((frame G₂ tB) (2 * b)).isSome := by
    simpa only [RawConstellation.disjointUnion_even] using hG₂b
  have gA₀ : gA' (2 * a) = 2 * (2 * a) := by simp only [gA']; omega
  have gB₀ : gB' (2 * b) = 2 * (2 * a) := by
    simp only [gB', show 2 * b % 2 ≠ 1 by omega, ↓reduceIte]; omega
  have hreach : ∀ o' : (frame F T).Occurrence,
      (frame F T).LinkReach selectStable (2 * (2 * a)) o'.val := by
    intro ⟨o, ho⟩
    show (frame F T).LinkReach selectStable (2 * (2 * a)) o
    simp only [frame, RawConstellation.disjointUnion] at ho
    split at ho
    · rename_i e
      rcases isSome_joinedUnion ho with ⟨hm, -, -⟩ | ⟨e2, hm, h'⟩ | ⟨e2, hm, h'⟩
      · rw [show o = 2 * (2 * a) by omega]; exact .refl
      · have r := RawConstellation.LinkReach.lift gA' mapA (reachA ⟨_, oA₀⟩
          ⟨2 * (o / 2 / 2), by simpa only [RawConstellation.disjointUnion_even] using h'⟩)
        rw [gA₀, show gA' (2 * (o / 2 / 2)) = o by simp only [gA']; omega] at r
        exact r
      · have r := RawConstellation.LinkReach.lift gB' mapB (reachB ⟨_, oB₀⟩
          ⟨2 * (o / 2 / 2), by simpa only [RawConstellation.disjointUnion_even] using h'⟩)
        rw [gB₀, show gB' (2 * (o / 2 / 2)) = o by
          simp only [gB', show 2 * (o / 2 / 2) % 2 ≠ 1 by omega,
            show 2 * (o / 2 / 2) ≠ 2 * b by omega, ↓reduceIte]; omega] at r
        exact r
    · rename_i e
      simp only [T, RawConstellation.disjointUnion] at ho
      split at ho
      · rename_i e2
        have r := RawConstellation.LinkReach.lift gA' mapA (reachA ⟨_, oA₀⟩
          ⟨2 * (o / 2 / 2) + 1, by simpa only [RawConstellation.disjointUnion_odd] using ho⟩)
        rw [gA₀, show gA' (2 * (o / 2 / 2) + 1) = o by simp only [gA']; omega] at r
        exact r
      · rename_i e2
        have r := RawConstellation.LinkReach.lift gB' mapB (reachB ⟨_, oB₀⟩
          ⟨2 * (o / 2 / 2) + 1, by simpa only [RawConstellation.disjointUnion_odd] using ho⟩)
        rw [gB₀, show gB' (2 * (o / 2 / 2) + 1) = o by
          simp only [gB', show (2 * (o / 2 / 2) + 1) % 2 = 1 by omega, ↓reduceIte]; omega] at r
        exact r
  have hsc := singleClass_of_solvedTreeBySubstitutions hN hone hac ⟨⟨_, oF⟩⟩
    (fun o o' => (hreach o).symm.trans (hreach o')) hsol
  exact ⟨⟨⟨⟨_, hN⟩, hone, hsc.finiteClasses⟩, frame_located gF.vehicleSide pT⟩, hsc⟩

/-- **The joined witness against a union of tests**: for twins `W₁` and `W₂` of generic sides `G₁`
and `G₂` at disjoint sites, with the generic stars `a` and `b` both present, halves pairwise
unifiable and jointly solvable against `tA` and `tB` give a pairwise unifiable, jointly solvable
whole (one substitution for the joined star, from the two halves' substitutions on the renamed
variables), and the bridge (`orthogonal_iff_jointlySolvable`) gives one class. -/
theorem orthogonal_joinedUnion {W₁ W₂ : RawConstellation signature} (vW₁ : VehicleSide W₁ SA σ)
    (vW₂ : VehicleSide W₂ SB σ) (gA : GenericSide G₁ SA σ) (gB : GenericSide G₂ SB σ)
    (t₁ : Twin W₁ G₁) (t₂ : Twin W₂ G₂) (hdis : ∀ ℓ, SA ℓ → SB ℓ → False)
    (hG₁a : (G₁ a).isSome) (hG₂b : (G₂ b).isSome) (uG₁ : Universe SA G₁) (uG₂ : Universe SB G₂)
    (uA : Universe SA tA) (uB : Universe SB tB) (pA : TestSide tA SA σ) (pB : TestSide tB SB σ)
    (oA : Orthogonal SA G₁ tA) (oB : Orthogonal SB G₂ tB) (tyA : PairwiseUnifiable W₁ tA σ)
    (tyB : PairwiseUnifiable W₂ tB σ) (cA : JointlySolvable W₁ tA σ)
    (cB : JointlySolvable W₂ tB σ) :
    Orthogonal (sitesUnion SA SB) (joinedUnion W₁ a W₂ b) (tA.disjointUnion tB) := by
  have hW₁a := (t₁.occ a).mpr hG₁a
  have hW₂b := (t₂.occ b).mpr hG₂b
  let T := tA.disjointUnion tB
  have vF := vehicleSide_joinedUnion (a := a) (b := b) vW₁ vW₂ hdis
  have gF := genericSide_joinedUnion (a := a) (b := b) gA gB hdis hG₁a hG₂b
  have tw := twin_joinedUnion (a := a) (b := b) t₁ t₂ vW₁ vW₂ gA.vehicleSide gB.vehicleSide hW₁a
    hW₂b
  have pT : TestSide T (sitesUnion SA SB) σ := TestSide.union pA pB hdis fun _ h => h
  have hsp : Split T SA SB := split_disjointUnion pA.loc pB.loc
  have hGT := GenericSide.orthogonal_joinedUnion (a := a) (b := b) gA gB hdis hG₁a hG₂b uG₁ uG₂ uA
    uB pA pB oA oB
  have hty : PairwiseUnifiable (joinedUnion W₁ a W₂ b) T σ := fun {ℓ m p m' p' w t} hv ht => by
    rcases rayRef_joinedUnion_siteRay vW₁ vW₂ hv with ⟨k, ℓ₁, w₁, h₁, -, e⟩ |
      ⟨k, q, ℓ₁, w₁, h₁, H⟩
    · obtain ⟨-, e2, rfl⟩ := siteRay_inj e
      subst e2
      rcases hsp ht with ⟨-, hm⟩ | ⟨hB, -⟩
      · rw [RawConstellation.rayRef_disjointUnion, ite_eq_left hm] at ht
        exact unifiable_leftPayload a k (tyA h₁ ht)
      · exact (hdis _ (vW₁.rayRef_siteRay h₁).2.1 hB).elim
    · have hℓ : ℓ₁ = ℓ := by
        rcases H with ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ <;> exact (siteRay_inj e).2.1.symm
      subst hℓ
      rcases hsp ht with ⟨hA', -⟩ | ⟨-, hm⟩
      · exact (hdis _ hA' (vW₂.rayRef_siteRay h₁).2.1).elim
      · rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega)] at ht
        rcases H with ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩
        · obtain ⟨-, -, rfl⟩ := siteRay_inj e
          exact unifiable_rename oddVar (· / 2) (fun x => by simp only [oddVar]; omega) (tyB h₁ ht)
        · obtain ⟨-, -, rfl⟩ := siteRay_inj e
          exact tyB h₁ ht
  obtain ⟨κA, hκA⟩ := cA
  obtain ⟨κB, hκB⟩ := cB
  let κ : Nat → Nat → Term signature := fun n =>
    if n % 2 = 1 then
      (if n / 2 % 2 = 0 then κA (2 * (n / 2 / 2) + 1) else κB (2 * (n / 2 / 2) + 1))
    else if n / 2 = 2 * a then
      (fun y => if y % 2 = 0 then κA (2 * a) (y / 2) else κB (2 * b) (y / 2))
    else if n / 2 % 2 = 0 then κA (2 * (n / 2 / 2)) else κB (2 * (n / 2 / 2))
  refine (orthogonal_iff_jointlySolvable vF gF tw pT hGT hty).mpr
    ⟨κ, fun ℓ m p m' p' w t hv ht => ?_⟩
  rcases rayRef_joinedUnion_siteRay vW₁ vW₂ hv with ⟨k, ℓ₁, w₁, h₁, hm, e⟩ |
    ⟨k, q, ℓ₁, w₁, h₁, H⟩
  · obtain ⟨-, e2, rfl⟩ := siteRay_inj e
    subst e2 hm
    rcases hsp ht with ⟨-, hm'⟩ | ⟨hB, -⟩
    · obtain ⟨j, rfl⟩ : ∃ j, m' = 2 * j := ⟨m' / 2, by omega⟩
      rw [RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega),
        show 2 * j / 2 = j by omega] at ht
      have eq := hκA _ _ _ _ _ _ _ h₁ ht
      have r : κ (2 * (2 * j) + 1) = κA (2 * j + 1) := by
        simp only [κ, show (2 * (2 * j) + 1) % 2 = 1 by omega,
          show (2 * (2 * j) + 1) / 2 % 2 = 0 by omega, show (2 * (2 * j) + 1) / 2 / 2 = j by omega,
          ↓reduceIte]
      rw [r, ← eq]
      by_cases hk : k = a
      · subst hk
        simp only [κ, leftPayload, show 2 * (2 * k) % 2 ≠ 1 by omega,
          show 2 * (2 * k) / 2 = 2 * k by omega, ↓reduceIte, Term.subst_rename]
        congr 1; funext x
        simp only [evenVar, show 2 * x % 2 = 0 by omega, show 2 * x / 2 = x by omega, ↓reduceIte]
      · simp only [κ, leftPayload, hk, show 2 * (2 * k) % 2 ≠ 1 by omega,
          show 2 * (2 * k) / 2 = 2 * k by omega, show 2 * k ≠ 2 * a by omega,
          show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega, ↓reduceIte]
    · exact (hdis _ (vW₁.rayRef_siteRay h₁).2.1 hB).elim
  · have hℓ : ℓ₁ = ℓ := by
      rcases H with ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ <;> exact (siteRay_inj e).2.1.symm
    subst hℓ
    rcases hsp ht with ⟨hA', -⟩ | ⟨-, hm'⟩
    · exact (hdis _ hA' (vW₂.rayRef_siteRay h₁).2.1).elim
    · obtain ⟨j, rfl⟩ : ∃ j, m' = 2 * j + 1 := ⟨m' / 2, by omega⟩
      rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega),
        show (2 * j + 1) / 2 = j by omega] at ht
      have eq := hκB _ _ _ _ _ _ _ h₁ ht
      have r : κ (2 * (2 * j + 1) + 1) = κB (2 * j + 1) := by
        simp only [κ, show (2 * (2 * j + 1) + 1) % 2 = 1 by omega,
          show ¬ ((2 * (2 * j + 1) + 1) / 2 % 2 = 0) by omega,
          show (2 * (2 * j + 1) + 1) / 2 / 2 = j by omega, ↓reduceIte]
      rw [r, ← eq]
      rcases H with ⟨rfl, rfl, -, e⟩ | ⟨hk, rfl, -, e⟩
      · obtain ⟨-, -, rfl⟩ := siteRay_inj e
        simp only [κ, show 2 * (2 * a) % 2 ≠ 1 by omega, show 2 * (2 * a) / 2 = 2 * a by omega,
          ↓reduceIte, Term.subst_rename]
        congr 1; funext x
        simp only [oddVar, show (2 * x + 1) % 2 ≠ 0 by omega, show (2 * x + 1) / 2 = x by omega,
          ↓reduceIte]
      · obtain ⟨-, -, rfl⟩ := siteRay_inj e
        simp only [κ, show 2 * (2 * k + 1) % 2 ≠ 1 by omega,
          show 2 * (2 * k + 1) / 2 = 2 * k + 1 by omega, show 2 * k + 1 ≠ 2 * a by omega,
          show ¬ ((2 * k + 1) % 2 = 0) by omega, show (2 * k + 1) / 2 = k by omega, ↓reduceIte]

end ParGlue

/-! ## The `⅋` step -/

section ParStep

variable {MA MB : PreBehaviour signature} {SA SB : StableSite → Prop} {σ : StableSite → Bool}
  {WA WB : RawConstellation signature → RawConstellation signature → Prop}

/-- **The witnesses of `A ⅋ B`**: a witness of `A` and one of `B` with one star of each joined, and
the same join of their twins, at two stars present in the twins. Any two present stars are
allowed (different partitions). -/
def ParWitness (WA WB : RawConstellation signature → RawConstellation signature → Prop)
    (W G : RawConstellation signature) : Prop :=
  ∃ W₁ G₁ W₂ G₂ a b, WA W₁ G₁ ∧ WB W₂ G₂ ∧ (G₁ a).isSome ∧ (G₂ b).isSome ∧
    W = joinedUnion W₁ a W₂ b ∧ G = joinedUnion G₁ a G₂ b

/-- **A payload change is pairwise unifiable against every test side** orthogonal to it and to
its generic twin: at the changed ray by forcing (`unifiable_of_payloadChange`), elsewhere as the
generic side. -/
theorem pairwiseUnifiable_of_payloadChange {X G T : RawConstellation signature}
    {S : StableSite → Prop} {k p : Nat} {ℓ : StableSite} {w : Term signature}
    (gG : GenericSide G S σ) (pT : TestSide T S σ) (oGT : Orthogonal S G T)
    (vX : VehicleSide X S σ) (o : PayloadChange X G σ k p ℓ w) (oXT : Orthogonal S X T) :
    PairwiseUnifiable X T σ := fun {ℓ' k' p' k'' p'' w' t} hx ht => by
  by_cases e : (k', p') = (k, p)
  · simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [o.changed] at hx
    obtain ⟨-, rfl, rfl⟩ := siteRay_inj (Option.some.inj hx)
    exact unifiable_of_payloadChange gG pT oGT vX o oXT ht
  · rw [o.other k' p' e] at hx
    exact gG.pairwiseUnifiable hx ht

/-- **A join of members, each a twin of a generic member pairwise unifiable against every test,
is a member of `A ⅋ B`**, the joined stars `a` and `b` being present in the generic members. -/
theorem joinedUnion_mem_par (hA : Interface MA SA σ WA) (hB : Interface MB SB σ WB)
    (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) {W₁ G₁ W₂ G₂ : RawConstellation signature} {a b : Nat}
    (mG₁ : MA G₁) (gA : GenericSide G₁ SA σ) (mW₁ : MA W₁) (vW₁ : VehicleSide W₁ SA σ)
    (t₁ : Twin W₁ G₁) (ty₁ : ∀ tA, neg SA MA tA → PairwiseUnifiable W₁ tA σ)
    (mG₂ : MB G₂) (gB : GenericSide G₂ SB σ) (mW₂ : MB W₂) (vW₂ : VehicleSide W₂ SB σ)
    (t₂ : Twin W₂ G₂) (ty₂ : ∀ tB, neg SB MB tB → PairwiseUnifiable W₂ tB σ)
    (hG₁a : (G₁ a).isSome) (hG₂b : (G₂ b).isSome) :
    par SA SB MA MB (joinedUnion W₁ a W₂ b) := by
  have uF := universe_joinedUnion (a := a) (b := b) vW₁ vW₂ hdis (hA.inUniverse _ mW₁)
    (hB.inUniverse _ mW₂)
  refine ⟨uF, fun Y hY => (hY.2 _ ⟨uF, fun X hX => ?_⟩).symm⟩
  obtain ⟨tA, tB, htA, htB, rfl⟩ := hX
  have pA := (hA.test_facts htA).1
  have pB := (hB.test_facts htB).1
  have oA := htA.2 _ mG₁
  have oB := htB.2 _ mG₂
  exact (orthogonal_joinedUnion vW₁ vW₂ gA gB t₁ t₂ hdis hG₁a hG₂b (hA.inUniverse _ mG₁)
    (hB.inUniverse _ mG₂) htA.1 htB.1 pA pB oA oB (ty₁ _ htA) (ty₂ _ htB)
    ((orthogonal_iff_jointlySolvable vW₁ gA t₁ pA oA (ty₁ _ htA)).mp (htA.2 _ mW₁))
    ((orthogonal_iff_jointlySolvable vW₂ gB t₂ pB oB (ty₂ _ htB)).mp (htB.2 _ mW₂))).symm

/-- **A generic side at nonempty sites has a star.** -/
theorem GenericSide.exists_isSome {G : RawConstellation signature} {S : StableSite → Prop}
    (g : GenericSide G S σ) (ne : ∃ ℓ, S ℓ) : ∃ a, (G a).isSome := by
  obtain ⟨ℓ, hℓ⟩ := ne
  obtain ⟨k, p, v, h⟩ := g.cover ℓ hℓ
  exact ⟨k, RawConstellation.isSome_of_rayRef h⟩

/-- **The `⅋` step.** Interfaces of `A` at `SA` and of `B` at `SB`, on disjoint nonempty sites,
give one of `A ⅋ B = (¬A ⊗ ¬B)^⊥` at `SA ∪ SB` (in `𝒰ᵒ`), whose witnesses are joins of
witnesses at any two stars present in their generic twins (`ParWitness`); the nonempty sites give
such stars. Generic in `A` and `B`. -/
theorem Interface.par (hA : Interface MA SA σ WA) (hB : Interface MB SB σ WB)
    (hdis : ∀ ℓ, SA ℓ → SB ℓ → False) (neA : ∃ ℓ, SA ℓ) (neB : ∃ ℓ, SB ℓ) :
    Interface (LocalisedStellar.par SA SB MA MB) (sitesUnion SA SB) σ (ParWitness WA WB) := by
  have genTy : ∀ {M : PreBehaviour signature} {S : StableSite → Prop}
      {G : RawConstellation signature}, GenericSide G S σ → ∀ T, neg S M T →
        PairwiseUnifiable G T σ := fun g _ _ => g.pairwiseUnifiable
  refine ⟨fun Φ h => h.1, ?_, fun {W G} hw => ?_, fun {W G} hw => ?_, fun {W G} hw => ?_⟩
  · obtain ⟨G₁, h₁⟩ := hA.base
    obtain ⟨G₂, h₂⟩ := hB.base
    obtain ⟨a, ha⟩ := (hA.generic h₁).2.exists_isSome neA
    obtain ⟨b, hb⟩ := (hB.generic h₂).2.exists_isSome neB
    exact ⟨_, _, _, _, _, _, _, h₁, h₂, ha, hb, rfl, rfl⟩
  · obtain ⟨W₁, G₁, W₂, G₂, a, b, h₁, h₂, ha, hb, rfl, rfl⟩ := hw
    obtain ⟨mG₁, gG₁⟩ := hA.generic h₁
    obtain ⟨mG₂, gG₂⟩ := hB.generic h₂
    exact ⟨joinedUnion_mem_par hA hB hdis mG₁ gG₁ mG₁ gG₁.vehicleSide Twin.refl (genTy gG₁) mG₂
      gG₂ mG₂ gG₂.vehicleSide Twin.refl (genTy gG₂) ha hb,
      genericSide_joinedUnion gG₁ gG₂ hdis ha hb⟩
  · obtain ⟨W₁, G₁, W₂, G₂, a, b, h₁, h₂, ha, hb, rfl, rfl⟩ := hw
    obtain ⟨mG₁, gG₁⟩ := hA.generic h₁
    obtain ⟨mG₂, gG₂⟩ := hB.generic h₂
    obtain ⟨mW₁, vW₁, t₁⟩ := hA.member h₁
    obtain ⟨mW₂, vW₂, t₂⟩ := hB.member h₂
    exact ⟨joinedUnion_mem_par hA hB hdis mG₁ gG₁ mW₁ vW₁ t₁
      (fun _ h => ((hA.test_facts h).2.2 h₁).1) mG₂ gG₂ mW₂ vW₂ t₂
      (fun _ h => ((hB.test_facts h).2.2 h₂).1) ha hb, vehicleSide_joinedUnion vW₁ vW₂ hdis,
      twin_joinedUnion t₁ t₂ vW₁ vW₂ gG₁.vehicleSide gG₂.vehicleSide ((t₁.occ a).mpr ha)
        ((t₂.occ b).mpr hb)⟩
  · obtain ⟨W₁, G₁, W₂, G₂, a, b, h₁, h₂, ha, hb, rfl, rfl⟩ := hw
    obtain ⟨mG₁, gG₁⟩ := hA.generic h₁
    obtain ⟨mG₂, gG₂⟩ := hB.generic h₂
    obtain ⟨mW₁, vW₁, t₁⟩ := hA.member h₁
    obtain ⟨mW₂, vW₂, t₂⟩ := hB.member h₂
    intro n p ℓ w hv
    rcases rayRef_joinedUnion_siteRay vW₁ vW₂ hv with ⟨k, ℓ₁, w₁, h₁', rfl, e⟩ |
      ⟨k, q, ℓ₁, w₁, h₂', H⟩
    · obtain ⟨-, e2, rfl⟩ := siteRay_inj e
      subst e2
      obtain ⟨X, mX, vX, oX⟩ := hA.payloadChange h₁ h₁'
      have tyX : ∀ tA, neg SA MA tA → PairwiseUnifiable X tA σ := fun tA h =>
        pairwiseUnifiable_of_payloadChange gG₁ (hA.test_facts h).1 (h.2 _ mG₁) vX oX (h.2 _ mX)
      exact ⟨joinedUnion X a G₂ b, joinedUnion_mem_par hA hB hdis mG₁ gG₁ mX vX oX.twin tyX mG₂
        gG₂ mG₂ gG₂.vehicleSide Twin.refl (genTy gG₂) ha hb,
        vehicleSide_joinedUnion vX gG₂.vehicleSide hdis,
        payloadChange_joinedUnion_left oX vX gG₁.vehicleSide ha hb⟩
    · have hℓ : ℓ₁ = ℓ := by
        rcases H with ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩ <;> exact (siteRay_inj e).2.1.symm
      subst hℓ
      obtain ⟨X, mX, vX, oX⟩ := hB.payloadChange h₂ h₂'
      have tyX : ∀ tB, neg SB MB tB → PairwiseUnifiable X tB σ := fun tB h =>
        pairwiseUnifiable_of_payloadChange gG₂ (hB.test_facts h).1 (h.2 _ mG₂) vX oX (h.2 _ mX)
      have hsz := t₁.starSize_eq (a := a) vW₁ gG₁.vehicleSide
      refine ⟨joinedUnion G₁ a X b, joinedUnion_mem_par hA hB hdis mG₁ gG₁ mG₁ gG₁.vehicleSide
        Twin.refl (genTy gG₁) mG₂ gG₂ mX vX oX.twin tyX ha hb,
        vehicleSide_joinedUnion gG₁.vehicleSide vX hdis, ?_⟩
      have o := payloadChange_joinedUnion_right (X := G₁) (a := a) oX ha hb
      rcases H with ⟨rfl, rfl, rfl, e⟩ | ⟨hk, rfl, rfl, e⟩
      · obtain ⟨-, -, rfl⟩ := siteRay_inj e
        simp only [↓reduceIte] at o
        rw [hsz]; exact o
      · obtain ⟨-, -, rfl⟩ := siteRay_inj e
        simp only [hk, ↓reduceIte] at o
        exact o

end ParStep

/-! ## The interface of every formula -/

section Families

/-- **The witness family of `C` at `w`**: one-ray members at the atoms, unions at `⊗`, joins at
`⅋`. -/
def FormulaWitness :
    Formula → SequentVertex → RawConstellation signature → RawConstellation signature → Prop
  | .atom i, w => AtomWitness (interp (.atom i) w) true (.address w)
  | .negAtom i, w => AtomWitness (interp (.negAtom i) w) false (.address w)
  | .tensor a b, w =>
      TensorWitness (FormulaWitness a (child w .left)) (FormulaWitness b (child w .right))
  | .par a b, w => ParWitness (FormulaWitness a (child w .left)) (FormulaWitness b (child w .right))

/-- **Every formula has an interface** at its sites, over its witness family, for every sign map
with the leaf signs: the atoms', and the `⊗` and `⅋` steps on its children, whose sites are
apart and nonempty. -/
theorem interface_interp_of_hasLeafSigns {σ : StableSite → Bool} :
    ∀ (C : Formula) (w : SequentVertex), HasLeafSigns σ C w →
      Interface (interp C w) (formulaSites C w) σ (FormulaWitness C w)
  | .atom i, w, h => interface_atom i w h
  | .negAtom i, w, h => interface_negAtom i w h
  | .tensor a b, w, ⟨ha, hb⟩ =>
      Interface.tensor (interface_interp_of_hasLeafSigns a _ ha)
        (interface_interp_of_hasLeafSigns b _ hb) (formulaSites_apart a b w)
  | .par a b, w, ⟨ha, hb⟩ =>
      Interface.par (interface_interp_of_hasLeafSigns a _ ha)
        (interface_interp_of_hasLeafSigns b _ hb) (formulaSites_apart a b w)
        (SitePartition.formulaSites_nonempty a _) (SitePartition.formulaSites_nonempty b _)

/-- **The interface of `⟦C⟧ᵒ_w`**, with the leaf signs of `C`. -/
theorem interface_interp (C : Formula) (w : SequentVertex) :
    Interface (interp C w) (formulaSites C w) (leafSign C w) (FormulaWitness C w) :=
  interface_interp_of_hasLeafSigns C w (hasLeafSigns_of_agree _ C w fun _ _ => rfl)

/-- **Every witness has a ray at every site**, being a twin of a generic member. -/
theorem Interface.witness_cover {M : PreBehaviour signature} {S : StableSite → Prop}
    {σ : StableSite → Bool}
    {Wit : RawConstellation signature → RawConstellation signature → Prop}
    (hI : Interface M S σ Wit) {W G : RawConstellation signature} (hw : Wit W G) {ℓ : StableSite}
    (hℓ : S ℓ) : ∃ k p w, W.rayRef k p = some (siteRay (σ ℓ) ℓ w) := by
  obtain ⟨-, gG⟩ := hI.generic hw
  obtain ⟨-, -, tw⟩ := hI.member hw
  obtain ⟨k, p, v, h⟩ := gG.cover ℓ hℓ
  obtain ⟨w, h'⟩ := tw.bwd h
  exact ⟨k, p, w, h'⟩

end Families

/-! ## Witnesses with prescribed ground payloads at the negative leaves -/

section Witness

variable (g : StableSite → Term signature)

/-- **The pattern of a witness payload at a leaf with the literal `L`**: `i·y`, `y` a variable,
at `Xᵢ`; the prescribed `i·g ℓ` at `Xᵢ^⊥`. -/
def PayloadPattern (ℓ : StableSite) : Formula → Term signature → Prop
  | .atom i, x => ∃ y, x = dot (indexTerm i) (.var y)
  | .negAtom i, x => x = dot (indexTerm i) (g ℓ)
  | _, _ => False

/-- **Every ray of `W` is at a leaf of `C`, with its literal's pattern.** -/
def Patterned (C : Formula) (w : SequentVertex) (W : RawConstellation signature) : Prop :=
  ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {x : Term signature},
    W.rayRef k p = some (siteRay b ℓ x) → ∃ L v, LiteralAt C w ℓ L v ∧ PayloadPattern g ℓ L x

variable {g}

/-- **A renaming keeps the pattern**: it renames the variable, and leaves `i·g ℓ` alone. -/
theorem payloadPattern_rename (hg : ∀ ℓ, Term.Ground (g ℓ)) (f : Nat → Nat) :
    ∀ {ℓ : StableSite} {L : Formula} {x : Term signature}, PayloadPattern g ℓ L x →
      PayloadPattern g ℓ L (Term.rename f x)
  | _, .atom i, _, ⟨y, e⟩ => ⟨f y, by rw [e, rename_dot_indexTerm]; rfl⟩
  | ℓ, .negAtom i, _, e => by
      rw [e]; exact rename_eq_self_of_ground (ground_dot_indexTerm i (hg ℓ))
  | _, .tensor _ _, _, h => h.elim
  | _, .par _ _, _, h => h.elim

theorem payloadPattern_leftPayload (hg : ∀ ℓ, Term.Ground (g ℓ)) (a k : Nat) {ℓ : StableSite}
    {L : Formula} {x : Term signature} (h : PayloadPattern g ℓ L x) :
    PayloadPattern g ℓ L (leftPayload a k x) := by
  unfold leftPayload
  split
  · exact payloadPattern_rename hg _ h
  · exact h

/-- **A witness of `C` with every negative leaf carrying its prescribed ground payload**, in the
family `FormulaWitness`, by induction on `C`: one-ray members at the atoms, the union at `⊗`, a
join at `⅋`, at stars present in the generic twins. -/
theorem exists_formulaWitness_patterned {σ : StableSite → Bool}
    (hg : ∀ ℓ, Term.Ground (g ℓ)) (hgp : ∀ ℓ, PlainTerm (g ℓ)) :
    ∀ (C : Formula) (w : SequentVertex), HasLeafSigns σ C w →
      ∃ W G, FormulaWitness C w W G ∧ Patterned g C w W
  | .atom i, w, _ => by
      refine ⟨oneRay true (.address w) (dot (indexTerm i) X), oneRay true (.address w) X,
        ⟨rfl, _, plainTerm_indexX i, generators_mem _ (.inr rfl), rfl⟩, fun {k p b ℓ x} h => ?_⟩
      obtain ⟨-, -, e⟩ := rayRef_ofList_unaryStar h
      obtain ⟨-, rfl, rfl⟩ := siteRay_inj e
      exact ⟨_, _, ⟨rfl, rfl, rfl⟩, 0, rfl⟩
  | .negAtom i, w, _ => by
      refine ⟨oneRay false (.address w) (dot (indexTerm i) (g (.address w))),
        oneRay false (.address w) X,
        ⟨rfl, _, plainTerm_dot_indexTerm i (hgp _),
          oneRay_test (plainTerm_dot_indexTerm i (hgp _))
            ⟨Term.var, fun _ => g (.address w), by
              rw [subst_eq_self_of_ground (ground_dot_indexTerm i (hg _)), subst_indexX]⟩, rfl⟩,
        fun {k p b ℓ x} h => ?_⟩
      obtain ⟨-, -, e⟩ := rayRef_ofList_unaryStar h
      obtain ⟨-, rfl, rfl⟩ := siteRay_inj e
      exact ⟨_, _, ⟨rfl, rfl, rfl⟩, rfl⟩
  | .tensor a b, w, ⟨ha, hb⟩ => by
      obtain ⟨W₁, G₁, hw₁, p₁⟩ := exists_formulaWitness_patterned hg hgp a _ ha
      obtain ⟨W₂, G₂, hw₂, p₂⟩ := exists_formulaWitness_patterned hg hgp b _ hb
      refine ⟨_, _, ⟨W₁, G₁, W₂, G₂, hw₁, hw₂, rfl, rfl⟩, fun {k p b' ℓ x} h => ?_⟩
      rw [RawConstellation.rayRef_disjointUnion] at h
      split at h
      · obtain ⟨L, v, hl, hr⟩ := p₁ h
        exact ⟨L, v, .inl hl, hr⟩
      · obtain ⟨L, v, hl, hr⟩ := p₂ h
        exact ⟨L, v, .inr hl, hr⟩
  | .par a b, w, ⟨ha, hb⟩ => by
      obtain ⟨W₁, G₁, hw₁, p₁⟩ := exists_formulaWitness_patterned hg hgp a _ ha
      obtain ⟨W₂, G₂, hw₂, p₂⟩ := exists_formulaWitness_patterned hg hgp b _ hb
      have Ia := interface_interp_of_hasLeafSigns a _ ha
      have Ib := interface_interp_of_hasLeafSigns b _ hb
      obtain ⟨a', ha'⟩ :=
        (Ia.generic hw₁).2.exists_isSome (SitePartition.formulaSites_nonempty a _)
      obtain ⟨b', hb'⟩ :=
        (Ib.generic hw₂).2.exists_isSome (SitePartition.formulaSites_nonempty b _)
      refine ⟨_, _, ⟨W₁, G₁, W₂, G₂, a', b', hw₁, hw₂, ha', hb', rfl, rfl⟩,
        fun {k p bb ℓ x} h => ?_⟩
      rcases rayRef_joinedUnion_siteRay (Ia.member hw₁).2.1 (Ib.member hw₂).2.1 h with
        ⟨k₁, ℓ₁, w₁, h₁, -, e⟩ | ⟨k₂, q, ℓ₂, w₂, h₂, ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩⟩
      · obtain ⟨-, rfl, rfl⟩ := siteRay_inj e
        obtain ⟨L, v, hl, hr⟩ := p₁ h₁
        exact ⟨L, v, .inl hl, payloadPattern_leftPayload hg _ _ hr⟩
      · obtain ⟨-, rfl, rfl⟩ := siteRay_inj e
        obtain ⟨L, v, hl, hr⟩ := p₂ h₂
        exact ⟨L, v, .inr hl, payloadPattern_rename hg _ hr⟩
      · obtain ⟨-, rfl, rfl⟩ := siteRay_inj e
        obtain ⟨L, v, hl, hr⟩ := p₂ h₂
        exact ⟨L, v, .inr hl, hr⟩

end Witness

/-! ## Freedom of a test at its negative leaves -/

section Free

variable (g : StableSite → Term signature)

/-- **The value a solution gives a test's ray at a leaf with the literal `L`**: some `i·r` at
`Xᵢ`, exactly the prescribed `i·g ℓ` at `Xᵢ^⊥`. -/
def PayloadValue (ℓ : StableSite) : Formula → Term signature → Prop
  | .atom i, u => ∃ r, u = dot (indexTerm i) r
  | .negAtom i, u => u = dot (indexTerm i) (g ℓ)
  | _, _ => False

variable {g}

/-- **A substitution sends a pattern to a value.** -/
theorem payloadValue_of_payloadPattern (hg : ∀ ℓ, Term.Ground (g ℓ)) (θ : Nat → Term signature) :
    ∀ {ℓ : StableSite} {L : Formula} {x : Term signature}, PayloadPattern g ℓ L x →
      PayloadValue g ℓ L (Term.subst θ x)
  | _, .atom i, _, ⟨y, e⟩ => ⟨θ y, by rw [e, subst_dot, subst_indexTerm]; rfl⟩
  | ℓ, .negAtom i, _, e => by
      rw [e]; exact subst_eq_self_of_ground (ground_dot_indexTerm i (hg ℓ)) θ
  | _, .tensor _ _, _, h => h.elim
  | _, .par _ _, _, h => h.elim

/-- **Freedom of a test at its negative leaves.** For a test `T` of `C` at `w` and any ground
plain payloads `g`, one substitution per star of `T` (`κ k` for the star `k`) sends every ray of
`T` of the test sign at a leaf `ℓ` with the literal `L` to `PayloadValue g ℓ L`: `i·g ℓ` at
`Xᵢ^⊥`, some `i·r` at `Xᵢ`. From the witness of `exists_formulaWitness_patterned` and the joint
clause of `Interface.test_facts`. -/
theorem tests_free (C : Formula) (w : SequentVertex) {T : RawConstellation signature}
    (hT : tests C w T) (hg : ∀ ℓ, Term.Ground (g ℓ)) (hgp : ∀ ℓ, PlainTerm (g ℓ)) :
    ∃ κ : Nat → Nat → Term signature, ∀ {k p : Nat} {ℓ : StableSite} {t : Term signature},
      T.rayRef k p = some (siteRay (!leafSign C w ℓ) ℓ t) →
        ∃ L v, LiteralAt C w ℓ L v ∧ PayloadValue g ℓ L (Term.subst (κ k) t) := by
  have hp : HasLeafSigns (leafSign C w) C w := hasLeafSigns_of_agree _ C w fun _ _ => rfl
  have I := interface_interp C w
  obtain ⟨W, G, hw, hpat⟩ := exists_formulaWitness_patterned hg hgp C w hp
  have hts := I.test_facts hT
  obtain ⟨-, κ, hκ⟩ := hts.2.2 hw
  refine ⟨fun k => κ (2 * k + 1), fun {k p ℓ t} ht => ?_⟩
  have hℓ : formulaSites C w ℓ := (hts.1.loc.rayRef_siteRay ht).2
  obtain ⟨k₀, p₀, w₀, h₀⟩ := I.witness_cover hw hℓ
  obtain ⟨L, v, hl, hr⟩ := hpat h₀
  refine ⟨L, v, hl, ?_⟩
  rw [← hκ ℓ k₀ p₀ k p w₀ t h₀ ht]
  exact payloadValue_of_payloadPattern hg _ hr

/-- **The plain part of `a·b`** is `(plain part of a)·(plain part of b)`. -/
theorem plainPart_dot (a b : Term signature) :
    plainPart (dot a b) = dot (plainPart a) (plainPart b) := by
  show Term.app (.plain 1) (fun i => plainPart (if i.val = 0 then a else b)) = _
  unfold dot
  congr 1
  funext i
  split <;> rfl

/-- **The ground plain part after a substitution**: for a plain `t`, the ground plain part of
`t[θ]` is `t` under the ground plain part of `θ`. -/
theorem subst_groundPlainPart {t : Term signature} (ht : PlainTerm t) (θ : Nat → Term signature) :
    Term.subst (fun x => groundPlainPart (θ x)) t = groundPlainPart (Term.subst θ t) := by
  unfold groundPlainPart
  rw [plainPart_subst ht, SourceDualDescent.subst_subst]

/-- **The ground plain part of a value is a value.** -/
theorem payloadValue_groundPlainPart :
    ∀ {ℓ : StableSite} {L : Formula} {u : Term signature}, PayloadValue g ℓ L u →
      (∀ ℓ, Term.Ground (g ℓ)) → (∀ ℓ, PlainTerm (g ℓ)) →
        PayloadValue g ℓ L (groundPlainPart u)
  | _, .atom i, _, ⟨r, e⟩, _, _ => ⟨groundPlainPart r, by
      rw [e]
      unfold groundPlainPart
      rw [plainPart_dot, plainPart_of_plain (plainTerm_indexTerm i), subst_dot, subst_indexTerm]⟩
  | ℓ, .negAtom i, _, e, hg, hgp => by
      rw [e]
      unfold groundPlainPart
      rw [plainPart_of_plain (plainTerm_dot_indexTerm i (hgp ℓ))]
      exact subst_eq_self_of_ground (ground_dot_indexTerm i (hg ℓ)) _
  | _, .tensor _ _, _, h, _, _ => h.elim
  | _, .par _ _, _, h, _, _ => h.elim

/-- **Freedom with ground plain values**: as `tests_free`, with every value of a ray of the test
sign ground and plain, so that a value at a positive leaf is again admissible at its dual leaf. -/
theorem tests_free_ground (C : Formula) (w : SequentVertex) {T : RawConstellation signature}
    (hT : tests C w T) (hg : ∀ ℓ, Term.Ground (g ℓ)) (hgp : ∀ ℓ, PlainTerm (g ℓ)) :
    ∃ κ : Nat → Nat → Term signature, ∀ {k p : Nat} {ℓ : StableSite} {t : Term signature},
      T.rayRef k p = some (siteRay (!leafSign C w ℓ) ℓ t) →
        ∃ L v, LiteralAt C w ℓ L v ∧ PayloadValue g ℓ L (Term.subst (κ k) t) ∧
          Term.Ground (Term.subst (κ k) t) ∧ PlainTerm (Term.subst (κ k) t) := by
  obtain ⟨κ, hκ⟩ := tests_free C w hT hg hgp
  refine ⟨fun k x => groundPlainPart (κ k x), fun {k p ℓ t} ht => ?_⟩
  have pt : PlainTerm t := (((interface_interp C w).test_facts hT).1.loc.rayRef_siteRay ht).1
  obtain ⟨L, v, hl, hr⟩ := hκ ht
  rw [subst_groundPlainPart pt]
  exact ⟨L, v, hl, payloadValue_groundPlainPart hr hg hgp, ground_groundPlainPart _,
    plainTerm_groundPlainPart _⟩

end Free

end TranscendentalSyntax.MLL.LocalisedStellar
