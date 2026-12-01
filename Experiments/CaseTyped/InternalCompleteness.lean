import Experiments.CaseTyped.CoPoints

/-!
# R_c⁺: internal completeness, the members of a type and of an arrow's sequent (IC3, IC6)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is IC3 and IC6 of the R_c⁺ Lean plan
(issuecomment-7284732686, §3, "Internal completeness": "IC3, G1 and IC5: the members are T_τ, with
generic, partial and correlated points"; "IC6: (TS-H4) = (J-H6), by the tree lemma, as in VH's
completion, at case-typed sites, where F3's bundle hypotheses hold"), with the separating lemma that
the review of #484 asked for (P2). It proves the targets `typeMembers` and `memberIffExhaustive` of
`CaseTyped.Targets`, on the generated types (`genSignature`). Theorem 2 and the equality of points
(IC5, IC4) are in `CaseTyped.PointBiorthogonals`, which imports this module.

**What it proves.**
- *Exactly two co-points* (`not_equivC_empty_discard`, `coPoints_two_classes`; the review of #484,
  P2, its hand witness): `∅` and `ε = [+o(X)]` are not `≃_c` at `{o : τ}`, `τ` inhabited. The empty
  interface test separates them: `∅ ⊎ ∅` has no star, so no diagram (`not_pSh_empty_empty`), and
  `ε ⊎ ∅` is `ε`'s one star, whose ray has no partner, one class (`psh_discardStar_empty`). So every
  co-point of a generated type is `≃_c` to exactly one of `∅` and `ε` (with `copoints_holds`).
- *IC5, literally* (`point_of_psh_empty_discard`, `point_of_membersOf_testsOf_points`; TFa record
  7230024791 §3): a member at `{o : τ}` that passes `∅` and `ε` is one star with one `−` ray at `o`,
  up to pads, so `~E` to a point of `T_τ` (`erasedEquivalent_unaryStar_of_single`). Against `ε`, a
  `+` ray would leave the pair with no link, since an internal link fails H3_c against `ε`
  (`not_h3c_of_internalLink`), and `ε`'s star would make a second class
  (`not_shadowClassCount_one_of_noLink`); against `∅`, with no link, every star is a class of its
  own: one star; against `ε` again, that star needs a `−` ray, and H3_c (iii) leaves one. Over any
  sort signature; `∅` and `ε` are tests of every set of points (`testsOf_empty_of_points`,
  `testsOf_discard_of_points`), so every member of the biorthogonal of a set of points is a point.
- *IC3* (`typeMembers_holds`): (⇒) by IC5 literally, `∅` and `ε` being tests of the closed points;
  (⇐) every point of `T_τ` passes every co-point (`psh_point_coPoint`): a co-point is `∅` or an
  exhaustive family of consumers up to `~E` (`shape_of_coPoints`), and a closed instance of the
  point's payload (`exists_value_of_inT`) is an instance of a guard, which then unifies with the
  payload. Generic, partial and correlated points are included.
- *The arrows' sequent*: its sites, signs, input and location (`placedSites_arrowPlacement`,
  `placedSign_arrowPlacement_input`, `inputSite_arrowPlacement`, `arrowLocation_eq`); typing along a
  larger location (`RayTyped.mono`, `Typed.mono`, `Typed.arrow_input`, `Typed.arrow_output`).
- *The shape of an R_c-shaped arrow* (`ArrowShape`, `arrowShape_of_rcShaped`): each of its stars is
  a branch (`starBranch`, `isBranch_starBranch`), so admissible-shaped in R00's sense: one `+` ray
  at the input, one `−` ray at the output, and pads. It has a star (`exists_occurs_of_rcShaped`):
  with none it would be its own branch, and `AdmissibleShaped.cover` asks a star at the input. So
  `RcAdmissible` excludes `∅` at the arrows' placement, as `CaseTyped.Constellations` says, and
  IC6 needs no separate case for it.
- *An arrow against a point with consumers* (`pointConsumers i o x G`, `[−i(x)] ⊎ G`, the sequent's
  tests in normal form): the partners (`partnerC_arrowPair`: an input ray and the point's, an output
  ray and a consumer's), the keys (`skelOf_input_eq`, `skelOf_output_eq`, `skelOf_consumer_eq`),
  H3_c (`h3c_arrowPair`), F3's bundle hypotheses, which hold at the two case-typed sites
  (`bundleRaysApart_arrowPair`, `bundleRaysReached_arrowPair`), and the skeleton, the path point –
  `f` – consumers, a tree (`skeletonTree_arrowPair`, through `skeletonForest_of_path`, a path of two
  links, beside `ConsumerTests`' one-link case). So every correct saturated diagram has one trace
  shadow (F3, `pSh_of_tree`), and the pair passes as soon as one exists (`pSh_arrowPair`); the path
  diagram (`LinkDiagram.ofLink`, `LinkDiagram.ofPath`) gives one from a solution
  (`exists_correctSaturated_arrowPair`). Against a point with no consumer that no input guard
  unifies with, a saturated diagram has an edge, which correctness forbids: no class
  (`not_shadowClassCount_one_arrowPair`).
- *IC6* (`memberIffExhaustive_holds`): the sequent's tests are a member of `⟦A⟧` at the input with
  a co-point of `B` at the output (`arrowSequentTests_holds`), that is, up to `~E` (F2,
  `psh_iff_of_erasedEquivalent`), `[−i(x)]`, `x ∈ T_A`, with `∅` or an exhaustive disjoint family of
  consumers (`typeMembers_holds`, `copoints_holds`). (⇐) A closed instance of `x` is an instance of
  an input guard of the exhaustive arrow; the output payload of that star is then a closed value of
  `B`, an instance of a consumer's guard: a correct path. (⇒) A closed value that no input guard
  covers, against `∅`, leaves no class.

**Choices made here.** None: these are proofs of the statements in `CaseTyped.Targets`, about its
definitions, unchanged. The sequent's tests are read through their normal forms (`pointConsumers`),
which F2's `~E` invariance makes enough. IC6's (⇐) does not use determinacy: exhaustiveness and the
closed sorted substitution of a covering guard give the output value.

**What is not claimed.** IC6 for `⅋`-stages, at larger locations or over other sort signatures; the
empty-sort extension; that a member of `⊢ A^⊥, B` that is not admissible is an arrow (determinacy
stays supplied: TFa record 7230024791 §2). `exactness` (IC7), `copyLaw` and D4. Theorem 2 and the
equality of points are in `CaseTyped.PointBiorthogonals`.

**Choice.** `~E` is defined through R00's classical erasure, and F2's verdict transfer
(`psh_iff_of_erasedEquivalent`) and the co-points' classification (`shape_of_coPoints`) use
`Classical.choice`; so do `typeMembers_holds`, `memberIffExhaustive_holds`, `coPoints_two_classes`,
`psh_point_coPoint`, `point_of_psh_empty_discard`, `point_of_membersOf_testsOf_points` and
`erasedEquivalent_unaryStar_of_single`. Besides, `exists_skelOf_of_siteRay` decides by excluded
middle whether a star is an alternative, and with it `skeletonForest_arrowPair`,
`skelJoined_point_arrowPair` and `skeletonTree_arrowPair`; `pSh_arrowPair` goes through F3's
`pSh_of_tree` (`labelled_classical`); `exists_occurs_of_rcShaped` argues by contradiction on the
existence of a star. Everything else uses no choice: `not_equivC_empty_discard`, the lemmas on pairs
with no link, the arrows' placement and shape (indices are decided), the partners, keys and H3_c of
the arrow pair, the path forest, and the path diagrams with their correctness and saturation
(`exists_correctSaturated_arrowPair`).

**Ledger** (plan §4). Scope: base. Generated here: `typeMembers_holds` and
`point_of_membersOf_testsOf_points` (G0.members, given S0.*), `memberIffExhaustive_holds`
(G0.exhaustive, given S0.*), `not_equivC_empty_discard` and `coPoints_two_classes` (G0.copoints,
given S0.*). Support: IC5 literally and the points' verdicts (G0.members); the verdicts of an arrow
against a point with consumers (G0.exhaustive); the co-points' separation (G0.copoints); and the
lemmas on rays (S0.pres), typing (S0.universe), links (S0.duality), splits, keys and the skeleton
(S0.H3c), diagrams and shadows (S0.psh), the arrows' placement and shape (S0.sequent) and the
interface (S0.interface). `ArrowShape` is a structure of support (S0.sequent). Supplied here:
nothing.

**Imports.** `CaseTyped.CoPoints`, for the co-points (`copoints_holds`, `shape_of_coPoints`,
`coPoints_of_shape`, `coPoints_iff_testsOf_basis`) and the families of consumers; through it
`CaseTyped.ConsumerTests` (Lemma B), `CaseTyped.Roles` (`arrowSequentTests_holds`,
`caseType_of_basisPoints`, `discardStar_coPoints`, `not_h3c_of_internalLink`),
`CaseTyped.ErasureInvariance` (F2's `psh_iff_of_erasedEquivalent`), `CaseTyped.TreeComponents` (F3)
and `CaseTyped.Grounding` (F1's unscoped solutions).
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Pairs with no link -/

section NoLink

variable {L : Location S} {M T : RawConstellation signature}

/-- **No link when every site ray has one sign** (support; ledger S0.duality): a link of `D_c`
joins two site rays of opposite signs. -/
theorem noLink_of_sign (b : Bool)
    (h : ∀ k p c ℓ u, (pairUnion M T).rayRef k p = some (LocalisedStellar.siteRay c ℓ u) →
      c = b) :
    LinkEdge (pairUnion M T) (DualC L) → False := by
  intro d
  obtain ⟨c, ℓ, t, u, hx, hy, -⟩ := d.link
  have h₁ := h _ _ _ _ _ (d.left.rayRef_eq.trans (congrArg some hx))
  have h₂ := h _ _ _ _ _ (d.right.rayRef_eq.trans (congrArg some hy))
  subst h₁
  cases c <;> cases h₂

/-- **With no link, two stars with no common label leave no count of one** (support; ledger
S0.psh): their one-star diagrams are correct and saturated, and a shadow isomorphism between them
would give the one's label to the other. -/
theorem not_shadowClassCount_one_of_noLink (hR : LinkEdge (pairUnion M T) (DualC L) → False)
    {k₁ k₂ : Nat} (h₁ : Occurs (pairUnion M T) k₁) (h₂ : Occurs (pairUnion M T) k₂)
    (hlab : ∀ lab, VertexLabelOf L M T k₁ lab → ¬ VertexLabelOf L M T k₂ lab) :
    ¬ ShadowClassCount L M T 1 := by
  rintro ⟨rep, -, -, hcov⟩
  obtain ⟨i₁, e₁⟩ := hcov _ (LinkDiagram.single_correctSaturated hR k₁ h₁)
  obtain ⟨i₂, e₂⟩ := hcov _ (LinkDiagram.single_correctSaturated hR k₂ h₂)
  have hi : i₁ = i₂ := Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega)
  subst hi
  obtain ⟨iso⟩ := e₁.trans e₂.symm
  exact not_not_exists_vertexLabelOf (L := L) (M := M) (T := T) k₁ fun ⟨lab, hl⟩ =>
    hlab lab hl ((iso.vertexLabel ⟨0, Nat.one_pos⟩ lab).mp hl)

/-- **A pair whose union has no star has no class** (support; ledger S0.psh): a diagram has a
vertex. -/
theorem not_shadowClassCount_one_of_empty (h : ∀ k, ¬ Occurs (pairUnion M T) k) :
    ¬ ShadowClassCount L M T 1 := by
  rintro ⟨rep, -, -, -⟩
  exact h _ ((rep ⟨0, Nat.one_pos⟩).map.vertexDefined ⟨0, (rep ⟨0, Nat.one_pos⟩).connected.1⟩)

/-- **The member's star `k` is star `2k` of `M ⊎ T`** (support; ledger S0.pres). -/
theorem occurs_pairUnion_even {k : Nat} (h : Occurs M k) : Occurs (pairUnion M T) (2 * k) := by
  show (M.disjointUnion T (2 * k)).isSome = true
  rw [RawConstellation.disjointUnion_even]
  exact h

/-- **The test's star `k` is star `2k + 1` of `M ⊎ T`** (support; ledger S0.pres). -/
theorem occurs_pairUnion_odd {k : Nat} (h : Occurs T k) : Occurs (pairUnion M T) (2 * k + 1) := by
  show (M.disjointUnion T (2 * k + 1)).isSome = true
  rw [RawConstellation.disjointUnion_odd]
  exact h

/-- **A star of `M ⊎ T` is a member's or a test's** (support; ledger S0.pres). -/
theorem occurs_pairUnion_cases {n : Nat} (h : Occurs (pairUnion M T) n) :
    (n % 2 = 0 ∧ Occurs M (n / 2)) ∨ (n % 2 = 1 ∧ Occurs T (n / 2)) := by
  unfold Occurs pairUnion RawConstellation.disjointUnion at h
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn] at h
    exact .inl ⟨hn, h⟩
  · rw [ite_eq_right hn] at h
    exact .inr ⟨by omega, h⟩

/-- **With no partner, H3_c is the shape of the splits** (support; ledger S0.H3c): its clauses (ii)
and (iii) are about partners. -/
theorem h3c_of_noPartner (hM : SplitsWellShaped L M) (hT : SplitsWellShaped L T)
    (h : ∀ k p j q, ¬ PartnerC L (pairUnion M T) k p j q) : H3c L M T where
  splitsMember := hM
  splitsTest := hT
  skeleton _ _ _ _ _ _ _ _ _ _ _ _ _ hp := (h _ _ _ _ hp).elim
  oneRayPerStar _ _ _ _ _ hp := (h _ _ _ _ hp).elim

end NoLink

/-! ## Exactly two co-points (the review of #484, P2)

`∅` and `ε = [+o(X)]` are co-points (`copoints_holds` classifies the rest up to `≃_c`), and the
empty interface test separates them: `∅ ⊎ ∅` has no star, so no diagram and no class, while
`ε ⊎ ∅` is `ε`'s one star, whose ray has no partner, with one correct saturated diagram. -/

section TwoCoPoints

variable {L : Location S}

/-- **`∅` is an interface test** (support; ledger S0.interface): typed, of empty support, with no
ray to link. -/
theorem testUniverse_empty : TestUniverse L (emptyConstellation signature) :=
  ⟨⟨typed_empty, 0, fun _ h => by cases h⟩, fun _ _ _ _ _ _ h => by cases h⟩

/-- **`∅` fails `∅`** (support; ledger S0.psh): `∅ ⊎ ∅` has no star, so no diagram. -/
theorem not_pSh_empty_empty :
    ¬ PSh L (emptyConstellation signature) (emptyConstellation signature) := fun h =>
  not_shadowClassCount_one_of_empty (fun k hk => by
    unfold Occurs pairUnion RawConstellation.disjointUnion emptyConstellation at hk
    split at hk <;> cases hk) h.2

variable {o : StableSite}

/-- **The rays of `M ⊎ ε`** (support; ledger S0.pres): `M`'s, at the even stars, and `ε`'s one ray
`+o(X)`, at `(1, 0)`. -/
theorem rayRef_pairUnion_discard {M : RawConstellation signature} {n p : Nat}
    {x : Term signature} (h : (pairUnion M (discardStar o)).rayRef n p = some x) :
    (n % 2 = 0 ∧ M.rayRef (n / 2) p = some x) ∨
      (n = 1 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true o X) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn] at h
    exact .inl ⟨hn, h⟩
  · rw [ite_eq_right hn] at h
    obtain ⟨h0, rfl, rfl⟩ := LocalisedStellar.oneRay_rayRef h
    exact .inr ⟨by omega, rfl, rfl⟩

/-- **`ε`'s star in `M ⊎ ε` is no alternative** (support; ledger S0.H3c): `ε` has one star. -/
theorem not_altIn_discard (M : RawConstellation signature) (d : StableSite) :
    ¬ AltIn L M (discardStar o) 1 d := by
  rintro (⟨h, -⟩ | ⟨-, -, ⟨q, u, hq⟩, k', hk', q', u', hq'⟩)
  · exact absurd h (by decide)
  · exact hk' ((LocalisedStellar.oneRay_rayRef hq').1.trans
      (LocalisedStellar.oneRay_rayRef hq).1.symm)

/-- **The label of `ε`'s star in `M ⊎ ε` is the star itself** (support; ledger S0.psh). -/
theorem vertexLabelOf_discard_iff (M : RawConstellation signature) (lab : VertexLabel) :
    VertexLabelOf L M (discardStar o) 1 lab ↔ lab = .star 1 :=
  vertexLabelOf_iff_of_noAlt (not_altIn_discard M) lab

/-- **No star of `M` shares a label with `ε`'s** (support; ledger S0.psh): a member's star is
labelled by its split or by its own, even, index. -/
theorem not_vertexLabelOf_even_discard (M : RawConstellation signature) (k : Nat)
    (lab : VertexLabel) (h : VertexLabelOf L M (discardStar o) (2 * k) lab) :
    ¬ VertexLabelOf L M (discardStar o) 1 lab := by
  rw [vertexLabelOf_discard_iff]
  rintro rfl
  rcases h with ⟨d, -, hd⟩ | ⟨-, hd⟩
  · cases hd
  · injection hd with hd
    omega

/-- **`ε` passes `∅`** (support; ledger G0.copoints): `ε ⊎ ∅` is `ε`'s one star, whose ray has no
partner, so its one-star diagram is correct and saturated, and every diagram is it. -/
theorem psh_discardStar_empty {τ : CaseSort S.Base} (hτ : SortInhabited S τ) :
    PSh (Location.single o τ) (discardStar o) (emptyConstellation signature) := by
  have hray : ∀ {n p : Nat} {x : Term signature},
      (pairUnion (discardStar o) (emptyConstellation signature)).rayRef n p = some x →
        n = 0 ∧ p = 0 ∧ x = LocalisedStellar.siteRay true o X := by
    intro n p x h
    rcases LocalisedStellar.rayRef_oneRay_union h with h0 | ⟨-, h1⟩
    · exact h0
    · cases h1
  have hR : LinkEdge (pairUnion (discardStar o) (emptyConstellation signature))
      (DualC (Location.single o τ)) → False :=
    noLink_of_sign true fun _ _ _ _ _ h => (LocalisedStellar.siteRay_inj (hray h).2.2).1
  have hnp : ∀ k p j q, ¬ PartnerC (Location.single o τ)
      (pairUnion (discardStar o) (emptyConstellation signature)) k p j q := by
    rintro k p j q ⟨x, y, hx, hy, hxy⟩
    rw [(hray hx).2.2] at hxy
    rw [(hray hy).2.2] at hxy
    exact not_dualC_self hxy
  have hocc : ∀ {n : Nat},
      Occurs (pairUnion (discardStar o) (emptyConstellation signature)) n → n = 0 := by
    intro n hn
    rcases occurs_pairUnion_cases hn with ⟨h2, h0⟩ | ⟨-, h1⟩
    · have := RawConstellation.ofList_isSome_iff.mp h0
      simp only [List.length_singleton] at this
      omega
    · cases h1
  have h0 : Occurs (pairUnion (discardStar o) (emptyConstellation signature)) 0 := rfl
  have hone : ShadowClassCount (Location.single o τ) (discardStar o)
      (emptyConstellation signature) 1 :=
    ⟨fun _ => LinkDiagram.single _ _ 0 h0, fun _ => LinkDiagram.single_correctSaturated hR 0 h0,
      fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
      fun δ _ => ⟨⟨0, Nat.one_pos⟩, ⟨shadowIsoSingle hR δ ⟨0, δ.connected.1⟩ 0 h0
        (hocc (δ.map.vertexDefined _))⟩⟩⟩
  have hnoAltε : ∀ k d, ¬ IsAlternative (Location.single o τ) (discardStar o) k d := by
    rintro k d ⟨-, ⟨q, u, hq⟩, k', hk', q', u', hq'⟩
    exact hk' ((LocalisedStellar.oneRay_rayRef hq').1.trans
      (LocalisedStellar.oneRay_rayRef hq).1.symm)
  have hnoAltE : ∀ k d, ¬ IsAlternative (Location.single o τ) (emptyConstellation signature) k d :=
    fun _ _ ⟨_, ⟨_, _, h⟩, _⟩ => by cases h
  exact ⟨⟨⟨(testUniverse_discardStar hτ).1, testUniverse_empty.1,
    h3c_of_noPartner (splitsWellShaped_of_noAlt hnoAltε) (splitsWellShaped_of_noAlt hnoAltE) hnp⟩,
    1, hone⟩, hone⟩

/-- **`∅` and `ε` are not `≃_c`** (generated; ledger G0.copoints, given S0.*; the review of #484,
P2, its hand witness): the empty interface test separates them. `∅ ⊎ ∅` has no diagram, so no class
(`not_pSh_empty_empty`), and `ε ⊎ ∅` has one (`psh_discardStar_empty`). At any location `{o : τ}`
with `τ` inhabited. -/
theorem not_equivC_empty_discard {τ : CaseSort S.Base} (hτ : SortInhabited S τ) :
    ¬ EquivC (Location.single o τ) (emptyConstellation signature) (discardStar o) := fun h =>
  not_pSh_empty_empty ((h _ testUniverse_empty).mpr (psh_discardStar_empty hτ))

/-- **Exactly two co-points up to `≃_c`** (generated; ledger G0.copoints, given S0.*; TFa record
7230024791 §1, "Up to ≃_c only two remain, ∅ and ε"; the review of #484, P2): at a generated type
`τ` at its own site, `∅` and `ε` are co-points, they are not `≃_c`, and every co-point is `≃_c` to
exactly one of them (`copoints_holds`, `not_equivC_empty_discard`). -/
theorem coPoints_two_classes (τ : CaseSort genSignature.Base) (o : StableSite) :
    coPoints τ o (emptyConstellation signature) ∧ coPoints τ o (discardStar o) ∧
      ¬ EquivC (Location.single o τ) (emptyConstellation signature) (discardStar o) ∧
      ∀ T, coPoints τ o T →
        (EquivC (Location.single o τ) T (emptyConstellation signature) ∧
            ¬ EquivC (Location.single o τ) T (discardStar o)) ∨
          (EquivC (Location.single o τ) T (discardStar o) ∧
            ¬ EquivC (Location.single o τ) T (emptyConstellation signature)) := by
  have hne := not_equivC_empty_discard (o := o) (sortInhabited_gen τ)
  refine ⟨coPoints_of_shape testUniverse_empty (.inl (LocalisedStellar.ErasedEquivalent.refl _)),
    discardStar_coPoints (sortInhabited_gen τ), hne, fun T hT => ?_⟩
  rcases (copoints_holds τ o T).2 hT with h | h
  · exact .inl ⟨h, fun h' => hne (h.symm.trans h')⟩
  · exact .inr ⟨h, fun h' => hne (h'.symm.trans h)⟩

end TwoCoPoints

/-! ## Passing `∅` and `ε` forces a point (TFa record §3, "IC5, literally")

A member at `{o : τ}` that passes `∅` and `ε` is one star with one `−` ray at `o`, up to pads:
- against `ε`, a `+` ray at `o` would leave no link at all, since the member then has no `−` ray
  (an internal link fails H3_c against `ε`, `not_h3c_of_internalLink`), and `ε`'s star would make
  a second class (`not_shadowClassCount_one_of_noLink`);
- against `∅`, with no `+` ray, nothing is linked, so each star is a class of its own: one star;
- against `ε` again, that star needs a `−` ray, or `ε` stands apart; and H3_c (iii) leaves it one.
Its other rays are pads, so it is `~E` to `[−o(t)]`, `t` its payload, in `T_τ` by the typing. -/

section Points

variable {o : StableSite} {τ : CaseSort S.Base}

/-- **A constellation of one star with one ray that is not plain is `~E` to that ray's one-ray
star** (support; ledger S0.interface). -/
theorem erasedEquivalent_unaryStar_of_single {Φ : RawConstellation signature} {k₀ : Nat}
    {s : RawStar signature} (hs : Φ k₀ = some s) (huniq : ∀ k, Occurs Φ k → k = k₀)
    {p : Fin s.1} (hp : ¬ PlainTerm (s.2 p)) (hothers : ∀ i, ¬ PlainTerm (s.2 i) → i = p) :
    LocalisedStellar.ErasedEquivalent Φ (RawConstellation.ofList [unaryStar (s.2 p)]) := by
  have h₀ : (Φ k₀).isSome := by rw [hs]; rfl
  refine LocalisedStellar.erasedEquivalent_iff_stars.mpr
    ⟨⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨k₀, h₀⟩, fun o' => Subtype.ext (huniq o'.val o'.property).symm,
      fun o' => Subtype.ext (LocalisedStellar.single_val o').symm⟩, fun o' => ?_⟩
  have ho : Φ o'.val = some s := by rw [huniq o'.val o'.property]; exact hs
  rw [starAt_of_eq_some ho, RawConstellation.ofList_starAt]
  exact eStar_of_eraseStar_eq ((eraseStar_of_one hp hothers).trans (eraseStar_unaryStar hp).symm)

/-- **A member that passes `∅` and `ε` is a point of `T_τ`, up to pads and renaming** (support;
ledger G0.members; TFa record 7230024791 §3, "IC5, literally": "passing ∅ and ε forces one star
with one − ray"), at `{o : τ}`, over any sort signature. Whether the star has a `−` ray is decided
classically; the statement mentions `~E`, which R00 defines classically. -/
theorem point_of_psh_empty_discard {Φ : RawConstellation signature}
    (hΦ : UniverseOne (Location.single o τ) Φ)
    (h₀ : PSh (Location.single o τ) Φ (emptyConstellation signature))
    (hε : PSh (Location.single o τ) Φ (discardStar o)) :
    ∃ Γ t, InT S Γ τ t ∧ LocalisedStellar.ErasedEquivalent Φ (point o t) := by
  have hT := hΦ.1
  have hct : (Location.single o τ).IsCaseTyped o := ⟨τ, rfl, ite_eq_left rfl⟩
  have hεray : (discardStar o).rayRef 0 0 = some (LocalisedStellar.siteRay true o X) := rfl
  have hεalt : ∀ d, ¬ IsAlternative (Location.single o τ) (discardStar o) 0 d := by
    rintro d ⟨-, -, k', hk', q', u', hq'⟩
    exact hk' (LocalisedStellar.oneRay_rayRef hq').1
  -- The site rays of `Φ` are at `o`, with payloads in `T_τ`.
  have hsite := fun {k p : Nat} {b : Bool} {ℓ : StableSite} {u : Term signature}
    (h : Φ.rayRef k p = some (LocalisedStellar.siteRay b ℓ u)) => siteRay_of_typed_single hT h
  -- No `+` ray at `o`.
  have hnoPlus : ∀ k p u, Φ.rayRef k p ≠ some (LocalisedStellar.siteRay true o u) := by
    intro k p u hku
    obtain ⟨-, Γu, hu⟩ := hsite hku
    have hnoMinus : ∀ k' p' u', Φ.rayRef k' p' ≠ some (LocalisedStellar.siteRay false o u') := by
      intro k' p' u' hku'
      obtain ⟨-, Γu', hu'⟩ := hsite hku'
      exact not_h3c_of_internalLink hct true hku' hku hεray hu'.plainTerm hu.plainTerm plainTerm_X
        hεalt hε.1.core.h3c
    have hR : LinkEdge (pairUnion Φ (discardStar o)) (DualC (Location.single o τ)) → False := by
      refine noLink_of_sign true fun n q c ℓ w h => ?_
      rcases rayRef_pairUnion_discard h with ⟨-, h'⟩ | ⟨-, -, he⟩
      · have hℓ := (hsite h').1
        rw [hℓ] at h'
        cases c with
        | false => exact (hnoMinus _ _ _ h').elim
        | true => rfl
      · exact (LocalisedStellar.siteRay_inj he).1
    exact not_shadowClassCount_one_of_noLink hR
      (occurs_pairUnion_even (RawConstellation.isSome_of_rayRef hku)) (k₂ := 1) rfl
      (not_vertexLabelOf_even_discard Φ k) hε.2
  -- So `Φ` has no alternative, and no link against `∅`.
  have hnoAlt : ∀ n d, ¬ AltIn (Location.single o τ) Φ (emptyConstellation signature) n d := by
    rintro n d (⟨-, -, ⟨q, u, hq⟩, -⟩ | ⟨-, -, ⟨q, u, hq⟩, -⟩)
    · obtain ⟨rfl, -⟩ := hsite hq
      exact hnoPlus _ _ _ hq
    · cases hq
  have hR₀ : LinkEdge (pairUnion Φ (emptyConstellation signature))
      (DualC (Location.single o τ)) → False := by
    refine noLink_of_sign false fun n q c ℓ w h => ?_
    rw [RawConstellation.rayRef_disjointUnion] at h
    by_cases hn : n % 2 = 0
    · rw [ite_eq_left hn] at h
      have hℓ := (hsite h).1
      rw [hℓ] at h
      cases c with
      | false => rfl
      | true => exact (hnoPlus _ _ _ h).elim
    · rw [ite_eq_right hn] at h
      cases h
  -- One star.
  have huniq : ∀ k k', Occurs Φ k → Occurs Φ k' → k = k' := by
    intro k k' hk hk'
    apply Decidable.byContradiction
    intro hne
    refine not_shadowClassCount_one_of_noLink hR₀ (occurs_pairUnion_even (T :=
      emptyConstellation signature) hk) (occurs_pairUnion_even hk') (fun lab h h' => hne ?_) h₀.2
    have e := (vertexLabelOf_iff_of_noAlt (hnoAlt _) lab).mp h
    have e' := (vertexLabelOf_iff_of_noAlt (hnoAlt _) lab).mp h'
    rw [e] at e'
    injection e' with e'
    omega
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, Occurs Φ k₀ := by
    obtain ⟨rep, -, -, -⟩ := h₀.2
    have hv := (rep ⟨0, Nat.one_pos⟩).map.vertexDefined ⟨0, (rep ⟨0, Nat.one_pos⟩).connected.1⟩
    unfold Occurs pairUnion RawConstellation.disjointUnion at hv
    split at hv
    · exact ⟨_, hv⟩
    · cases hv
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk₀
  -- Its star has a `−` ray at `o`.
  have hminus : ∃ p u, Φ.rayRef k₀ p = some (LocalisedStellar.siteRay false o u) := by
    apply Classical.byContradiction
    intro hno
    have hR : LinkEdge (pairUnion Φ (discardStar o)) (DualC (Location.single o τ)) → False := by
      refine noLink_of_sign true fun n q c ℓ w h => ?_
      rcases rayRef_pairUnion_discard h with ⟨-, h'⟩ | ⟨-, -, he⟩
      · have hℓ := (hsite h').1
        rw [hℓ] at h'
        have hn : n / 2 = k₀ := huniq _ _ (RawConstellation.isSome_of_rayRef h') hk₀
        rw [hn] at h'
        cases c with
        | false => exact (hno ⟨_, _, h'⟩).elim
        | true => rfl
      · exact (LocalisedStellar.siteRay_inj he).1
    exact not_shadowClassCount_one_of_noLink hR (occurs_pairUnion_even hk₀) (k₂ := 1) rfl
      (not_vertexLabelOf_even_discard Φ k₀) hε.2
  obtain ⟨p, t, hpt⟩ := hminus
  obtain ⟨-, Γ, ht⟩ := hsite hpt
  -- Only one: H3_c (iii) against `ε`.
  have hpartner : ∀ {q u}, Φ.rayRef k₀ q = some (LocalisedStellar.siteRay false o u) →
      PartnerC (Location.single o τ) (pairUnion Φ (discardStar o)) 1 0 (2 * k₀) q := by
    intro q u hq
    obtain ⟨-, Γq, hu⟩ := hsite hq
    refine ⟨_, _, rfl, (rayRef_pairUnion_even Φ (discardStar o) k₀ q).trans hq, true, o, X, u, rfl,
      rfl, plainTerm_X, hu.plainTerm, .inl hct⟩
  have hp : p < s.1 := by
    have h := LocalisedStellar.rayRef_of_some hs p
    rw [hpt] at h
    split at h
    · assumption
    · cases h
  have hsp : s.2 ⟨p, hp⟩ = LocalisedStellar.siteRay false o t := by
    have h := LocalisedStellar.rayRef_of_some hs p
    rw [hpt, dite_eq_left hp] at h
    exact (Option.some.inj h).symm
  refine ⟨Γ, t, ht, ?_⟩
  have hE := erasedEquivalent_unaryStar_of_single hs (fun k hk => huniq k k₀ hk hk₀)
    (p := ⟨p, hp⟩) (by rw [hsp]; exact LocalisedStellar.siteRay_not_plain) fun i hi => ?_
  · rw [hsp] at hE
    exact hE
  · -- Every ray that is not plain is the `−` ray.
    have hri : Φ.rayRef k₀ i.val = some (s.2 i) := by
      rw [LocalisedStellar.rayRef_of_some hs, dite_eq_left i.isLt]
    obtain ⟨Γi, hΓi⟩ := hT.rayTyped hri
    rcases hΓi with ⟨b, ℓ, u, he, -, -⟩ | hpad
    · rw [he] at hri
      obtain ⟨rfl, -⟩ := hsite hri
      cases b with
      | true => exact (hnoPlus _ _ _ hri).elim
      | false => exact Fin.ext (hε.1.core.h3c.oneRayPerStar _ _ _ _ _ (hpartner hri) (hpartner hpt))
    · exact (hi hpad.1).elim

/-- **A point of `T_τ` passes every co-point** (support; ledger G0.members; TFa record 7230024791
§3), over the generated types, generic, partial and correlated points included: a co-point is `∅`
or an exhaustive disjoint family of consumers up to `~E` (`shape_of_coPoints`); `∅` is passed
(`psh_point_empty`), and a family is met by a guard, since a closed instance of the point's payload
(`exists_value_of_inT`) is an instance of a guard, which then unifies with the payload. -/
theorem psh_point_coPoint {τ : CaseSort genSignature.Base} {Γ : SortCtx genSignature}
    {t : Term signature} (ht : InT genSignature Γ τ t) {T : RawConstellation signature}
    (hT : coPoints τ o T) : PSh (Location.single o τ) (point o t) T := by
  obtain ⟨hTU, hE | ⟨G, -, hws, hdisj, hexh, hE⟩⟩ := shape_of_coPoints hT
  · exact (psh_iff_of_erasedEquivalent (typed_point ht) hTU.1.1 (typed_point ht) typed_empty
      (LocalisedStellar.ErasedEquivalent.refl _) hE).mpr (psh_point_empty ht)
  · obtain ⟨v, hv, α, β, hαβ⟩ := exists_value_of_inT ht
    rw [LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hv)] at hαβ
    obtain ⟨g, hg, θ, -, hθ⟩ := hexh v hv
    exact (psh_iff_of_erasedEquivalent (typed_point ht) hTU.1.1 (typed_point ht)
      (typed_familyConsumers hws) (LocalisedStellar.ErasedEquivalent.refl _) hE).mpr
      (psh_point_familyConsumers ht hws hdisj hg ⟨β, θ, hαβ.symm.trans hθ.symm⟩)

/-- **`∅` is a test of every set of points** (support; ledger G0.members): every point passes it
(`psh_point_empty`). -/
theorem testsOf_empty_of_points {X : PreBehaviour signature}
    (hX : ∀ Φ, X Φ → ∃ Γ t, InT S Γ τ t ∧ Φ = point o t) :
    testsOf (Location.single o τ) X (emptyConstellation signature) :=
  ⟨testUniverse_empty, fun _ hΦ => by
    obtain ⟨Γ, t, ht, rfl⟩ := hX _ hΦ
    exact psh_point_empty ht⟩

/-- **`ε` is a test of every set of points** (support; ledger G0.members), at an inhabited sort
(`psh_point_discardStar`). -/
theorem testsOf_discard_of_points (hτ : SortInhabited S τ) {X : PreBehaviour signature}
    (hX : ∀ Φ, X Φ → ∃ Γ t, InT S Γ τ t ∧ Φ = point o t) :
    testsOf (Location.single o τ) X (discardStar o) :=
  ⟨testUniverse_discardStar hτ, fun _ hΦ => by
    obtain ⟨Γ, t, ht, rfl⟩ := hX _ hΦ
    exact psh_point_discardStar hτ ht⟩

/-- **IC5, literally: every member of the biorthogonal of a set of points is a point** (generated;
ledger G0.members, given S0.*; TFa record 7230024791 §3, "IC5, literally. Every member of every
X^⊥⊥ is a single-star point, since passing ∅ and ε forces one star with one − ray"), at `{o : τ}`
with `τ` inhabited, over any sort signature: `∅` and `ε` are tests of every set of points
(`testsOf_empty_of_points`, `testsOf_discard_of_points`), and passing them forces a point
(`point_of_psh_empty_discard`). -/
theorem point_of_membersOf_testsOf_points (hτ : SortInhabited S τ) {X : PreBehaviour signature}
    (hX : ∀ Φ, X Φ → ∃ Γ t, InT S Γ τ t ∧ Φ = point o t) {Φ : RawConstellation signature}
    (hΦ : membersOf (Location.single o τ) (testsOf (Location.single o τ) X) Φ) :
    ∃ Γ t, InT S Γ τ t ∧ LocalisedStellar.ErasedEquivalent Φ (point o t) :=
  point_of_psh_empty_discard hΦ.1 (hΦ.2 _ (testsOf_empty_of_points hX))
    (hΦ.2 _ (testsOf_discard_of_points hτ hX))

end Points

/-- **IC3, G1 and IC5, the members of a type, proved** (generated; ledger G0.members, given S0.*;
TFa record 7230024791 §3, "G1, formation. Bas_τ^⊥⊥ = {[−ℓ(t)] : t ∈ T_τ}, with generic, partial
and correlated points included"): `typeMembers`. (⇒) A member passes `∅` and `ε`, both tests of the
closed points, so it is a point (`point_of_psh_empty_discard`). (⇐) The tests of the closed points
are the co-points (`coPoints_iff_testsOf_basis`), which every point of `T_τ` passes
(`psh_point_coPoint`), and `~E` keeps the verdict (F2, `psh_iff_of_erasedEquivalent`). -/
theorem typeMembers_holds : typeMembers := by
  intro τ o Φ
  have hbasis : ∀ Ψ, basisPoints genSignature τ o Ψ →
      ∃ Γ t, InT genSignature Γ τ t ∧ Ψ = point o t := fun _ ⟨v, hv, h⟩ =>
    ⟨_, v, isValue_iff_inT_none.mp hv, h⟩
  constructor
  · intro hΦ
    exact ⟨hΦ.1, point_of_membersOf_testsOf_points (sortInhabited_gen τ) hbasis hΦ⟩
  · rintro ⟨hU, Γ, t, ht, hE⟩
    refine ⟨hU, fun T hT => ?_⟩
    exact (psh_iff_of_erasedEquivalent hU.1 hT.1.1.1 (typed_point ht) hT.1.1.1 hE
      (LocalisedStellar.ErasedEquivalent.refl _)).mpr
      (psh_point_coPoint ht ((coPoints_iff_testsOf_basis T).mpr hT))

/-! ## The arrows' sequent `⊢ A^⊥, B`: its placement and its location -/

section ArrowPlacement

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}

/-- **The arrows' input and output sites are distinct** (support; ledger S0.sequent). -/
theorem rootSite_zero_ne_one : rootSite 0 ≠ rootSite 1 := by
  intro h
  injection h with h
  injection h with h
  exact absurd h (by decide)

/-- **The sites of `⊢ A^⊥, B`** (support; ledger S0.sequent): the two roots. -/
theorem placedSites_arrowPlacement (ℓ : StableSite) :
    placedSites (arrowPlacement a b) ℓ ↔ ℓ = rootSite 0 ∨ ℓ = rootSite 1 := by
  constructor
  · rintro ⟨c, hc, h⟩
    simp only [arrowPlacement, rootPlacement, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact .inl h
    · exact .inr h
  · rintro (rfl | rfl)
    · exact ⟨(.atom a, (0, [])), List.mem_cons_self, rfl⟩
    · exact ⟨(.negAtom b, (1, [])), List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩

/-- **Members of `⊢ A^⊥, B` carry `+` at its input** (support; ledger S0.sequent), `A^⊥` at
`(0, [])`. -/
theorem placedSign_arrowPlacement_input :
    placedSign (arrowPlacement a b) (rootSite 0) = true := rfl

/-- **And `−` at its output** (support; ledger S0.sequent), `B` at `(1, [])`. -/
theorem placedSign_arrowPlacement_output :
    placedSign (arrowPlacement a b) (rootSite 1) = false := rfl

/-- **The input site of `⊢ A^⊥, B` is its first root** (support; ledger S0.sequent). -/
theorem inputSite_arrowPlacement {ℓ : StableSite} :
    InputSite (arrowPlacement a b) ℓ ↔ ℓ = rootSite 0 := by
  unfold InputSite
  rw [placedSites_arrowPlacement]
  constructor
  · rintro ⟨h | rfl, hs⟩
    · exact h
    · rw [placedSign_arrowPlacement_output] at hs
      cases hs
  · rintro rfl
    exact ⟨.inl rfl, placedSign_arrowPlacement_input⟩

/-- **The location of `⊢ A^⊥, B`** (support; ledger S0.interface): `{(0, []) : A, (1, []) : B}`. -/
theorem arrowLocation_eq (ha : κ a = some A) (hb : κ b = some B) :
    arrowLocation κ a b =
      (Location.single (rootSite 0) A).union ((Location.single (rootSite 1) B).union .empty) := by
  show (formulaLocation κ (.atom a) (0, [])).union
    ((formulaLocation κ (.negAtom b) (1, [])).union .empty) = _
  rw [(formulaLocation_literal ha _).1, (formulaLocation_literal hb _).2]
  rfl

/-- **Its sites** (support; ledger S0.interface). -/
theorem arrowLocation_sites (ha : κ a = some A) (hb : κ b = some B) {ℓ : StableSite} :
    (arrowLocation κ a b).sites ℓ ↔ ℓ = rootSite 0 ∨ ℓ = rootSite 1 := by
  rw [arrowLocation_eq ha hb]
  show ℓ = rootSite 0 ∨ ℓ = rootSite 1 ∨ False ↔ _
  rw [or_false]

/-- **The input's sort** (support; ledger S0.interface). -/
theorem arrowLocation_sortAt_input (ha : κ a = some A) (hb : κ b = some B) :
    (arrowLocation κ a b).sortAt (rootSite 0) = some A := by
  rw [arrowLocation_eq ha hb]
  show (if rootSite 0 = rootSite 0 then some A else none).or
    ((if rootSite 0 = rootSite 1 then some B else none).or none) = _
  rw [ite_eq_left rfl]
  rfl

/-- **The output's sort** (support; ledger S0.interface). -/
theorem arrowLocation_sortAt_output (ha : κ a = some A) (hb : κ b = some B) :
    (arrowLocation κ a b).sortAt (rootSite 1) = some B := by
  rw [arrowLocation_eq ha hb]
  show (if rootSite 1 = rootSite 0 then some A else none).or
    ((if rootSite 1 = rootSite 1 then some B else none).or none) = _
  rw [ite_eq_right (Ne.symm rootSite_zero_ne_one), ite_eq_left rfl]
  rfl

/-- **Both roots are case-typed sites of `⊢ A^⊥, B`** (support; ledger S0.interface). -/
theorem arrowLocation_isCaseTyped (ha : κ a = some A) (hb : κ b = some B) :
    (arrowLocation κ a b).IsCaseTyped (rootSite 0) ∧
      (arrowLocation κ a b).IsCaseTyped (rootSite 1) :=
  ⟨⟨A, (arrowLocation_sites ha hb).mpr (.inl rfl), arrowLocation_sortAt_input ha hb⟩,
    ⟨B, (arrowLocation_sites ha hb).mpr (.inr rfl), arrowLocation_sortAt_output ha hb⟩⟩

end ArrowPlacement

/-! ## Typing along a larger location -/

section Mono

variable {L L' : Location S}

/-- **The sort of `{ℓ : τ}` at `ℓ`** (support; ledger S0.interface). -/
theorem single_sortAt_self (ℓ : StableSite) (τ : CaseSort S.Base) :
    (Location.single ℓ τ).sortAt ℓ = some τ :=
  ite_eq_left rfl

/-- **A ray typed at `L` is typed at a location that keeps `L`'s sites and sorts** (support; ledger
S0.universe). -/
theorem RayTyped.mono (hL : ∀ ℓ, L.sites ℓ → L'.sites ℓ ∧ L'.sortAt ℓ = L.sortAt ℓ)
    {Γ : SortCtx S} {r : Term signature} (h : RayTyped S L Γ r) : RayTyped S L' Γ r := by
  rcases h with ⟨b, ℓ, t, rfl, hs, hsort⟩ | hpad
  · obtain ⟨hs', he⟩ := hL ℓ hs
    exact .inl ⟨b, ℓ, t, rfl, hs', he ▸ hsort⟩
  · exact .inr hpad

/-- **A constellation typed at `L` is typed at a location that keeps `L`'s sites and sorts**
(support; ledger S0.universe). -/
theorem Typed.mono (hL : ∀ ℓ, L.sites ℓ → L'.sites ℓ ∧ L'.sortAt ℓ = L.sortAt ℓ)
    {Φ : RawConstellation signature} (h : Typed S L Φ) : Typed S L' Φ := fun k s hs =>
  let ⟨Γ, hΓ⟩ := h k s hs
  ⟨Γ, fun i => (hΓ i).mono hL⟩

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}

/-- **A constellation typed at the input's own location is typed at `⊢ A^⊥, B`** (support; ledger
S0.universe). -/
theorem Typed.arrow_input (ha : κ a = some A) (hb : κ b = some B)
    {Φ : RawConstellation signature} (h : Typed S (Location.single (rootSite 0) A) Φ) :
    Typed S (arrowLocation κ a b) Φ :=
  h.mono fun ℓ hℓ => by
    have hℓ' : ℓ = rootSite 0 := hℓ
    subst hℓ'
    exact ⟨(arrowLocation_sites ha hb).mpr (.inl rfl), (arrowLocation_sortAt_input ha hb).trans
      (single_sortAt_self _ _).symm⟩

/-- **A constellation typed at the output's own location is typed at `⊢ A^⊥, B`** (support; ledger
S0.universe). -/
theorem Typed.arrow_output (ha : κ a = some A) (hb : κ b = some B)
    {Φ : RawConstellation signature} (h : Typed S (Location.single (rootSite 1) B) Φ) :
    Typed S (arrowLocation κ a b) Φ :=
  h.mono fun ℓ hℓ => by
    have hℓ' : ℓ = rootSite 1 := hℓ
    subst hℓ'
    exact ⟨(arrowLocation_sites ha hb).mpr (.inr rfl), (arrowLocation_sortAt_output ha hb).trans
      (single_sortAt_self _ _).symm⟩

end Mono

/-! ## The shape of a single-leaf arrow -/

/-- **The shape of a single-leaf arrow from `i` to `o`** (support; ledger S0.sequent; B19, as R00's
`AdmissibleShaped` gives it branch by branch): every site ray is a `+` ray at `i` or a `−` ray at
`o`, every star holds one of each, and no star holds two rays of one sign at one site. Its other
rays are pads. -/
structure ArrowShape (i o : StableSite) (f : RawConstellation signature) : Prop where
  /-- The site rays: `+` at the input, `−` at the output. -/
  sign : ∀ {k p : Nat} {c : Bool} {ℓ : StableSite} {u : Term signature},
    f.rayRef k p = some (LocalisedStellar.siteRay c ℓ u) → (c = true ∧ ℓ = i) ∨ (c = false ∧ ℓ = o)
  /-- An input ray in every star. -/
  input : ∀ k, Occurs f k → ∃ p π, f.rayRef k p = some (LocalisedStellar.siteRay true i π)
  /-- An output ray in every star. -/
  output : ∀ k, Occurs f k → ∃ p t, f.rayRef k p = some (LocalisedStellar.siteRay false o t)
  /-- One ray of each signed site in each star. -/
  uniq : ∀ {k p p' : Nat} {c : Bool} {ℓ : StableSite} {u u' : Term signature},
    f.rayRef k p = some (LocalisedStellar.siteRay c ℓ u) →
    f.rayRef k p' = some (LocalisedStellar.siteRay c ℓ u') → p = p'

section Shape

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **The constellation of one star of `f`** (support; ledger S0.sequent): `f`'s star `k`, and
nothing else; with two stars or more it keeps one alternative of the split at the input. -/
def starBranch (f : RawConstellation signature) (k : Nat) : RawConstellation signature :=
  fun j => if j = k then f k else none

/-- **The star kept** (support; ledger S0.sequent). -/
theorem starBranch_self (f : RawConstellation signature) (k : Nat) : starBranch f k k = f k :=
  ite_eq_left rfl

/-- **Its rays** (support; ledger S0.sequent). -/
theorem rayRef_starBranch_self (f : RawConstellation signature) (k p : Nat) :
    (starBranch f k).rayRef k p = f.rayRef k p := by
  unfold RawConstellation.rayRef
  rw [starBranch_self]

/-- **No other star** (support; ledger S0.sequent). -/
theorem starBranch_eq_none {f : RawConstellation signature} {k j : Nat} (h : j ≠ k) :
    starBranch f k j = none :=
  ite_eq_right h

/-- **Each star of an R_c-shaped arrow holds a `+` ray at the input** (support; ledger
S0.sequent): one input leaf per star, and the input is `(0, [])`. -/
theorem holdsPlusAt_input (hf : RcShaped κ (arrowPlacement a b) f) {k : Nat} (hk : Occurs f k) :
    HoldsPlusAt f k (rootSite 0) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨p, ⟨ℓ, t, hℓ, he⟩, -⟩ := hf.oneInput k s hs
  rw [inputSite_arrowPlacement] at hℓ
  subst hℓ
  exact ⟨p.val, t, by rw [LocalisedStellar.rayRef_of_some hs, dite_eq_left p.isLt, he]⟩

/-- **The alternatives of an R_c-shaped arrow** (support; ledger S0.H3c): its stars, at the input,
when it has two stars or more. -/
theorem isAlternative_arrow_iff (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) {k : Nat} {d : StableSite} :
    IsAlternative (arrowLocation κ a b) f k d ↔
      d = rootSite 0 ∧ Occurs f k ∧ ∃ k', k' ≠ k ∧ Occurs f k' := by
  constructor
  · intro h
    have hd := inputSite_arrowPlacement.mp (hf.splitsAtInputs k d h)
    obtain ⟨-, ⟨p, u, hp⟩, k', hk', ⟨p', u', hp'⟩⟩ := h
    exact ⟨hd, RawConstellation.isSome_of_rayRef hp, k', hk', RawConstellation.isSome_of_rayRef hp'⟩
  · rintro ⟨rfl, hk, k', hk', hk'o⟩
    exact ⟨⟨A, (arrowLocation_sites ha hb).mpr (.inl rfl), arrowLocation_sortAt_input ha hb⟩,
      holdsPlusAt_input hf hk, k', hk', holdsPlusAt_input hf hk'o⟩

/-- **One star of an R_c-shaped arrow is a branch** (support; ledger S0.sequent): every star that
is no alternative is the star itself, and of the split at the input it keeps one alternative. -/
theorem isBranch_starBranch (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) {k : Nat} (hk : Occurs f k) :
    IsBranch (arrowLocation κ a b) f (starBranch f k) := by
  have halt : ∀ {j : Nat} {d : StableSite}, IsAlternative (arrowLocation κ a b) f j d ↔
      d = rootSite 0 ∧ Occurs f j ∧ ∃ k', k' ≠ j ∧ Occurs f k' :=
    fun {j d} => isAlternative_arrow_iff (k := j) (d := d) ha hb hf
  refine ⟨fun j => ?_, fun j hj => ?_, fun j d hj => ?_, fun j j' d hj hj' hb₁ hb₂ => ?_⟩
  · by_cases h : j = k
    · subst h
      exact .inl (starBranch_self f j)
    · exact .inr (starBranch_eq_none h)
  · by_cases h : j = k
    · subst h
      exact starBranch_self f j
    · rw [starBranch_eq_none h]
      cases hfj : f j with
      | none => rfl
      | some s =>
          have hjo : Occurs f j := by
            unfold Occurs
            rw [hfj]
            rfl
          exact (hj ⟨rootSite 0, halt.mpr ⟨rfl, hjo, k, Ne.symm h, hk⟩⟩).elim
  · obtain ⟨rfl, hjo, k', hk', hk'o⟩ := halt.mp hj
    refine ⟨k, halt.mpr ⟨rfl, hk, ?_⟩, starBranch_self f k⟩
    by_cases h : j = k
    · subst h
      exact ⟨k', hk', hk'o⟩
    · exact ⟨j, h, hjo⟩
  · have hjk : j = k := by
      apply Decidable.byContradiction
      intro h
      rw [starBranch_eq_none h] at hb₁
      have := (halt.mp hj).2.1
      unfold Occurs at this; rw [← hb₁] at this
      cases this
    have hj'k : j' = k := by
      apply Decidable.byContradiction
      intro h
      rw [starBranch_eq_none h] at hb₂
      have := (halt.mp hj').2.1
      unfold Occurs at this; rw [← hb₂] at this
      cases this
    exact hjk.trans hj'k.symm

/-- **An R_c-shaped arrow `A → B` has the shape of a single-leaf arrow** (support; ledger
S0.sequent; B19): each star is a branch (`isBranch_starBranch`), so admissible-shaped in R00's
sense: located at the two leaves, each site ray of the members' sign there (`+` at the input, `−`
at the output), at most one at each, and one at each. -/
theorem arrowShape_of_rcShaped (ha : κ a = some A) (hb : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) : ArrowShape (rootSite 0) (rootSite 1) f where
  sign {k p c ℓ u} h := by
    have hk : Occurs f k := RawConstellation.isSome_of_rayRef h
    have hB := hf.branches _ (isBranch_starBranch ha hb hf hk)
    have h' : (starBranch f k).rayRef k p = some (LocalisedStellar.siteRay c ℓ u) := by
      rw [rayRef_starBranch_self]; exact h
    have hc := hB.sign h'
    rcases hB.located k p _ h' with ⟨c', ℓ', u', hℓ', -, he⟩ | hpad
    · obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
      rcases (placedSites_arrowPlacement ℓ).mp hℓ' with rfl | rfl
      · exact .inl ⟨hc.trans placedSign_arrowPlacement_input, rfl⟩
      · exact .inr ⟨hc.trans placedSign_arrowPlacement_output, rfl⟩
    · exact absurd hpad LocalisedStellar.siteRay_not_plain
  input k hk := by
    have hB := hf.branches _ (isBranch_starBranch ha hb hf hk)
    obtain ⟨k', p, π, hp⟩ := hB.cover (rootSite 0) ((placedSites_arrowPlacement _).mpr (.inl rfl))
    have hk' : k' = k := by
      apply Decidable.byContradiction
      intro h
      have := RawConstellation.isSome_of_rayRef hp
      unfold RawConstellation.rayRef at hp
      rw [starBranch_eq_none h] at hp
      cases hp
    subst hk'
    rw [rayRef_starBranch_self, placedSign_arrowPlacement_input] at hp
    exact ⟨p, π, hp⟩
  output k hk := by
    have hB := hf.branches _ (isBranch_starBranch ha hb hf hk)
    obtain ⟨k', p, t, hp⟩ := hB.cover (rootSite 1) ((placedSites_arrowPlacement _).mpr (.inr rfl))
    have hk' : k' = k := by
      apply Decidable.byContradiction
      intro h
      unfold RawConstellation.rayRef at hp
      rw [starBranch_eq_none h] at hp
      cases hp
    subst hk'
    rw [rayRef_starBranch_self, placedSign_arrowPlacement_output] at hp
    exact ⟨p, t, hp⟩
  uniq {k p p' c ℓ u u'} h h' := by
    have hk : Occurs f k := RawConstellation.isSome_of_rayRef h
    have hB := hf.branches _ (isBranch_starBranch ha hb hf hk)
    have h₁ : (starBranch f k).rayRef k p = some (LocalisedStellar.siteRay c ℓ u) := by
      rw [rayRef_starBranch_self]; exact h
    have h₂ : (starBranch f k).rayRef k p' = some (LocalisedStellar.siteRay c ℓ u') := by
      rw [rayRef_starBranch_self]; exact h'
    have hc := hB.sign h₁
    rw [hc] at h₁ h₂
    exact congrArg Prod.snd (hB.uniq.eq h₁ h₂)

end Shape

/-! ## Skeleton keys and labels, read off the rays -/

section Keys

variable {L : Location S} {M T : RawConstellation signature}

/-- **The key of a ray of an alternative is its bundle** (support; ledger S0.H3c). -/
theorem skelOf_eq_bundle (hs : OneSplit L M T) {n p : Nat} {d : StableSite} {b : Bool}
    {ℓ : StableSite} {t : Term signature} {K : SkelKey} (hd : AltIn L M T n d)
    (hr : (pairUnion M T).rayRef n p = some (LocalisedStellar.siteRay b ℓ t))
    (hK : SkelOf L M T n p K) : K = .bundle (sideOf n) d ℓ b := by
  rcases hK with ⟨d', hd', b', ℓ', t', hr', rfl⟩ | ⟨hn, -⟩
  · rw [hr] at hr'
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr')
    rw [hs _ _ _ hd' hd]
  · exact (hn ⟨d, hd⟩).elim

/-- **Two site rays with one key have one sign and one site** (support; ledger S0.H3c): a bundle
records them, and a ray is its own key. -/
theorem sign_site_eq_of_skelOf {n p n' p' : Nat} {K : SkelKey} (hK : SkelOf L M T n p K)
    (hK' : SkelOf L M T n' p' K) {b b' : Bool} {ℓ ℓ' : StableSite} {t t' : Term signature}
    (hr : (pairUnion M T).rayRef n p = some (LocalisedStellar.siteRay b ℓ t))
    (hr' : (pairUnion M T).rayRef n' p' = some (LocalisedStellar.siteRay b' ℓ' t')) :
    b = b' ∧ ℓ = ℓ' := by
  rcases hK with ⟨d, -, b₁, ℓ₁, t₁, hr₁, rfl⟩ | ⟨-, rfl⟩ <;>
    rcases hK' with ⟨d', -, b₂, ℓ₂, t₂, hr₂, he⟩ | ⟨-, he⟩
  · rw [hr] at hr₁
    rw [hr'] at hr₂
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr₁)
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr₂)
    injection he with _ _ hℓ hb
    exact ⟨hb, hℓ⟩
  · cases he
  · cases he
  · injection he with hn hp
    subst hn hp
    rw [hr] at hr'
    obtain ⟨hb, hℓ, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr')
    exact ⟨hb, hℓ⟩

/-- **Two stars with one label are one star, or alternatives of one side's split** (support; ledger
S0.psh). -/
theorem eq_or_altIn_of_vertexLabelOf {n n' : Nat} {V : VertexLabel}
    (h : VertexLabelOf L M T n V) (h' : VertexLabelOf L M T n' V) :
    n = n' ∨ ∃ d, AltIn L M T n d ∧ AltIn L M T n' d ∧ sideOf n = sideOf n' := by
  rcases h with ⟨d, hd, rfl⟩ | ⟨-, rfl⟩ <;> rcases h' with ⟨d', hd', he⟩ | ⟨-, he⟩
  · injection he with hs hdd
    subst hdd
    exact .inr ⟨d, hd, hd', hs⟩
  · cases he
  · cases he
  · injection he with he
    exact .inl he

/-- **Every site ray has a key**, classically (support; ledger S0.H3c): whether its star is an
alternative is decided by excluded middle. -/
theorem exists_skelOf_of_siteRay {n p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature}
    (hr : (pairUnion M T).rayRef n p = some (LocalisedStellar.siteRay b ℓ t)) :
    ∃ K, SkelOf L M T n p K := by
  by_cases h : ∃ d, AltIn L M T n d
  · obtain ⟨d, hd⟩ := h
    exact ⟨_, .inl ⟨d, hd, b, ℓ, t, hr, rfl⟩⟩
  · exact ⟨_, .inr ⟨h, rfl⟩⟩

/-- **The member's side** (support; ledger S0.H3c): its stars are at the even indices. -/
theorem sideOf_two_mul (k : Nat) : sideOf (2 * k) = false := by
  unfold sideOf
  rw [Nat.mul_mod_right]
  rfl

/-- **The test's side, at `4j + 3`** (support; ledger S0.H3c). -/
theorem sideOf_four_mul_add_three (j : Nat) : sideOf (4 * j + 3) = true := by
  unfold sideOf
  rw [show (4 * j + 3) % 2 = 1 by omega]
  rfl

/-- **A port of a diagram that a link reaches holds a ray with a partner** (support; ledger
S0.duality): the converse of `linkable_of_hasPartner`. -/
theorem hasPartner_of_linkable {δ : PairDiagram L M T} {v : Fin δ.graph.vertexCount} {p : Nat}
    (h : δ.Linkable ⟨v, p⟩) : HasPartner L (pairUnion M T) (δ.map.vertex v) p := by
  obtain ⟨out, d, hv, hp⟩ := h
  cases out
  · change d.target = δ.map.vertex v at hv
    change d.right.index.val = p at hp
    rw [← hv, ← hp]
    exact ⟨d.source, d.left.index.val, _, _, d.right.rayRef_eq, d.left.rayRef_eq, d.link.symm⟩
  · change d.source = δ.map.vertex v at hv
    change d.left.index.val = p at hp
    rw [← hv, ← hp]
    exact ⟨d.target, d.right.index.val, _, _, d.left.rayRef_eq, d.right.rayRef_eq, d.link⟩

end Keys

/-! ## An arrow against a point and consumers

The tests of `⊢ A^⊥, B` are, up to `~E`, a point `[−i(x)]` at the input with consumers `G` at the
output (`G` empty for the co-point `∅`): `pointConsumers i o x G`. In `f ⊎ ([−i(x)] ⊎ G)` the
member's stars are at the even indices, the point at `1`, and the `j`-th consumer at `4j + 3`. An
input ray of `f` links only to the point's ray, and an output ray only to a consumer's: the skeleton
is the path point – `f` – consumers. -/

/-- **A point at `i` with consumers at `o`** (support; ledger S0.sequent): `[−i(x)] ⊎ G`, the tests
of an arrow's sequent in normal form. -/
abbrev pointConsumers (i o : StableSite) (x : Term signature) (G : GuardFamily S) :
    RawConstellation signature :=
  (point i x).disjointUnion (familyConsumers o G)

section ArrowPair

variable {L : Location S} {i o : StableSite} {f : RawConstellation signature}
  {x : Term signature} {G : GuardFamily S}

/-- **The rays of `[−i(x)] ⊎ G`** (support; ledger S0.pres). -/
theorem rayRef_pointConsumers {m p : Nat} {r : Term signature}
    (h : (pointConsumers i o x G).rayRef m p = some r) :
    (m = 0 ∧ p = 0 ∧ r = LocalisedStellar.siteRay false i x) ∨
      (m % 2 = 1 ∧ p = 0 ∧ ∃ hj : m / 2 < G.length,
        r = LocalisedStellar.siteRay true o (G[m / 2]'hj).2) := by
  rcases LocalisedStellar.rayRef_oneRay_union h with h0 | ⟨hm, h1⟩
  · exact .inl h0
  · obtain ⟨rfl, hj, rfl⟩ := rayRef_familyConsumers h1
    exact .inr ⟨hm, rfl, hj, rfl⟩

/-- **The rays of `f ⊎ ([−i(x)] ⊎ G)`** (support; ledger S0.pres): `f`'s at the even stars, the
point's at `(1, 0)`, and the `j`-th consumer's at `(4j + 3, 0)`. -/
theorem rayRef_arrowPair {n p : Nat} {r : Term signature}
    (h : (pairUnion f (pointConsumers i o x G)).rayRef n p = some r) :
    (n % 2 = 0 ∧ f.rayRef (n / 2) p = some r) ∨
      (n = 1 ∧ p = 0 ∧ r = LocalisedStellar.siteRay false i x) ∨
      ∃ j, n = 4 * j + 3 ∧ p = 0 ∧ ∃ hj : j < G.length,
        r = LocalisedStellar.siteRay true o (G[j]'hj).2 := by
  rw [rayRef_pairUnion] at h
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn] at h
    exact .inl ⟨hn, h⟩
  · rw [ite_eq_right hn] at h
    rcases rayRef_pointConsumers h with ⟨h0, rfl, rfl⟩ | ⟨hm, rfl, hj, rfl⟩
    · exact .inr (.inl ⟨by omega, rfl, rfl⟩)
    · exact .inr (.inr ⟨n / 2 / 2, by omega, rfl, hj, rfl⟩)

/-- **The point's ray, at `(1, 0)`** (support; ledger S0.pres). -/
theorem rayRef_arrowPair_point :
    (pairUnion f (pointConsumers i o x G)).rayRef 1 0 =
      some (LocalisedStellar.siteRay false i x) :=
  (rayRef_pairUnion_odd f _ 0 0).trans LocalisedStellar.rayRef_oneRay_union_zero

/-- **The `j`-th consumer's ray, at `(4j + 3, 0)`** (support; ledger S0.pres). -/
theorem rayRef_arrowPair_consumer {j : Nat} (hj : j < G.length) :
    (pairUnion f (pointConsumers i o x G)).rayRef (4 * j + 3) 0 =
      some (LocalisedStellar.siteRay true o (G[j]'hj).2) := by
  rw [show 4 * j + 3 = 2 * (2 * j + 1) + 1 by omega, rayRef_pairUnion_odd,
    LocalisedStellar.rayRef_oneRay_union_odd]
  exact rayRef_familyConsumers_of_lt hj

/-- **The stars of `f ⊎ ([−i(x)] ⊎ G)`** (support; ledger S0.pres). -/
theorem occurs_arrowPair {n : Nat} (h : Occurs (pairUnion f (pointConsumers i o x G)) n) :
    (n % 2 = 0 ∧ Occurs f (n / 2)) ∨ n = 1 ∨ ∃ j, n = 4 * j + 3 ∧ j < G.length := by
  rcases occurs_pairUnion_cases h with h0 | ⟨hn, h1⟩
  · exact .inl h0
  · rcases occurs_pairUnion_cases h1 with ⟨hm, h2⟩ | ⟨hm, h2⟩
    · have := RawConstellation.ofList_isSome_iff.mp h2
      simp only [List.length_singleton] at this
      exact .inr (.inl (by omega))
    · exact .inr (.inr ⟨n / 2 / 2, by omega, occurs_familyConsumers.mp h2⟩)

/-- **The partners of `f ⊎ ([−i(x)] ⊎ G)`** (support; ledger S0.duality), for an arrow from `i` to
`o`: an input ray of `f` and the point's ray, or an output ray of `f` and a consumer's ray, each way
round. -/
theorem partnerC_arrowPair (hio : i ≠ o) (hf : ArrowShape i o f) {n p m q : Nat}
    (h : PartnerC L (pairUnion f (pointConsumers i o x G)) n p m q) :
    (n % 2 = 0 ∧ (∃ π, f.rayRef (n / 2) p = some (LocalisedStellar.siteRay true i π)) ∧
        m = 1 ∧ q = 0) ∨
      (n = 1 ∧ p = 0 ∧ m % 2 = 0 ∧
        ∃ π, f.rayRef (m / 2) q = some (LocalisedStellar.siteRay true i π)) ∨
      (n % 2 = 0 ∧ (∃ t, f.rayRef (n / 2) p = some (LocalisedStellar.siteRay false o t)) ∧
        ∃ j, m = 4 * j + 3 ∧ q = 0 ∧ j < G.length) ∨
      ((∃ j, n = 4 * j + 3 ∧ p = 0 ∧ j < G.length) ∧ m % 2 = 0 ∧
        ∃ t, f.rayRef (m / 2) q = some (LocalisedStellar.siteRay false o t)) := by
  obtain ⟨xr, yr, hx, hy, c, ℓ, t, u, rfl, rfl, -, -, -⟩ := h
  rcases rayRef_arrowPair hx with ⟨hn, hx'⟩ | ⟨rfl, rfl, he⟩ | ⟨j, rfl, rfl, hj, he⟩ <;>
    rcases rayRef_arrowPair hy with ⟨hm, hy'⟩ | ⟨rfl, rfl, he'⟩ | ⟨j', rfl, rfl, hj', he'⟩
  · rcases hf.sign hx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hf.sign hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h1
    · exact (hio h2).elim
    · exact (hio h2.symm).elim
    · cases h1
  · obtain ⟨h1, rfl, -⟩ := LocalisedStellar.siteRay_inj he'
    have hc : c = true := by cases c <;> first | rfl | cases h1
    subst hc
    exact .inl ⟨hn, ⟨t, hx'⟩, rfl, rfl⟩
  · obtain ⟨h1, rfl, -⟩ := LocalisedStellar.siteRay_inj he'
    have hc : c = false := by cases c <;> first | rfl | cases h1
    subst hc
    exact .inr (.inr (.inl ⟨hn, ⟨t, hx'⟩, j', rfl, rfl, hj'⟩))
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inr (.inl ⟨rfl, rfl, hm, u, hy'⟩)
  · obtain ⟨h1, -, -⟩ := LocalisedStellar.siteRay_inj he
    obtain ⟨h2, -, -⟩ := LocalisedStellar.siteRay_inj he'
    subst h1
    cases h2
  · obtain ⟨-, h1, -⟩ := LocalisedStellar.siteRay_inj he
    obtain ⟨-, h2, -⟩ := LocalisedStellar.siteRay_inj he'
    exact (hio (h1.symm.trans h2)).elim
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inr (.inr (.inr ⟨⟨j, rfl, rfl, hj⟩, hm, u, hy'⟩))
  · obtain ⟨-, h1, -⟩ := LocalisedStellar.siteRay_inj he
    obtain ⟨-, h2, -⟩ := LocalisedStellar.siteRay_inj he'
    exact (hio (h2.symm.trans h1)).elim
  · obtain ⟨h1, -, -⟩ := LocalisedStellar.siteRay_inj he
    obtain ⟨h2, -, -⟩ := LocalisedStellar.siteRay_inj he'
    subst h1
    cases h2

/-- **The point's ray is a partner of every input ray** (support; ledger S0.duality). -/
theorem partnerC_arrowPair_input (hct : L.IsCaseTyped i) (hx : PlainTerm x) {k p : Nat}
    {π : Term signature} (h : f.rayRef k p = some (LocalisedStellar.siteRay true i π))
    (hπ : PlainTerm π) : PartnerC L (pairUnion f (pointConsumers i o x G)) (2 * k) p 1 0 :=
  ⟨_, _, (rayRef_pairUnion_even f _ k p).trans h, rayRef_arrowPair_point, true, i, π, x, rfl, rfl,
    hπ, hx, .inl hct⟩

/-- **A consumer's ray is a partner of every output ray** (support; ledger S0.duality). -/
theorem partnerC_arrowPair_output (hct : L.IsCaseTyped o) {k p j : Nat} {t : Term signature}
    (h : f.rayRef k p = some (LocalisedStellar.siteRay false o t)) (ht : PlainTerm t)
    (hj : j < G.length) (hg : PlainTerm (G[j]'hj).2) :
    PartnerC L (pairUnion f (pointConsumers i o x G)) (2 * k) p (4 * j + 3) 0 :=
  ⟨_, _, (rayRef_pairUnion_even f _ k p).trans h, rayRef_arrowPair_consumer hj, false, o, t, _, rfl,
    rfl, ht, hg, .inl hct⟩

/-- **The test's `+` rays are the consumers'** (support; ledger S0.H3c). -/
theorem holdsPlusAt_pointConsumers {m : Nat} {d : StableSite} :
    HoldsPlusAt (pointConsumers i o x G) m d ↔ d = o ∧ m % 2 = 1 ∧ m / 2 < G.length := by
  constructor
  · rintro ⟨p, u, h⟩
    rcases rayRef_pointConsumers h with ⟨-, -, he⟩ | ⟨hm, -, hj, he⟩
    · cases (LocalisedStellar.siteRay_inj he).1
    · exact ⟨(LocalisedStellar.siteRay_inj he).2.1, hm, hj⟩
  · rintro ⟨rfl, hm, hj⟩
    have e : 2 * (m / 2) + 1 = m := by omega
    have h := LocalisedStellar.rayRef_oneRay_union_odd (c := false) (ℓ := i) (s := x)
      (Φ := familyConsumers d G) (m / 2) 0
    rw [e] at h
    exact ⟨0, _, h.trans (rayRef_familyConsumers_of_lt hj)⟩

/-- **The test's star `m`, a consumer** (support; ledger S0.pres). -/
theorem pointConsumers_of_odd {m : Nat} (hm : m % 2 = 1) (hj : m / 2 < G.length) :
    pointConsumers i o x G m =
      some (unaryStar (LocalisedStellar.siteRay true o (G[m / 2]'hj).2)) := by
  have e : m = 2 * (m / 2) + 1 := by omega
  show RawConstellation.disjointUnion _ _ m = _
  conv => lhs; rw [e]
  rw [RawConstellation.disjointUnion_odd]
  exact familyConsumers_of_lt hj

/-- **The test's splits are well-shaped** (support; ledger S0.H3c): its alternatives are the
consumers, at `o`, with one guard each, pairwise non-unifiable, and even profiles. -/
theorem splitsWellShaped_pointConsumers (hct : L.IsCaseTyped o) (hdisj : DisjointFamily S G)
    (hG : ∀ g ∈ G, PlainTerm g.2) : SplitsWellShaped L (pointConsumers i o x G) := by
  have hguard : ∀ {m d p g}, GuardAt (pointConsumers i o x G) m d p g →
      p = 0 ∧ m % 2 = 1 ∧ ∃ hj : m / 2 < G.length, g = (G[m / 2]'hj).2 := by
    intro m d p g h
    rcases rayRef_pointConsumers h with ⟨-, -, he⟩ | ⟨hm, rfl, hj, he⟩
    · cases (LocalisedStellar.siteRay_inj he).1
    · exact ⟨rfl, hm, hj, (LocalisedStellar.siteRay_inj he).2.2⟩
  have hsite : ∀ {m d}, IsAlternative L (pointConsumers i o x G) m d → d = o :=
    fun h => (holdsPlusAt_pointConsumers.mp h.2.1).1
  refine ⟨fun m d _ p p' g g' h h' => (hguard h).1.trans (hguard h').1.symm, ?_,
    fun m d d' h h' => (hsite h).trans (hsite h').symm, ?_⟩
  · intro m m' d _ _ hne p p' g g' h h'
    obtain ⟨-, hm, hj, rfl⟩ := hguard h
    obtain ⟨-, hm', hj', rfl⟩ := hguard h'
    have hne' : m / 2 ≠ m' / 2 := fun e => hne (by omega)
    rcases Nat.lt_or_ge (m / 2) (m' / 2) with hlt | hge
    · exact List.pairwise_iff_getElem.mp hdisj _ _ hj hj' hlt
    · exact fun hu => List.pairwise_iff_getElem.mp hdisj _ _ hj' hj (by omega) hu.symm
  · intro m m' d s s' h h' hs hs'
    obtain ⟨-, hm, hj⟩ := holdsPlusAt_pointConsumers.mp h.2.1
    obtain ⟨-, hm', hj'⟩ := holdsPlusAt_pointConsumers.mp h'.2.1
    rw [pointConsumers_of_odd hm hj] at hs
    rw [pointConsumers_of_odd hm' hj'] at hs'
    cases hs
    cases hs'
    refine evenProfiles_of_agree (L := L) rfl fun p r r' hr hr' => ?_
    rw [starRayAt_unaryStar hr, starRayAt_unaryStar hr']
    exact .inr ⟨true, o, _, _, hct, hG _ (List.getElem_mem hj), hG _ (List.getElem_mem hj'), rfl,
      rfl⟩

/-- **The member's alternatives are at the input** (support; ledger S0.H3c). -/
theorem eq_of_isAlternative_arrow (hf : ArrowShape i o f) {k : Nat} {d : StableSite}
    (h : IsAlternative L f k d) : d = i := by
  obtain ⟨-, ⟨p, u, hp⟩, -⟩ := h
  rcases hf.sign hp with ⟨-, rfl⟩ | ⟨h1, -⟩
  · rfl
  · cases h1

/-- **One split per star** (support; ledger S0.H3c): the member's at the input, the test's at the
output. -/
theorem oneSplit_arrowPair (hf : ArrowShape i o f) : OneSplit L f (pointConsumers i o x G) := by
  rintro n d d' (⟨hn, hd⟩ | ⟨hn, hd⟩) (⟨hn', hd'⟩ | ⟨hn', hd'⟩)
  · exact (eq_of_isAlternative_arrow hf hd).trans (eq_of_isAlternative_arrow hf hd').symm
  · omega
  · omega
  · exact (holdsPlusAt_pointConsumers.mp hd.2.1).1.trans
      (holdsPlusAt_pointConsumers.mp hd'.2.1).1.symm

/-- **With a second star, a star of the member is an alternative at the input** (support; ledger
S0.H3c). -/
theorem altIn_arrowPair_member (hct : L.IsCaseTyped i) (hf : ArrowShape i o f) {k k' : Nat}
    (hk : Occurs f k) (hk' : Occurs f k') (hne : k' ≠ k) :
    AltIn L f (pointConsumers i o x G) (2 * k) i := by
  refine .inl ⟨by omega, ?_⟩
  rw [show 2 * k / 2 = k by omega]
  obtain ⟨p, π, hp⟩ := hf.input k hk
  obtain ⟨p', π', hp'⟩ := hf.input k' hk'
  exact ⟨hct, ⟨p, π, hp⟩, k', hne, ⟨p', π', hp'⟩⟩

/-- **With a second consumer, a consumer is an alternative at the output** (support; ledger
S0.H3c). -/
theorem altIn_arrowPair_consumer (hct : L.IsCaseTyped o) {j j' : Nat} (hj : j < G.length)
    (hj' : j' < G.length) (hne : j' ≠ j) :
    AltIn L f (pointConsumers i o x G) (4 * j + 3) o := by
  refine .inr ⟨by omega, ?_⟩
  rw [show (4 * j + 3) / 2 = 2 * j + 1 by omega]
  refine ⟨hct, holdsPlusAt_pointConsumers.mpr ⟨rfl, by omega, by omega⟩, 2 * j' + 1,
    fun e => hne (by omega), holdsPlusAt_pointConsumers.mpr ⟨rfl, by omega, by omega⟩⟩

/-- **The point is no alternative** (support; ledger S0.H3c): it holds no `+` ray. -/
theorem not_altIn_arrowPair_point (d : StableSite) :
    ¬ AltIn L f (pointConsumers i o x G) 1 d := by
  rintro (⟨h, -⟩ | ⟨-, -, h, -⟩)
  · omega
  · have := (holdsPlusAt_pointConsumers.mp h).2.1
    omega

/-- **The input rays of the member share one key** (support; ledger S0.H3c): one star has one
input ray, and two stars are alternatives of the split at the input. -/
theorem skelOf_input_eq (hct : L.IsCaseTyped i) (hf : ArrowShape i o f) {k k' p p' : Nat}
    {π π' : Term signature} (h : f.rayRef k p = some (LocalisedStellar.siteRay true i π))
    (h' : f.rayRef k' p' = some (LocalisedStellar.siteRay true i π')) {K K' : SkelKey}
    (hK : SkelOf L f (pointConsumers i o x G) (2 * k) p K)
    (hK' : SkelOf L f (pointConsumers i o x G) (2 * k') p' K') : K = K' := by
  have hs := oneSplit_arrowPair (L := L) (x := x) (G := G) hf
  by_cases hkk : k = k'
  · subst hkk
    obtain rfl := hf.uniq h h'
    exact skelOf_unique hs hK hK'
  · have hk := RawConstellation.isSome_of_rayRef h
    have hk' := RawConstellation.isSome_of_rayRef h'
    rw [skelOf_eq_bundle hs (altIn_arrowPair_member hct hf hk hk' (Ne.symm hkk))
        ((rayRef_pairUnion_even f _ k p).trans h) hK,
      skelOf_eq_bundle hs (altIn_arrowPair_member hct hf hk' hk hkk)
        ((rayRef_pairUnion_even f _ k' p').trans h') hK']
    rw [sideOf_two_mul, sideOf_two_mul]

/-- **The output rays of the member share one key** (support; ledger S0.H3c). -/
theorem skelOf_output_eq (hct : L.IsCaseTyped i) (hf : ArrowShape i o f) {k k' p p' : Nat}
    {t t' : Term signature} (h : f.rayRef k p = some (LocalisedStellar.siteRay false o t))
    (h' : f.rayRef k' p' = some (LocalisedStellar.siteRay false o t')) {K K' : SkelKey}
    (hK : SkelOf L f (pointConsumers i o x G) (2 * k) p K)
    (hK' : SkelOf L f (pointConsumers i o x G) (2 * k') p' K') : K = K' := by
  have hs := oneSplit_arrowPair (L := L) (x := x) (G := G) hf
  by_cases hkk : k = k'
  · subst hkk
    obtain rfl := hf.uniq h h'
    exact skelOf_unique hs hK hK'
  · have hk := RawConstellation.isSome_of_rayRef h
    have hk' := RawConstellation.isSome_of_rayRef h'
    rw [skelOf_eq_bundle hs (altIn_arrowPair_member hct hf hk hk' (Ne.symm hkk))
        ((rayRef_pairUnion_even f _ k p).trans h) hK,
      skelOf_eq_bundle hs (altIn_arrowPair_member hct hf hk' hk hkk)
        ((rayRef_pairUnion_even f _ k' p').trans h') hK']
    rw [sideOf_two_mul, sideOf_two_mul]

/-- **The consumers' rays share one key** (support; ledger S0.H3c). -/
theorem skelOf_consumer_eq (hct : L.IsCaseTyped o) (hf : ArrowShape i o f) {j j' : Nat}
    (hj : j < G.length) (hj' : j' < G.length) {K K' : SkelKey}
    (hK : SkelOf L f (pointConsumers i o x G) (4 * j + 3) 0 K)
    (hK' : SkelOf L f (pointConsumers i o x G) (4 * j' + 3) 0 K') : K = K' := by
  have hs := oneSplit_arrowPair (L := L) (x := x) (G := G) hf
  by_cases hjj : j = j'
  · subst hjj
    exact skelOf_unique hs hK hK'
  · rw [skelOf_eq_bundle hs (altIn_arrowPair_consumer hct hj hj' (Ne.symm hjj))
        (rayRef_arrowPair_consumer hj) hK,
      skelOf_eq_bundle hs (altIn_arrowPair_consumer hct hj' hj hjj)
        (rayRef_arrowPair_consumer hj') hK']
    rw [sideOf_four_mul_add_three, sideOf_four_mul_add_three]

/-- **The point's key is its ray** (support; ledger S0.H3c). -/
theorem skelOf_arrowPair_point {K : SkelKey} (hK : SkelOf L f (pointConsumers i o x G) 1 0 K) :
    K = .ray 1 0 := by
  rcases hK with ⟨d, hd, -⟩ | ⟨-, rfl⟩
  · exact (not_altIn_arrowPair_point d hd).elim
  · rfl

/-- **The member's rays in the pair** (support; ledger S0.pres). -/
theorem rayRef_arrowPair_of_even {n p : Nat} (hn : n % 2 = 0) :
    (pairUnion f (pointConsumers i o x G)).rayRef n p = f.rayRef (n / 2) p := by
  rw [rayRef_pairUnion, ite_eq_left hn]

/-- **The partners of the pair, with the sign and site of the first ray** (support; ledger
S0.duality): an input ray (`+` at `i`), the point's ray (`−` at `i`), an output ray (`−` at `o`)
or a consumer's ray (`+` at `o`), each with its partners (`partnerC_arrowPair`). -/
theorem partnerC_arrowPair_signed (hio : i ≠ o) (hf : ArrowShape i o f) {n p m q : Nat}
    (h : PartnerC L (pairUnion f (pointConsumers i o x G)) n p m q) {b : Bool} {ℓ : StableSite}
    {t : Term signature}
    (hr : (pairUnion f (pointConsumers i o x G)).rayRef n p =
      some (LocalisedStellar.siteRay b ℓ t)) :
    ((b = true ∧ ℓ = i) ∧ n % 2 = 0 ∧ m = 1 ∧ q = 0 ∧
        ∃ π, f.rayRef (n / 2) p = some (LocalisedStellar.siteRay true i π)) ∨
      ((b = false ∧ ℓ = i) ∧ n = 1 ∧ p = 0 ∧ m % 2 = 0 ∧
        ∃ π, f.rayRef (m / 2) q = some (LocalisedStellar.siteRay true i π)) ∨
      ((b = false ∧ ℓ = o) ∧ n % 2 = 0 ∧
        (∃ t, f.rayRef (n / 2) p = some (LocalisedStellar.siteRay false o t)) ∧
        ∃ c, m = 4 * c + 3 ∧ q = 0 ∧ c < G.length) ∨
      ((b = true ∧ ℓ = o) ∧ (∃ c, n = 4 * c + 3 ∧ p = 0 ∧ c < G.length) ∧ m % 2 = 0 ∧
        ∃ t, f.rayRef (m / 2) q = some (LocalisedStellar.siteRay false o t)) := by
  rcases partnerC_arrowPair hio hf h with ⟨hn, ⟨π, hπ⟩, rfl, rfl⟩ | ⟨rfl, rfl, hm, hπ⟩ |
      ⟨hn, ⟨t', ht'⟩, hc⟩ | ⟨⟨c, rfl, rfl, hc⟩, hm, ht'⟩
  · rw [rayRef_arrowPair_of_even hn, hπ] at hr
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr)
    exact .inl ⟨⟨rfl, rfl⟩, hn, rfl, rfl, π, hπ⟩
  · rw [rayRef_arrowPair_point] at hr
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr)
    exact .inr (.inl ⟨⟨rfl, rfl⟩, rfl, rfl, hm, hπ⟩)
  · rw [rayRef_arrowPair_of_even hn, ht'] at hr
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr)
    exact .inr (.inr (.inl ⟨⟨rfl, rfl⟩, hn, ⟨t', ht'⟩, hc⟩))
  · rw [rayRef_arrowPair_consumer hc] at hr
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr)
    exact .inr (.inr (.inr ⟨⟨rfl, rfl⟩, ⟨c, rfl, rfl, hc⟩, hm, ht'⟩))

/-- **H3_c on the pair** (support; ledger S0.H3c): the splits are the member's at the input and
the consumers' at the output (`splitsWellShaped_pointConsumers`); rays with one key have one sign
and site (`sign_site_eq_of_skelOf`), so are of one kind, whose partners share a key: the point's
ray, or the input rays, the output rays or the consumers' rays (`skelOf_input_eq`,
`skelOf_output_eq`, `skelOf_consumer_eq`); and a ray meets each star in one ray at most. -/
theorem h3c_arrowPair (hio : i ≠ o) (hcti : L.IsCaseTyped i) (hcto : L.IsCaseTyped o)
    (hf : ArrowShape i o f) (hfs : SplitsWellShaped L f) (hdisj : DisjointFamily S G)
    (hG : ∀ g ∈ G, PlainTerm g.2) : H3c L f (pointConsumers i o x G) := by
  refine ⟨hfs, splitsWellShaped_pointConsumers hcto hdisj hG, ?_, ?_⟩
  · intro k p k' p' j q j' q' K K₁ K₂ hK hK' hP hP' hK₁ hK₂
    obtain ⟨_, _, hr, -, b, ℓ, t, u, rfl, -, -⟩ := id hP
    obtain ⟨_, _, hr', -, b', ℓ', t', u', rfl, -, -⟩ := id hP'
    obtain ⟨rfl, rfl⟩ := sign_site_eq_of_skelOf hK hK' hr hr'
    rcases partnerC_arrowPair_signed hio hf hP hr with
        ⟨⟨hb, hℓ⟩, -, rfl, rfl, -⟩ | ⟨⟨hb, hℓ⟩, -, -, hj, π, hπ⟩ |
        ⟨⟨hb, hℓ⟩, -, -, c, rfl, rfl, hc⟩ | ⟨⟨hb, hℓ⟩, -, hj, t₁, ht₁⟩ <;>
      rcases partnerC_arrowPair_signed hio hf hP' hr' with
        ⟨⟨hb', hℓ'⟩, -, rfl, rfl, -⟩ | ⟨⟨hb', hℓ'⟩, -, -, hj', π', hπ'⟩ |
        ⟨⟨hb', hℓ'⟩, -, -, c', rfl, rfl, hc'⟩ | ⟨⟨hb', hℓ'⟩, -, hj', t₁', ht₁'⟩ <;>
      first
        | exact absurd (hb.symm.trans hb') (by decide)
        | exact absurd (hℓ.symm.trans hℓ') hio
        | exact absurd (hℓ.symm.trans hℓ') (Ne.symm hio)
        | skip
    · exact (skelOf_arrowPair_point hK₁).trans (skelOf_arrowPair_point hK₂).symm
    · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', j' = 2 * m' := ⟨j' / 2, by omega⟩
      rw [show 2 * m / 2 = m by omega] at hπ
      rw [show 2 * m' / 2 = m' by omega] at hπ'
      exact skelOf_input_eq hcti hf hπ hπ' hK₁ hK₂
    · exact skelOf_consumer_eq hcto hf hc hc' hK₁ hK₂
    · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', j' = 2 * m' := ⟨j' / 2, by omega⟩
      rw [show 2 * m / 2 = m by omega] at ht₁
      rw [show 2 * m' / 2 = m' by omega] at ht₁'
      exact skelOf_output_eq hcti hf ht₁ ht₁' hK₁ hK₂
  · intro k p j q q' hP hP'
    have hP₀ := hP
    obtain ⟨_, _, hr, -, b, ℓ, t, u, rfl, -, -⟩ := hP₀
    rcases partnerC_arrowPair_signed hio hf hP hr with
        ⟨⟨hb, hℓ⟩, -, -, rfl, -⟩ | ⟨⟨hb, hℓ⟩, -, -, -, π, hπ⟩ |
        ⟨⟨hb, hℓ⟩, -, -, c, -, rfl, -⟩ | ⟨⟨hb, hℓ⟩, -, -, t₁, ht₁⟩ <;>
      rcases partnerC_arrowPair_signed hio hf hP' hr with
        ⟨⟨hb', hℓ'⟩, -, -, hq', -⟩ | ⟨⟨hb', hℓ'⟩, -, -, -, π', hπ'⟩ |
        ⟨⟨hb', hℓ'⟩, -, -, c', -, hq', -⟩ | ⟨⟨hb', hℓ'⟩, -, -, t₁', ht₁'⟩ <;>
      first
        | exact absurd (hb.symm.trans hb') (by decide)
        | exact absurd (hℓ.symm.trans hℓ') hio
        | exact absurd (hℓ.symm.trans hℓ') (Ne.symm hio)
        | skip
    · exact hq'.symm
    · exact hf.uniq hπ hπ'
    · exact hq'.symm
    · exact hf.uniq ht₁ ht₁'

/-- **Every site of a site ray of the pair is case-typed** (support; ledger S0.universe): the input
or the output. -/
theorem isCaseTyped_of_rayRef_arrowPair (hcti : L.IsCaseTyped i) (hcto : L.IsCaseTyped o)
    (hf : ArrowShape i o f) {n p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature}
    (h : (pairUnion f (pointConsumers i o x G)).rayRef n p =
      some (LocalisedStellar.siteRay b ℓ t)) : L.IsCaseTyped ℓ := by
  rcases rayRef_arrowPair h with ⟨-, h'⟩ | ⟨-, -, he⟩ | ⟨j, -, -, hj, he⟩
  · rcases hf.sign h' with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hcti
    · exact hcto
  · rw [(LocalisedStellar.siteRay_inj he).2.1]
    exact hcti
  · rw [(LocalisedStellar.siteRay_inj he).2.1]
    exact hcto

/-- **`BundleRaysApart` holds on the pair** (support; ledger S0.H3c): every site is case-typed. -/
theorem bundleRaysApart_arrowPair (hcti : L.IsCaseTyped i) (hcto : L.IsCaseTyped o)
    (hf : ArrowShape i o f) : BundleRaysApart L f (pointConsumers i o x G) :=
  fun _ _ _ _ _ _ _ _ _ hr _ _ _ => .inr (isCaseTyped_of_rayRef_arrowPair hcti hcto hf hr)

/-- **`BundleRaysReached` holds on the pair** (support; ledger S0.H3c), likewise. -/
theorem bundleRaysReached_arrowPair (hcti : L.IsCaseTyped i) (hcto : L.IsCaseTyped o)
    (hf : ArrowShape i o f) : BundleRaysReached L f (pointConsumers i o x G) :=
  fun _ _ _ _ _ _ _ _ _ _ hr _ => .inl (isCaseTyped_of_rayRef_arrowPair hcti hcto hf hr)

/-- **The test has finite support** (support; ledger S0.universe). -/
theorem supportBelow_pointConsumers :
    (pointConsumers i o x G).SupportBelow (2 * G.length + 2) := by
  intro m hm
  rcases occurs_pairUnion_cases (M := point i x) (T := familyConsumers o G) hm with
    ⟨h2, h0⟩ | ⟨h2, h1⟩
  · have := RawConstellation.ofList_isSome_iff.mp h0
    simp only [List.length_singleton] at this
    omega
  · have := occurs_familyConsumers.mp h1
    omega

end ArrowPair

/-! ## A skeleton with two links in a row is a forest -/

section PathForest

variable {L : Location S} {M T : RawConstellation signature}

/-- **The traversals of a path of two links that follow one another without going back**
(support; ledger S0.H3c): `K₀ → K₁` then `K₂ → K₃`, or `K₃ → K₂` then `K₁ → K₀`. -/
theorem next_of_path {K₀ K₁ K₂ K₃ : SkelKey} (h01 : K₀.vertex ≠ K₁.vertex)
    (h12 : K₁.vertex = K₂.vertex) (h23 : K₂.vertex ≠ K₃.vertex) (h03 : K₀.vertex ≠ K₃.vertex)
    {d d' : SkelKey × SkelKey}
    (hd : d = (K₀, K₁) ∨ d = (K₁, K₀) ∨ d = (K₂, K₃) ∨ d = (K₃, K₂))
    (hd' : d' = (K₀, K₁) ∨ d' = (K₁, K₀) ∨ d' = (K₂, K₃) ∨ d' = (K₃, K₂))
    (hv : d'.1.vertex = d.2.vertex) (hb : d' ≠ (d.2, d.1)) :
    (d = (K₀, K₁) ∧ d' = (K₂, K₃)) ∨ (d = (K₃, K₂) ∧ d' = (K₁, K₀)) := by
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl | rfl <;>
    simp only at hv hb <;> rw [← h12] at h23 <;> (try rw [← h12] at hv) <;>
    first
      | exact absurd rfl hb
      | exact (h01 hv).elim
      | exact (h01 hv.symm).elim
      | exact (h23 hv).elim
      | exact (h23 hv.symm).elim
      | exact (h03 hv).elim
      | exact (h03 hv.symm).elim
      | exact .inl ⟨rfl, rfl⟩
      | exact .inr ⟨rfl, rfl⟩

/-- **A skeleton whose links form a path of two, `K₀ – K₁` and `K₂ – K₃` with `K₁` and `K₂` on one
vertex, is a forest** (support; ledger S0.H3c): a walk that does not go back can cross the path once
at most, from one end to the other. -/
theorem skeletonForest_of_path {K₀ K₁ K₂ K₃ : SkelKey} (h01 : K₀.vertex ≠ K₁.vertex)
    (h12 : K₁.vertex = K₂.vertex) (h23 : K₂.vertex ≠ K₃.vertex) (h03 : K₀.vertex ≠ K₃.vertex)
    (h : ∀ K K', SkelLink L M T K K' →
      (K, K') = (K₀, K₁) ∨ (K, K') = (K₁, K₀) ∨ (K, K') = (K₂, K₃) ∨ (K, K') = (K₃, K₂)) :
    SkeletonForest L M T := by
  have h13 : K₁.vertex ≠ K₃.vertex := fun e => h23 (h12.symm.trans e)
  have hdist : ∀ {d : SkelKey × SkelKey},
      (d = (K₀, K₁) ∨ d = (K₁, K₀) ∨ d = (K₂, K₃) ∨ d = (K₃, K₂)) → d.1.vertex ≠ d.2.vertex := by
    rintro d (rfl | rfl | rfl | rfl)
    · exact h01
    · exact fun e => h01 e.symm
    · exact h23
    · exact fun e => h23 e.symm
  intro V ds hw
  match ds, hw with
  | [d], hw =>
      obtain ⟨hl, h1, h2⟩ := hw
      exact hdist (h _ _ hl) (h1.trans h2.symm)
  | [(A, B), (A', B')], hw =>
      obtain ⟨hl, h1, hv, hb, hl', -, h2⟩ := hw
      rcases next_of_path h01 h12 h23 h03 (h _ _ hl) (h _ _ hl') hv hb with
        ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp only [Prod.mk.injEq] at e e'
      · obtain ⟨rfl, rfl⟩ := e
        obtain ⟨rfl, rfl⟩ := e'
        exact h03 (h1.trans h2.symm)
      · obtain ⟨rfl, rfl⟩ := e
        obtain ⟨rfl, rfl⟩ := e'
        exact h03 (h2.trans h1.symm)
  | (A, B) :: (A', B') :: (A'', B'') :: ds, hw =>
      obtain ⟨hl, -, hv, hb, hl', -, hv', hb', hrest⟩ := hw
      have hl'' : SkelLink L M T A'' B'' := by
        cases ds with
        | nil => exact hrest.1
        | cons _ _ => exact hrest.1
      rcases next_of_path h01 h12 h23 h03 (h _ _ hl) (h _ _ hl') hv hb with
        ⟨-, e⟩ | ⟨-, e⟩ <;>
        rcases next_of_path h01 h12 h23 h03 (h _ _ hl') (h _ _ hl'') hv' hb' with
          ⟨e', -⟩ | ⟨e', -⟩ <;> simp only [Prod.mk.injEq] at e e'
      · exact h01 ((congrArg SkelKey.vertex (e'.1.symm.trans e.1)).trans h12.symm)
      · exact h23 (congrArg SkelKey.vertex (e.1.symm.trans e'.1))
      · exact h01 (congrArg SkelKey.vertex (e'.1.symm.trans e.1))
      · exact h13 (congrArg SkelKey.vertex (e.1.symm.trans e'.1))

end PathForest

/-! ## The skeleton of an arrow against a point and consumers is a tree -/

section ArrowTree

variable {L : Location S} {i o : StableSite} {f : RawConstellation signature}
  {x : Term signature} {G : GuardFamily S}

/-- **The point's label is its star** (support; ledger S0.psh). -/
theorem vertexLabelOf_arrowPair_point :
    VertexLabelOf L f (pointConsumers i o x G) 1 (.star 1) :=
  (vertexLabelOf_iff_of_noAlt not_altIn_arrowPair_point _).mpr rfl

/-- **The point's ray is its own key** (support; ledger S0.H3c). -/
theorem skelOf_arrowPair_point_ray : SkelOf L f (pointConsumers i o x G) 1 0 (.ray 1 0) :=
  .inr ⟨fun ⟨d, hd⟩ => not_altIn_arrowPair_point d hd, rfl⟩

/-- **The links of the skeleton** (support; ledger S0.H3c): from the point's ray to the input
rays' key `Kfi`, and, with consumers, from the output rays' key `Kfo` to the consumers' key `Kc`,
each way round. `Kfi` and `Kfo` are the keys of one star's two rays; `Kc` is the consumers' key. -/
theorem skelLink_arrowPair_cases (hio : i ≠ o) (hcti : L.IsCaseTyped i) (hf : ArrowShape i o f)
    {k₀ p₀ p₁ : Nat} {π₀ t₀ : Term signature}
    (h₀ : f.rayRef k₀ p₀ = some (LocalisedStellar.siteRay true i π₀))
    (h₁ : f.rayRef k₀ p₁ = some (LocalisedStellar.siteRay false o t₀)) {Kfi Kfo Kc : SkelKey}
    (hKi : SkelOf L f (pointConsumers i o x G) (2 * k₀) p₀ Kfi)
    (hKo : SkelOf L f (pointConsumers i o x G) (2 * k₀) p₁ Kfo)
    (hKc : ∀ c, c < G.length → ∀ K, SkelOf L f (pointConsumers i o x G) (4 * c + 3) 0 K → K = Kc)
    {K K' : SkelKey} (h : SkelLink L f (pointConsumers i o x G) K K') :
    (K, K') = (.ray 1 0, Kfi) ∨ (K, K') = (Kfi, .ray 1 0) ∨
      (0 < G.length ∧ ((K, K') = (Kfo, Kc) ∨ (K, K') = (Kc, Kfo))) := by
  obtain ⟨k, p, j, q, hk, hj, hP⟩ := h
  rcases partnerC_arrowPair hio hf hP with ⟨hev, ⟨π, hπ⟩, rfl, rfl⟩ | ⟨rfl, rfl, hev, π, hπ⟩ |
      ⟨hev, ⟨t, ht⟩, c, rfl, rfl, hc⟩ | ⟨⟨c, rfl, rfl, hc⟩, hev, t, ht⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    rw [show 2 * m / 2 = m by omega] at hπ
    rw [skelOf_input_eq hcti hf hπ h₀ hk hKi, skelOf_arrowPair_point hj]
    exact .inr (.inl rfl)
  · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
    rw [show 2 * m / 2 = m by omega] at hπ
    rw [skelOf_input_eq hcti hf hπ h₀ hj hKi, skelOf_arrowPair_point hk]
    exact .inl rfl
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    rw [show 2 * m / 2 = m by omega] at ht
    rw [skelOf_output_eq hcti hf ht h₁ hk hKo, hKc c hc _ hj]
    exact .inr (.inr ⟨by omega, .inl rfl⟩)
  · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
    rw [show 2 * m / 2 = m by omega] at ht
    rw [skelOf_output_eq hcti hf ht h₁ hj hKo, hKc c hc _ hk]
    exact .inr (.inr ⟨by omega, .inr rfl⟩)

/-- **The skeleton is a forest** (support; ledger S0.H3c): one link, from the point to the input
rays' key, with no consumer; a path of two links, through the member's skeleton vertex, with
consumers (`skeletonForest_of_link`, `skeletonForest_of_path`). -/
theorem skeletonForest_arrowPair (hio : i ≠ o) (hcti : L.IsCaseTyped i)
    (hcto : L.IsCaseTyped o) (hf : ArrowShape i o f) {k₀ : Nat} (hk₀ : Occurs f k₀) :
    SkeletonForest L f (pointConsumers i o x G) := by
  have hs := oneSplit_arrowPair (L := L) (x := x) (G := G) hf
  obtain ⟨p₀, π₀, h₀⟩ := hf.input k₀ hk₀
  obtain ⟨p₁, t₀, h₁⟩ := hf.output k₀ hk₀
  obtain ⟨Kfi, hKi⟩ := exists_skelOf_of_siteRay (L := L)
    ((rayRef_pairUnion_even f (pointConsumers i o x G) k₀ p₀).trans h₀)
  obtain ⟨Kfo, hKo⟩ := exists_skelOf_of_siteRay (L := L)
    ((rayRef_pairUnion_even f (pointConsumers i o x G) k₀ p₁).trans h₁)
  have hlab₀ := hKi.vertexLabelOf
  have hpi : (SkelKey.ray 1 0).vertex ≠ Kfi.vertex := fun e => by
    rcases eq_or_altIn_of_vertexLabelOf vertexLabelOf_arrowPair_point (e ▸ hlab₀) with
      h | ⟨d, hd, -⟩
    · omega
    · exact not_altIn_arrowPair_point d hd
  by_cases hG : G = []
  · subst hG
    refine skeletonForest_of_link hpi fun K K' h => ?_
    rcases skelLink_arrowPair_cases hio hcti hf h₀ h₁ hKi hKo (Kc := .ray 0 0)
        (fun c hc => absurd hc (Nat.not_lt_zero _)) h with e | e | ⟨hlt, -⟩
    · simp only [Prod.mk.injEq] at e
      exact .inl e
    · simp only [Prod.mk.injEq] at e
      exact .inr e
    · exact absurd hlt (Nat.lt_irrefl _)
  · have hG0 : 0 < G.length := List.length_pos_iff.mpr hG
    obtain ⟨Kc, hKc⟩ := exists_skelOf_of_siteRay (L := L) (rayRef_arrowPair_consumer
      (f := f) (i := i) (x := x) hG0)
    have hKc' : ∀ c, c < G.length → ∀ K, SkelOf L f (pointConsumers i o x G) (4 * c + 3) 0 K →
        K = Kc := fun c hc K hK => skelOf_consumer_eq hcto hf hc hG0 hK hKc
    have hlabc := hKc.vertexLabelOf
    have h12 : Kfi.vertex = Kfo.vertex := vertexLabelOf_unique hs hlab₀ hKo.vertexLabelOf
    have h23 : Kfo.vertex ≠ Kc.vertex := fun e => by
      rcases eq_or_altIn_of_vertexLabelOf hKo.vertexLabelOf (e ▸ hlabc) with h | ⟨d, -, -, hside⟩
      · omega
      · rw [sideOf_two_mul] at hside
        exact absurd hside (by decide)
    have h03 : (SkelKey.ray 1 0).vertex ≠ Kc.vertex := fun e => by
      rcases eq_or_altIn_of_vertexLabelOf vertexLabelOf_arrowPair_point (e ▸ hlabc) with
        h | ⟨d, hd, -⟩
      · omega
      · exact not_altIn_arrowPair_point d hd
    refine skeletonForest_of_path hpi h12 h23 h03 fun K K' h => ?_
    rcases skelLink_arrowPair_cases hio hcti hf h₀ h₁ hKi hKo hKc' h with e | e | ⟨-, e | e⟩
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr e))

/-- **Every skeleton vertex is joined to the point's** (support; ledger S0.H3c): a star of the
member by its input ray, linked to the point's; a consumer by its ray, linked to an output ray of
the member. -/
theorem skelJoined_point_arrowPair (hcti : L.IsCaseTyped i)
    (hcto : L.IsCaseTyped o) (hf : ArrowShape i o f) (hx : PlainTerm x)
    (hπ : ∀ k p π, f.rayRef k p = some (LocalisedStellar.siteRay true i π) → PlainTerm π)
    (ht : ∀ k p t, f.rayRef k p = some (LocalisedStellar.siteRay false o t) → PlainTerm t)
    (hG : ∀ g ∈ G, PlainTerm g.2) {k₀ : Nat} (hk₀ : Occurs f k₀) {V : VertexLabel}
    (hV : SkelVertex L f (pointConsumers i o x G) V) :
    SkelJoined L f (pointConsumers i o x G) V (.star 1) := by
  have hs := oneSplit_arrowPair (L := L) (x := x) (G := G) hf
  have member : ∀ {m W}, Occurs f m → VertexLabelOf L f (pointConsumers i o x G) (2 * m) W →
      SkelJoined L f (pointConsumers i o x G) W (.star 1) := by
    intro m W hm hW
    obtain ⟨p, π, hp⟩ := hf.input m hm
    have hr := (rayRef_pairUnion_even f (pointConsumers i o x G) m p).trans hp
    obtain ⟨K, hK⟩ := exists_skelOf_of_siteRay (L := L) hr
    have hKW : K.vertex = W := vertexLabelOf_unique hs hK.vertexLabelOf hW
    exact .step ⟨K, .ray 1 0, ⟨_, _, _, _, hK, skelOf_arrowPair_point_ray,
      partnerC_arrowPair_input hcti hx hp (hπ _ _ _ hp)⟩, hKW, rfl⟩ (.refl _)
  obtain ⟨n, hn, hnV⟩ := hV
  rcases occurs_arrowPair hn with ⟨hev, hocc⟩ | rfl | ⟨c, rfl, hc⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [show 2 * m / 2 = m by omega] at hocc
    exact member hocc hnV
  · rw [vertexLabelOf_unique hs hnV vertexLabelOf_arrowPair_point]
    exact .refl _
  · obtain ⟨p₁, t₀, h₁⟩ := hf.output k₀ hk₀
    obtain ⟨K, hK⟩ := exists_skelOf_of_siteRay (L := L) (rayRef_arrowPair_consumer
      (f := f) (i := i) (x := x) hc)
    obtain ⟨Ko, hKo⟩ := exists_skelOf_of_siteRay (L := L)
      ((rayRef_pairUnion_even f (pointConsumers i o x G) k₀ p₁).trans h₁)
    have hKV : K.vertex = V := vertexLabelOf_unique hs hK.vertexLabelOf hnV
    exact .step ⟨K, Ko, ⟨_, _, _, _, hK, hKo,
      (partnerC_arrowPair_output hcto h₁ (ht _ _ _ h₁) hc (hG _ (List.getElem_mem hc))).symm⟩,
      hKV, rfl⟩ (member hk₀ hKo.vertexLabelOf)

/-- **The skeleton is a tree** (support; ledger S0.H3c; TFa record 7230024791 §1, "(⇐) The skeleton
is the path point – f – co-point"): a forest (`skeletonForest_arrowPair`), every vertex joined to
the point's (`skelJoined_point_arrowPair`). -/
theorem skeletonTree_arrowPair (hio : i ≠ o) (hcti : L.IsCaseTyped i)
    (hcto : L.IsCaseTyped o) (hf : ArrowShape i o f) (hx : PlainTerm x)
    (hπ : ∀ k p π, f.rayRef k p = some (LocalisedStellar.siteRay true i π) → PlainTerm π)
    (ht : ∀ k p t, f.rayRef k p = some (LocalisedStellar.siteRay false o t) → PlainTerm t)
    (hG : ∀ g ∈ G, PlainTerm g.2) {k₀ : Nat} (hk₀ : Occurs f k₀) :
    SkeletonTree L f (pointConsumers i o x G) :=
  ⟨skeletonForest_arrowPair hio hcti hcto hf hk₀, fun _ _ hV hW =>
    (skelJoined_point_arrowPair hcti hcto hf hx hπ ht hG hk₀ hV).trans
      (skelJoined_point_arrowPair hcti hcto hf hx hπ ht hG hk₀ hW).symm⟩

end ArrowTree

/-! ## Diagrams of one link and of two links in a row -/

namespace LinkDiagram

variable {X : RawConstellation signature} {R : LinkRelation}

/-- **The star of an indexed ray occurs** (support; ledger S0.pres). -/
theorem occurs_of_indexedRay {k : Nat} (r : IndexedRay X k) : Occurs X k := by
  unfold Occurs
  rw [r.found]
  rfl

/-- **The diagram of one link** (support; ledger S0.psh): the star `k₁` at vertex `0` and `k₂` at
vertex `1`, the rays `r₁` and `r₂` linked. -/
def ofLink {k₁ k₂ : Nat} (r₁ : IndexedRay X k₁) (r₂ : IndexedRay X k₂) (h : R r₁.value r₂.value) :
    LinkDiagram X R where
  graph := ⟨2, 1, fun _ => ⟨0, by decide⟩, fun _ => ⟨1, by decide⟩⟩
  map :=
    { vertex := fun v => if v.val = 0 then k₁ else k₂
      vertexDefined := fun v => by
        by_cases hv : v.val = 0
        · rw [ite_eq_left hv]
          exact occurs_of_indexedRay r₁
        · rw [ite_eq_right hv]
          exact occurs_of_indexedRay r₂
      edge := fun _ => ⟨k₁, k₂, r₁, r₂, h⟩
      preservesSource := fun _ => rfl
      preservesTarget := fun _ => rfl }
  connected := ⟨by decide, fun u v => by
    rcases fin_two_eq_zero_or_one u with rfl | rfl <;>
      rcases fin_two_eq_zero_or_one v with rfl | rfl
    · exact .refl _
    · exact .step ⟨0, Nat.one_pos⟩ (.inl ⟨rfl, rfl⟩) (.refl _)
    · exact .step ⟨0, Nat.one_pos⟩ (.inr ⟨rfl, rfl⟩) (.refl _)
    · exact .refl _⟩
  rayInjective := fun e f b c h => by
    have he : e.val < 1 := e.isLt
    have hf : f.val < 1 := f.isLt
    refine ⟨Fin.ext (by omega), ?_⟩
    cases b <;> cases c
    · rfl
    · exact absurd (congrArg (fun r => r.vertex.val) h) Nat.zero_ne_one
    · exact absurd (congrArg (fun r => r.vertex.val) h) Nat.one_ne_zero
    · rfl

/-- **The graph of two edges in a row** (support; ledger S0.psh): `0 – 1 – 2`. -/
def pathGraph : FiniteMultigraph :=
  ⟨3, 2, fun e => if e.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩,
    fun e => if e.val = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩⟩

/-- **It is connected** (support; ledger S0.psh). -/
theorem pathGraph_connected : pathGraph.Connected := by
  have to0 : ∀ w : Fin 3, FiniteMultigraph.Walk pathGraph w ⟨0, by decide⟩ := by
    intro w
    match w with
    | ⟨0, _⟩ => exact .refl _
    | ⟨1, _⟩ => exact .step ⟨0, by decide⟩ (.inr ⟨rfl, rfl⟩) (.refl _)
    | ⟨2, _⟩ =>
        exact .step ⟨1, by decide⟩ (.inr ⟨rfl, rfl⟩) (.step ⟨0, by decide⟩ (.inr ⟨rfl, rfl⟩)
          (.refl _))
  exact ⟨by decide, fun u v => (to0 u).trans (to0 v).symm⟩

/-- **An index below `3`** (support; no ledger item). -/
theorem fin_three_cases (v : Fin 3) :
    v = ⟨0, by decide⟩ ∨ v = ⟨1, by decide⟩ ∨ v = ⟨2, by decide⟩ := by
  obtain ⟨_ | _ | _ | n, h⟩ := v
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · exact absurd h (by omega)

/-- **The diagram of two links in a row** (support; ledger S0.psh): the stars `k₁`, `k₂` and `k₃`
at the vertices `0`, `1` and `2`; `r₁` linked to `r₂`, and `s₂` to `r₃`, with `r₂` and `s₂` two
rays of the middle star. -/
def ofPath {k₁ k₂ k₃ : Nat} (r₁ : IndexedRay X k₁) (r₂ s₂ : IndexedRay X k₂)
    (r₃ : IndexedRay X k₃) (h₁ : R r₁.value r₂.value) (h₂ : R s₂.value r₃.value)
    (hne : r₂.index.val ≠ s₂.index.val) : LinkDiagram X R where
  graph := pathGraph
  map :=
    { vertex := fun v => if v.val = 0 then k₁ else if v.val = 1 then k₂ else k₃
      vertexDefined := fun v => by
        by_cases h0 : v.val = 0
        · rw [ite_eq_left h0]
          exact occurs_of_indexedRay r₁
        · rw [ite_eq_right h0]
          by_cases h1 : v.val = 1
          · rw [ite_eq_left h1]
            exact occurs_of_indexedRay r₂
          · rw [ite_eq_right h1]
            exact occurs_of_indexedRay r₃
      edge := fun e => if e.val = 0 then ⟨k₁, k₂, r₁, r₂, h₁⟩ else ⟨k₂, k₃, s₂, r₃, h₂⟩
      preservesSource := fun e => by
        rcases fin_two_eq_zero_or_one e with rfl | rfl <;> rfl
      preservesTarget := fun e => by
        rcases fin_two_eq_zero_or_one e with rfl | rfl <;> rfl }
  connected := pathGraph_connected
  rayInjective := fun e f b c h => by
    have hv := congrArg (fun r => r.vertex.val) h
    have hp := congrArg RayPort.position h
    rcases fin_two_eq_zero_or_one e with rfl | rfl <;>
      rcases fin_two_eq_zero_or_one f with rfl | rfl <;> cases b <;> cases c <;>
      simp [LinkHom.endPort, pathGraph] at hv hp <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd hp hne | exact absurd hp.symm hne

end LinkDiagram

/-! ## The verdicts of an arrow against a point and consumers -/

section ArrowVerdict

variable {L : Location S} {i o : StableSite} {f : RawConstellation signature}
  {x : Term signature} {G : GuardFamily S}

/-- **A correct saturated diagram, from a solution along a path** (support; ledger S0.psh; TFa
record 7230024791 §1, "(⇐) … Grounding gives a correct diagram"): the point's payload `x` against
an input guard `π` of a star of `f`, and, with consumers, that star's output payload `t` against a
consumer's guard, solved by `α`, `β` (and `γ`). The diagram is the one link, point – star, with no
consumer, or the path point – star – consumer, which uses every ray with a partner. -/
theorem exists_correctSaturated_arrowPair (hio : i ≠ o) (hcti : L.IsCaseTyped i)
    (hcto : L.IsCaseTyped o) (hf : ArrowShape i o f) (hx : PlainTerm x)
    (hG : ∀ g ∈ G, PlainTerm g.2) {k p₀ p₁ : Nat} {π t : Term signature}
    (h₀ : f.rayRef k p₀ = some (LocalisedStellar.siteRay true i π))
    (h₁ : f.rayRef k p₁ = some (LocalisedStellar.siteRay false o t)) (hπ : PlainTerm π)
    (ht : PlainTerm t) {α β : Nat → Term signature} (hαβ : Term.subst α x = Term.subst β π)
    (hc : G = [] ∨ ∃ (c : Nat) (hc : c < G.length) (γ : Nat → Term signature),
      Term.subst β t = Term.subst γ (G[c]'hc).2) :
    ∃ δ : PairDiagram L f (pointConsumers i o x G), δ.CorrectSaturated := by
  obtain ⟨r₁, hr₁i, hr₁v⟩ := RawConstellation.exists_ray_of_rayRef
    (rayRef_arrowPair_point (f := f) (i := i) (o := o) (x := x) (G := G))
  obtain ⟨r₂, hr₂i, hr₂v⟩ := RawConstellation.exists_ray_of_rayRef
    ((rayRef_pairUnion_even f (pointConsumers i o x G) k p₀).trans h₀)
  have hlink₁ : DualC L r₁.value r₂.value := by
    rw [hr₁v, hr₂v]
    exact ⟨false, i, x, π, rfl, rfl, hx, hπ, .inl hcti⟩
  rcases hc with rfl | ⟨c, hc, γ, hγ⟩
  · let δ := LinkDiagram.ofLink r₁ r₂ hlink₁
    refine ⟨δ, ?_, ?_⟩
    · refine δ.correct_of_solves (ξ := fun v => if v.val = 0 then α else β) fun e => ?_
      exact (δ.edgeHolds_iff_payloads (e := e) hr₁v hr₂v hx hπ).mpr hαβ
    · rintro ⟨v, pos⟩ hl
      obtain ⟨j, q, hP⟩ := hasPartner_of_linkable hl
      rcases fin_two_eq_zero_or_one v with rfl | rfl
      · change PartnerC L _ 1 pos j q at hP
        rcases partnerC_arrowPair hio hf hP with ⟨h, -⟩ | ⟨-, rfl, -⟩ | ⟨h, -⟩ | ⟨⟨c, h, -⟩, -⟩
        · exfalso; omega
        · exact ⟨⟨0, Nat.one_pos⟩, false, rayPort_ext rfl hr₁i⟩
        · exfalso; omega
        · exfalso; omega
      · change PartnerC L _ (2 * k) pos j q at hP
        rcases partnerC_arrowPair hio hf hP with ⟨-, ⟨π', hπ'⟩, -⟩ | ⟨h, -⟩ |
            ⟨-, -, c, -, -, hc⟩ | ⟨⟨c, h, -⟩, -⟩
        · rw [show 2 * k / 2 = k by omega] at hπ'
          exact ⟨⟨0, Nat.one_pos⟩, true, rayPort_ext rfl (hr₂i.trans (hf.uniq h₀ hπ'))⟩
        · exfalso; omega
        · exact absurd hc (Nat.not_lt_zero _)
        · exfalso; omega
  · obtain ⟨s₂, hs₂i, hs₂v⟩ := RawConstellation.exists_ray_of_rayRef
      ((rayRef_pairUnion_even f (pointConsumers i o x G) k p₁).trans h₁)
    obtain ⟨r₃, hr₃i, hr₃v⟩ := RawConstellation.exists_ray_of_rayRef
      (rayRef_arrowPair_consumer (f := f) (i := i) (x := x) hc)
    have hlink₂ : DualC L s₂.value r₃.value := by
      rw [hs₂v, hr₃v]
      exact ⟨false, o, t, _, rfl, rfl, ht, hG _ (List.getElem_mem hc), .inl hcto⟩
    have hne : r₂.index.val ≠ s₂.index.val := by
      rw [hr₂i, hs₂i]
      intro e
      subst e
      rw [h₀] at h₁
      cases (LocalisedStellar.siteRay_inj (Option.some.inj h₁)).1
    let δ := LinkDiagram.ofPath r₁ r₂ s₂ r₃ hlink₁ hlink₂ hne
    refine ⟨δ, ?_, ?_⟩
    · refine δ.correct_of_solves
        (ξ := fun v => if v.val = 0 then α else if v.val = 1 then β else γ) fun e => ?_
      rcases fin_two_eq_zero_or_one e with rfl | rfl
      · exact (δ.edgeHolds_iff_payloads (e := ⟨0, Nat.zero_lt_two⟩) hr₁v hr₂v hx hπ).mpr hαβ
      · exact (δ.edgeHolds_iff_payloads (e := ⟨1, Nat.one_lt_two⟩) hs₂v hr₃v ht
          (hG _ (List.getElem_mem hc))).mpr hγ
    · rintro ⟨v, pos⟩ hl
      obtain ⟨j, q, hP⟩ := hasPartner_of_linkable hl
      rcases LinkDiagram.fin_three_cases v with rfl | rfl | rfl
      · change PartnerC L _ 1 pos j q at hP
        rcases partnerC_arrowPair hio hf hP with ⟨h, -⟩ | ⟨-, rfl, -⟩ | ⟨h, -⟩ | ⟨⟨c, h, -⟩, -⟩
        · exfalso; omega
        · exact ⟨⟨0, Nat.zero_lt_two⟩, false, rayPort_ext rfl hr₁i⟩
        · exfalso; omega
        · exfalso; omega
      · change PartnerC L _ (2 * k) pos j q at hP
        rcases partnerC_arrowPair hio hf hP with ⟨-, ⟨π', hπ'⟩, -⟩ | ⟨h, -⟩ |
            ⟨-, ⟨t', ht'⟩, -⟩ | ⟨⟨c, h, -⟩, -⟩
        · rw [show 2 * k / 2 = k by omega] at hπ'
          exact ⟨⟨0, Nat.zero_lt_two⟩, true, rayPort_ext rfl (hr₂i.trans (hf.uniq h₀ hπ'))⟩
        · exfalso; omega
        · rw [show 2 * k / 2 = k by omega] at ht'
          exact ⟨⟨1, Nat.one_lt_two⟩, false, rayPort_ext rfl (hs₂i.trans (hf.uniq h₁ ht'))⟩
        · exfalso; omega
      · change PartnerC L _ (4 * c + 3) pos j q at hP
        rcases partnerC_arrowPair hio hf hP with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
            ⟨⟨c', h, rfl, -⟩, -⟩
        · exfalso; omega
        · exfalso; omega
        · exfalso; omega
        · exact ⟨⟨1, Nat.one_lt_two⟩, true, rayPort_ext rfl hr₃i⟩

/-- **An arrow passes a point with consumers when the skeleton's one shadow has a correct
diagram** (support; ledger S0.psh; TFa record 7230024791 §1, "(⇐) The skeleton is the path point –
f – co-point, so all diagrams share one shadow. Grounding gives a correct diagram, so there is
exactly one class"): the pair is in the universe (`h3c_arrowPair`), its skeleton is a tree
(`skeletonTree_arrowPair`), and F3's bundle hypotheses hold at the two case-typed sites, so every
correct saturated diagram has one trace shadow (F3, `pSh_of_tree`). -/
theorem pSh_arrowPair (hio : i ≠ o) (hcti : L.IsCaseTyped i) (hcto : L.IsCaseTyped o)
    (hf : ArrowShape i o f) (hfU : UniverseOne L f) (hfs : SplitsWellShaped L f)
    (hTU : UniverseOne L (pointConsumers i o x G)) (hdisj : DisjointFamily S G)
    (hG : ∀ g ∈ G, PlainTerm g.2) (hx : PlainTerm x)
    (hπ : ∀ k p π, f.rayRef k p = some (LocalisedStellar.siteRay true i π) → PlainTerm π)
    (ht : ∀ k p t, f.rayRef k p = some (LocalisedStellar.siteRay false o t) → PlainTerm t)
    {k₀ : Nat} (hk₀ : Occurs f k₀)
    (hδ : ∃ δ : PairDiagram L f (pointConsumers i o x G), δ.CorrectSaturated) :
    PSh L f (pointConsumers i o x G) :=
  pSh_of_tree ⟨hfU, hTU, h3c_arrowPair hio hcti hcto hf hfs hdisj hG⟩
    (bundleRaysApart_arrowPair hcti hcto hf) (bundleRaysReached_arrowPair hcti hcto hf)
    (skeletonTree_arrowPair hio hcti hcto hf hx hπ ht hG hk₀) hδ

/-- **Against a point with no consumer, an arrow none of whose input guards unifies with the point
has no class** (support; ledger S0.psh; TFa record 7230024791 §1, "(⇒) Take a closed value that no
guard covers, against ∅: 0 classes. This needs f to have a star"): a saturated diagram has an edge,
since every star of the pair holds a ray with a partner (the member's input ray and the point's,
`f` having a star), and an edge of a correct diagram unifies the point's payload with an input
guard. -/
theorem not_shadowClassCount_one_arrowPair (hio : i ≠ o) (hcti : L.IsCaseTyped i)
    (hf : ArrowShape i o f) (hx : PlainTerm x)
    (hπ : ∀ k p π, f.rayRef k p = some (LocalisedStellar.siteRay true i π) → PlainTerm π)
    {k₀ : Nat} (hk₀ : Occurs f k₀)
    (hno : ∀ k p π, f.rayRef k p = some (LocalisedStellar.siteRay true i π) →
      ¬ LocalisedStellar.Unifiable x π) :
    ¬ ShadowClassCount L f (pointConsumers i o x ([] : GuardFamily S)) 1 := by
  rintro ⟨rep, hrep, -, -⟩
  have hδ := hrep ⟨0, Nat.one_pos⟩
  generalize rep ⟨0, Nat.one_pos⟩ = δ at hδ
  -- A saturated diagram has an edge.
  have hedge : 0 < δ.graph.edgeCount := by
    have v₀ : Fin δ.graph.vertexCount := ⟨0, δ.connected.1⟩
    obtain ⟨p, hp⟩ : ∃ p, HasPartner L (pairUnion f (pointConsumers i o x ([] : GuardFamily S)))
        (δ.map.vertex v₀) p := by
      rcases occurs_arrowPair (δ.map.vertexDefined v₀) with ⟨hev, hocc⟩ | h1 | ⟨c, -, hc⟩
      · obtain ⟨p, π, hp⟩ := hf.input _ hocc
        refine ⟨p, 1, 0, ?_⟩
        rw [show δ.map.vertex v₀ = 2 * (δ.map.vertex v₀ / 2) by omega]
        exact partnerC_arrowPair_input hcti hx hp (hπ _ _ _ hp)
      · obtain ⟨p, π, hp⟩ := hf.input k₀ hk₀
        refine ⟨0, 2 * k₀, p, ?_⟩
        rw [h1]
        exact (partnerC_arrowPair_input hcti hx hp (hπ _ _ _ hp)).symm
      · exact absurd hc (Nat.not_lt_zero _)
    obtain ⟨e, -, -⟩ := hδ.2 ⟨v₀, p⟩ (LinkDiagram.linkable_of_hasPartner hp)
    exact e.pos
  -- The edge unifies the point's payload with an input guard.
  obtain ⟨ξ, hξ⟩ := δ.solves_of_correct hδ.1
  let e : Fin δ.graph.edgeCount := ⟨0, hedge⟩
  have hl := δ.rayRef_endPort e false
  have hr := δ.rayRef_endPort e true
  have hP : PartnerC L (pairUnion f (pointConsumers i o x ([] : GuardFamily S)))
      (δ.map.vertex (δ.map.endPort e false).vertex) (δ.map.endPort e false).position
      (δ.map.vertex (δ.map.endPort e true).vertex) (δ.map.endPort e true).position :=
    ⟨_, _, hl, hr, (δ.map.edge e).link⟩
  rcases partnerC_arrowPair hio hf hP with ⟨hev, ⟨π, hπ'⟩, h1, h0⟩ | ⟨h1, h0, hev, π, hπ'⟩ |
      ⟨-, -, c, -, -, hc⟩ | ⟨⟨c, -, -, hc⟩, -⟩
  · rw [rayRef_arrowPair_of_even hev, hπ'] at hl
    rw [h1, h0, rayRef_arrowPair_point] at hr
    have heq := (δ.edgeHolds_iff_payloads (e := e) (Option.some.inj hl).symm
      (Option.some.inj hr).symm (hπ _ _ _ hπ') hx).mp (hξ e)
    exact hno _ _ _ hπ' ⟨_, _, heq.symm⟩
  · rw [h1, h0, rayRef_arrowPair_point] at hl
    rw [rayRef_arrowPair_of_even hev, hπ'] at hr
    have heq := (δ.edgeHolds_iff_payloads (e := e) (Option.some.inj hl).symm
      (Option.some.inj hr).symm hx (hπ _ _ _ hπ')).mp (hξ e)
    exact hno _ _ _ hπ' ⟨_, _, heq⟩
  · exact absurd hc (Nat.not_lt_zero _)
  · exact absurd hc (Nat.not_lt_zero _)

end ArrowVerdict

/-! ## IC6: an R_c-admissible arrow is a member of `⊢ A^⊥, B` iff it is exhaustive -/

section MemberIffExhaustive

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **An R_c-shaped arrow has a star** (support; ledger S0.sequent; the plan's §1.5, item 13, and
the module `CaseTyped.Constellations`, "The empty constellation, and the setting of the targets"):
with no star it would be its own branch, admissible-shaped in R00's sense, and its input leaf would
be held by none of its stars (`AdmissibleShaped.cover`). So `RcAdmissible` excludes `f = ∅` at the
arrows' placement, and IC6 needs no separate case for it. -/
theorem exists_occurs_of_rcShaped (hf : RcShaped κ (arrowPlacement a b) f) : ∃ k, Occurs f k := by
  apply Classical.byContradiction
  intro hno
  have hnoAlt : ∀ k d, ¬ IsAlternative (arrowLocation κ a b) f k d := fun k d h => by
    obtain ⟨-, ⟨p, u, hp⟩, -⟩ := h
    exact hno ⟨k, RawConstellation.isSome_of_rayRef hp⟩
  have hB : IsBranch (arrowLocation κ a b) f f :=
    ⟨fun _ => .inl rfl, fun _ _ => rfl, fun k d h => (hnoAlt k d h).elim,
      fun k _ d h => (hnoAlt k d h).elim⟩
  obtain ⟨k, hk⟩ := (hf.branches f hB).cover (rootSite 0)
    ((placedSites_arrowPlacement _).mpr (.inl rfl))
  exact hno ⟨k, LocalisedStellar.holds_isSome hk⟩

/-- **The site rays of a typed constellation have plain payloads** (support; ledger
S0.universe). -/
theorem plainTerm_of_typed_rayRef {L : Location S} {Φ : RawConstellation signature}
    (hΦ : Typed S L Φ) {k p : Nat} {c : Bool} {ℓ : StableSite} {u : Term signature}
    (h : Φ.rayRef k p = some (LocalisedStellar.siteRay c ℓ u)) : PlainTerm u := by
  obtain ⟨Γ, hΓ⟩ := hΦ.rayTyped h
  rcases payload_of_rayTyped hΓ with ⟨τ, -, hin⟩ | ⟨-, hr⟩
  · exact hin.plainTerm
  · exact hr.1

/-- **The payload of a ray at a case-typed site of sort `τ` is in `T_τ`** (support; ledger
S0.universe), under the context that types its star. -/
theorem inT_of_rayTyped {L : Location S} {Γ : SortCtx S} {c : Bool} {ℓ : StableSite}
    {τ : CaseSort S.Base} {u : Term signature} (hℓ : L.sortAt ℓ = some τ)
    (h : RayTyped S L Γ (LocalisedStellar.siteRay c ℓ u)) : InT S Γ τ u := by
  rcases payload_of_rayTyped h with ⟨τ', hτ', hin⟩ | ⟨hn, -⟩
  · rw [hℓ] at hτ'
    cases hτ'
    exact hin
  · rw [hℓ] at hn
    cases hn

/-- **The empty union of empty constellations** (support; ledger S0.pres). -/
theorem disjointUnion_empty_empty :
    (emptyConstellation signature).disjointUnion (emptyConstellation signature) =
      emptyConstellation signature := by
  funext k
  unfold RawConstellation.disjointUnion emptyConstellation
  split <;> rfl

end MemberIffExhaustive

/-- **IC6, member iff exhaustive, proved** (generated; ledger G0.exhaustive, given S0.*; TFa record
7230024791 §1, "(TS-H4) = (J-H6): theorem. An R_c-admissible arrow is a member of ⊢ A^⊥, B iff it is
exhaustive"): `memberIffExhaustive`. The sequent's tests are a member of `⟦A⟧` at the input with a
co-point of `B` at the output (`arrowSequentTests_holds`), that is, up to `~E`, a point `[−i(x)]`,
`x ∈ T_A` (`typeMembers_holds`), with `∅` or an exhaustive disjoint family of consumers
(`copoints_holds`); `~E` keeps the verdict (F2, `psh_iff_of_erasedEquivalent`).
- (⇐) Against such a test the skeleton is a tree, the path point – `f` – consumers, so every correct
  saturated diagram has one trace shadow (F3, `pSh_arrowPair`); a correct one exists: a closed
  instance `v` of `x` (`exists_value_of_inT`) is an instance of an input guard of `f` (`f`
  exhaustive), whose star's output payload is then a closed value, an instance of a consumer's
  guard (the co-point exhaustive), which solves the path (`exists_correctSaturated_arrowPair`).
  Generic, partial and correlated points are covered through that closed instance.
- (⇒) A closed value `v` that no input guard covers gives the test `[−i(v)] ⊎ ∅`, a point of `A`
  and the co-point `∅`, against which `f` has no class (`not_shadowClassCount_one_arrowPair`): `f`
  has a star (`exists_occurs_of_rcShaped`), so a saturated diagram has an edge, which would unify
  `v` with a guard. -/
theorem memberIffExhaustive_holds : memberIffExhaustive := by
  intro κ a b A B ha hb f hf
  have hio := rootSite_zero_ne_one
  obtain ⟨hcti, hcto⟩ := arrowLocation_isCaseTyped ha hb
  have hshape := arrowShape_of_rcShaped ha hb hf.toRcShaped
  have hfT : Typed genSignature (arrowLocation κ a b) f := hf.typed
  have hfU : UniverseOne (arrowLocation κ a b) f := ⟨hf.typed, hf.support⟩
  obtain ⟨k₀, hk₀⟩ := exists_occurs_of_rcShaped hf.toRcShaped
  have hπ : ∀ k p π, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π) →
      PlainTerm π := fun _ _ _ h => plainTerm_of_typed_rayRef hfT h
  have ht : ∀ k p t, f.rayRef k p = some (LocalisedStellar.siteRay false (rootSite 1) t) →
      PlainTerm t := fun _ _ _ h => plainTerm_of_typed_rayRef hfT h
  have htests := arrowSequentTests_holds genSignature κ a b A B (fun b => nomatch b) ha hb
  constructor
  · -- (⇒): an uncovered closed value against `∅`.
    intro hmem v hv
    apply Classical.byContradiction
    intro hnot
    have hT := (htests ((point (rootSite 0) v).disjointUnion
      ((emptyConstellation signature).disjointUnion (emptyConstellation signature)))).mpr
      ⟨_, _, caseType_of_basisPoints ⟨v, hv, rfl⟩,
        coPoints_of_shape testUniverse_empty (.inl (LocalisedStellar.ErasedEquivalent.refl _)),
        rfl⟩
    have hP := hmem.2 _ hT
    rw [disjointUnion_empty_empty, ← familyConsumers_nil (S := genSignature) (rootSite 1)] at hP
    refine not_shadowClassCount_one_arrowPair hio hcti hshape
      (isValue_iff_inT_none.mp hv).plainTerm hπ hk₀ (fun k p π hp hu => hnot ?_) hP.2
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hp)
    obtain ⟨Γ, hΓ⟩ := hfT k s hs
    have hpl : p < s.1 := by
      have h := LocalisedStellar.rayRef_of_some hs p
      rw [hp] at h
      split at h
      · assumption
      · cases h
    have hsp : s.2 ⟨p, hpl⟩ = LocalisedStellar.siteRay true (rootSite 0) π := by
      have h := LocalisedStellar.rayRef_of_some hs p
      rw [hp, dite_eq_left hpl] at h
      exact (Option.some.inj h).symm
    have hπA : InT genSignature Γ A π :=
      inT_of_rayTyped (arrowLocation_sortAt_input ha hb) (hsp ▸ hΓ ⟨p, hpl⟩)
    exact ⟨k, s, Γ, ⟨p, hpl⟩, π, hs, hΓ, hsp, instanceSet_of_unifiable isValue_genValue hπA hv hu⟩
  · -- (⇐): every test is passed.
    intro hexh
    refine ⟨hfU, fun T hT => ?_⟩
    obtain ⟨P, Q, hP, hQ, rfl⟩ := (htests T).mp hT
    obtain ⟨hPU, Γ, x, hx, hPE⟩ := (typeMembers_holds A (rootSite 0) P).mp hP
    obtain ⟨hQT, hQ'⟩ := (copoints_holds B (rootSite 1) Q).1.mp hQ
    obtain ⟨G, hGws, hGdisj, hGexh, hQE⟩ : ∃ G : GuardFamily genSignature,
        WellSortedFamily genSignature B G ∧ DisjointFamily genSignature G ∧
          (G = [] ∨ ExhaustiveFamily genSignature B G) ∧
          LocalisedStellar.ErasedEquivalent Q (familyConsumers (rootSite 1) G) := by
      rcases hQ' with hE | ⟨G, -, hws, hdisj, hexh, hE⟩
      · refine ⟨[], ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil, Or.inl rfl, ?_⟩⟩
        rw [familyConsumers_nil]
        exact hE
      · exact ⟨G, hws, hdisj, .inr hexh, hE⟩
    have hGplain : ∀ g ∈ G, PlainTerm g.2 := fun g hg => (hGws g hg).plainTerm
    have hTE : LocalisedStellar.ErasedEquivalent
        (P.disjointUnion (Q.disjointUnion (emptyConstellation signature)))
        (pointConsumers (rootSite 0) (rootSite 1) x G) :=
      LocalisedStellar.erasedEquivalent_disjointUnion hPE
        ((LocalisedStellar.ErasedEquivalent.of_equivalent
          ⟨RawConstellation.disjointUnion_empty_right Q⟩).trans hQE)
    have hTty : Typed genSignature (arrowLocation κ a b)
        (P.disjointUnion (Q.disjointUnion (emptyConstellation signature))) :=
      typed_pairUnion (hPU.1.arrow_input ha hb)
        (typed_pairUnion (hQT.1.1.arrow_output ha hb) typed_empty)
    have hT'ty : Typed genSignature (arrowLocation κ a b)
        (pointConsumers (rootSite 0) (rootSite 1) x G) :=
      typed_pairUnion ((typed_point hx).arrow_input ha hb)
        ((typed_familyConsumers hGws).arrow_output ha hb)
    refine (psh_iff_of_erasedEquivalent hfT hTty hfT hT'ty
      (LocalisedStellar.ErasedEquivalent.refl f) hTE).mpr ?_
    refine pSh_arrowPair hio hcti hcto hshape hfU hf.splits
      ⟨hT'ty, _, supportBelow_pointConsumers⟩ hGdisj hGplain hx.plainTerm hπ ht hk₀ ?_
    -- A correct saturated diagram, through a closed instance of `x`.
    obtain ⟨v, hv, α, β, hαβ⟩ := exists_value_of_inT hx
    rw [LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hv)] at hαβ
    obtain ⟨k, s, Γs, p, π, hs, hΓs, hsp, θ, hθ, hθπ⟩ := hexh v hv
    have h₀ : f.rayRef k p.val = some (LocalisedStellar.siteRay true (rootSite 0) π) := by
      rw [LocalisedStellar.rayRef_of_some hs, dite_eq_left p.isLt, hsp]
    obtain ⟨p₁, t, h₁⟩ := hshape.output k (by unfold Occurs; rw [hs]; rfl)
    have hp₁ : p₁ < s.1 := by
      have h := LocalisedStellar.rayRef_of_some hs p₁
      rw [h₁] at h
      split at h
      · assumption
      · cases h
    have hsp₁ : s.2 ⟨p₁, hp₁⟩ = LocalisedStellar.siteRay false (rootSite 1) t := by
      have h := LocalisedStellar.rayRef_of_some hs p₁
      rw [h₁, dite_eq_left hp₁] at h
      exact (Option.some.inj h).symm
    have htB : InT genSignature Γs B t :=
      inT_of_rayTyped (arrowLocation_sortAt_output ha hb) (hsp₁ ▸ hΓs ⟨p₁, hp₁⟩)
    have hw : IsValue genSignature B (Term.subst θ t) :=
      InTWith.subst htB fun y s' hy => hθ y s' hy.1
    refine exists_correctSaturated_arrowPair hio hcti hcto hshape hx.plainTerm hGplain h₀ h₁
      (hπ _ _ _ h₀) (ht _ _ _ h₁) (α := β) (β := θ) (hαβ.symm.trans hθπ.symm) ?_
    rcases hGexh with hG0 | hGexh
    · exact .inl hG0
    · obtain ⟨g, hg, γ, -, hγ⟩ := hGexh _ hw
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hg
      exact .inr ⟨c, hc, γ, hγ.symm⟩

end TranscendentalSyntax.MLL.CaseTyped
