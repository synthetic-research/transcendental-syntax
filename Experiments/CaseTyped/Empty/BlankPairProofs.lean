import Experiments.CaseTyped.Empty.TrilemmaPassingProofs

/-!
# R_c⁰: the two blank stars meet the three requirements, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves `blankPairMeetsAll` of
`CaseTyped.Empty.Targets`, in the third step of the review of #577's proof order (§4, item 3), with
the target that the review of #584 adds to it, stated first and committed before its proof:
`blankPairSelectedExists`, a selected execution of the cut exists, so that the target's third part,
which quantifies over those executions, is not vacuous. It is a proofs module, apart from that
statement.

**What it proves.**
- *The cut of `[] ⊎ []` against an R_c-shaped `h`* (`lone_of_discharged`): the wire's `+(2)(x)`
  meets no `−` ray at the cut site, so it stays free, at a cut site, in every diagram with the wire;
  every input `+(3)(π)` of `h` meets the wire's `−(3)(x)` under ES2022's `D` (`dualD_blankCut`), so
  saturation brings the wire into every diagram with a star of `h`; the blank stars have no ray.
  So the correct saturated diagrams that discharge the cut are the two blank stars alone.
- *A selected execution exists* (`blankPairSelectedExists_holds`): `[] ⊎ []` itself, its stars
  represented by the two blank stars alone, with the identity as principal solution
  (`principalOfEdgeless`) and outputs of no ray. No `HMGU` is used.
- *`blankPairMeetsAll`* (`blankPairMeetsAll_holds`): `[] ⊎ []` is a member out of `0`, the sequent
  having no test (`noTest_of_uninhabited`), and not RA (`not_rcShaped_of_uninhabited`; it has
  stars); it fails every test (`Fixtures.fixtureBlankPair_holds`); every selected execution `E` of
  its cut against an R_c-shaped `h` has two stars of no ray, one for each blank star, so
  `E ~ps [] ⊎ []`; and the closure principle holds at `([] ⊎ [], h)` for `E`, both sides failing,
  each with two rayless stars (`not_pSh_of_two_rayless`).

**What it shows, and what does not follow.** ET's broader hypothesis, the trilemma at every located
arrow out of `0`, is false: `[] ⊎ []` meets the identity law up to plain-site equivalence (`~ps`)
under the selected execution, and the closure principle with the pole unchanged. It does so by
failing every test, so the conjunction that `trilemmaPassingArrows` refutes, a located arrow out
of `0` that passes a test, the `≃_c` identity law and (B2) at the ordinary wired cut with the
pole unchanged, is untouched.
Nothing else follows: not that the unchanged pole cannot host an empty type, nor that empty fibres
need a change of pole or of composition; no no-go theorem.

**Source contract.** The targets', in `CaseTyped.Empty.Targets`: VET's report, §1.1 (c),
ll. 94–113 ("Every diagram that contains K has K's +c(z) free, so it is concealed. Every saturated
diagram that contains an h-star contains K"); VET's record (issuecomment-7238094827), ll. 37–40;
and the review of #584's requirement of a non-vacuous selected composite. The supplied items read:
S1's sort `0` with Z2, the wire (S1.wire), RA (S2.RA) and Ex⁰ as H3c's selected execution (S2.Ex0,
`IsSelectedExecution`). The base's composite cut union (`compositeUnion`, `CaseTyped.Composition`),
the arrows' rays (`relocate_arrow_rays`, `arrow_rays`, `holdsPlusAt_input`) and ES2022's duality on
site rays (`LocalisedStellar.dual_siteRay_iff`).

**What is not claimed.** That `E` is a composite of M⁰: `[] ⊎ []` stays outside RA. No resolution
among A, B and C; no congruence claim; no closure of any gate; nothing about identity types; not
the review of #577's step 4.

**Choices made here.** *The execution* is `[] ⊎ []` itself. *`~ps`* is read through
`plainSiteEquivalent_iff`: a bijection of the two occurrences and, star by star, the empty
bijection of rays.

**Choice.** None in `starAt_zero_of_rayless`, `rayRef_none_of_starAt_zero`, `finZeroBijection`,
`variant_of_zero`, `zero_of_variant`, `not_pSh_of_two_rayless`, `single_selected_of_rayless`,
`isoRel_of_lone` and `principalOfEdgeless`. `outputStar_zero` uses `Classical.choice` through the
output's freezing (`LocalisedStellar.freezeRay`); the others through `SiteRelocation.relocate`.

**Ledger** (plan §4). Scope: empty. Target, stated here first, then proved:
`blankPairSelectedExists` (G2.trilemma, given S0.*, S1.wire, S2.zero and S2.Ex0). Generated,
proved: `blankPairSelectedExists_holds` and `blankPairMeetsAll_holds` (G2.trilemma), so the targets
`blankPairSelectedExists` and `blankPairMeetsAll` are proved. Support, proved:
`starAt_zero_of_rayless` and `rayRef_none_of_starAt_zero` (S0.interface); `rayRef_blankCut` and
`rayRef_blankCut_blank` (S1.wire); `variant_of_zero`, `zero_of_variant`,
`single_selected_of_rayless`, `isoRel_of_lone`, `principalOfEdgeless`, `outputStar_zero`,
`dualD_blankCut` and `lone_of_discharged` (S0.exec); `not_pSh_of_two_rayless` (S0.psh). Helper, no
item: `finZeroBijection`. Supplied here: nothing.

**Imports.** `CaseTyped.Empty.TrilemmaPassingProofs` (`plain_star_isolated`,
`not_pSh_of_two_singles`, `single_correctSaturated_of_noPartner`), and through it
`CaseTyped.Empty.HomSetProofs` and the base. No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Empty

open SourceStellar

/-! ## The statement: the selected composite of `[] ⊎ []` exists -/

/-- **The statement: the cut of `[] ⊎ []` against an R_c-shaped arrow has a selected execution**
(target, stated first, then proved here: `blankPairSelectedExists_holds`; ledger G2.trilemma, given
S0.*, S1.wire, S2.zero and S2.Ex0; the review of #584: "require a non-vacuous selected composite.
The target's part 3 quantifies over executions only conditionally"): for every inhabited `B`, every
R_c-shaped `h : B → C` and every relocations of a composite, some `E` is a selected execution of the
cut union of `[] ⊎ []` (`blanks 2`) against `h`, cut at `B` from `(2, [])` to `(3, [])`. So the
third part of `blankPairMeetsAll`, which quantifies over these executions, is not vacuous.
`[] ⊎ []` stays outside RA (`blankPairMeetsAll`, part 1): `E` is a selected execution of the cut,
not a composite of M⁰. -/
def blankPairSelectedExists : Prop :=
  ∀ B : ZeroSort, inhabited B = true → ∀ (C : ZeroSort) (h : RawConstellation signature),
    RcShaped (arrowQuotientTyping B C) (arrowPlacement 0 1) h →
    ∀ ρ₀ ρ₁ : SiteRelocation, CompositeRelocations ρ₀ ρ₁ →
      ∃ E, IsSelectedExecution DualD (cutSites (.negAtom 1) (2, []) (3, []))
        (compositeUnion 1 ρ₀ ρ₁ (blanks 2) h) E

/-! ## Stars with no ray -/

section Rayless

variable {S : SortSignature} {Φ : RawConstellation signature}

/-- **An occurrence with no ray holds a star of no ray** (support; ledger S0.interface). No choice.
-/
theorem starAt_zero_of_rayless (o : Φ.Occurrence) (hr : ∀ p, Φ.rayRef o.val p = none) :
    (Φ.starAt o).1 = 0 := by
  rcases Nat.eq_zero_or_pos (Φ.starAt o).1 with h0 | hpos
  · exact h0
  · have h := LocalisedStellar.rayRef_of_some (s := Φ.starAt o) (Option.some_get o.property).symm 0
    rw [hr, dite_eq_left hpos] at h
    cases h

/-- **A star of no ray has no ray** (support; ledger S0.interface). No choice. -/
theorem rayRef_none_of_starAt_zero (o : Φ.Occurrence) (h : (Φ.starAt o).1 = 0) (p : Nat) :
    Φ.rayRef o.val p = none := by
  rw [LocalisedStellar.rayRef_of_some (s := Φ.starAt o) (Option.some_get o.property).symm,
    dite_eq_right (by omega)]

/-- **Two empty index types are in bijection** (support; no ledger item). No choice. -/
def finZeroBijection {m n : Nat} (hm : m = 0) (hn : n = 0) : IndexBijection (Fin m) (Fin n) :=
  ⟨fun i => absurd i.isLt (by omega), fun j => absurd j.isLt (by omega),
    fun i => absurd i.isLt (by omega), fun j => absurd j.isLt (by omega)⟩

/-- **Two stars of no ray are variants** (support; ledger S0.exec). No choice. -/
theorem variant_of_zero {a b : RawStar signature} (ha : a.1 = 0) (hb : b.1 = 0) : a.Variant b :=
  ⟨finZeroBijection ha hb, ⟨id, id, fun _ => rfl, fun _ => rfl⟩, fun i => absurd i.isLt (by omega)⟩

/-- **A variant of a star of no ray has no ray** (support; ledger S0.exec). No choice. -/
theorem zero_of_variant {a b : RawStar signature} (h : a.Variant b) (hb : b.1 = 0) : a.1 = 0 := by
  obtain ⟨π, -, -⟩ := h
  rcases Nat.eq_zero_or_pos a.1 with h0 | hpos
  · exact h0
  · exact absurd (π.forward ⟨0, hpos⟩).isLt (by omega)

/-- **Two rayless members' stars: no test passes** (support; ledger S0.psh): each is alone a
correct saturated diagram that no shadow isomorphism moves, so two shadow classes
(`not_pSh_of_two_singles`). No choice. -/
theorem not_pSh_of_two_rayless {L : Location S} {T : RawConstellation signature} {k₁ k₂ : Nat}
    (hne : k₁ ≠ k₂) (h₁ : Occurs Φ k₁) (h₂ : Occurs Φ k₂) (hr₁ : ∀ p, Φ.rayRef k₁ p = none)
    (hr₂ : ∀ p, Φ.rayRef k₂ p = none) : ¬ PSh L Φ T := by
  have lift : ∀ {k}, Occurs Φ k → (∀ p, Φ.rayRef k p = none) →
      Occurs (pairUnion Φ T) (2 * k) ∧
        ∀ p y, (pairUnion Φ T).rayRef (2 * k) p = some y → PlainTerm y := fun {k} ho hr => by
    refine ⟨?_, fun p y hy => ?_⟩
    · show (if 2 * k % 2 = 0 then Φ (2 * k / 2) else T (2 * k / 2)).isSome = true
      rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega]
      exact ho
    · rw [rayRef_pairUnion, ite_eq_left (by omega), show 2 * k / 2 = k by omega, hr] at hy
      cases hy
  obtain ⟨o₁, r₁⟩ := lift h₁ hr₁
  obtain ⟨o₂, r₂⟩ := lift h₂ hr₂
  obtain ⟨p₁, a₁⟩ := plain_star_isolated (L := L) r₁
  obtain ⟨p₂, a₂⟩ := plain_star_isolated (L := L) r₂
  exact not_pSh_of_two_singles (by omega) o₁ o₂ (single_correctSaturated_of_noPartner o₁ p₁)
    (single_correctSaturated_of_noPartner o₂ p₂) (.inr ⟨a₁, rfl⟩) (.inr ⟨a₂, rfl⟩)

end Rayless

/-! ## Diagrams of one vertex -/

section Lone

variable {X : RawConstellation signature} {R : LinkRelation}

/-- **A rayless star is alone a correct saturated diagram that discharges every cut** (support;
ledger S0.exec): no link ends at it, and it has no port. No choice. -/
theorem single_selected_of_rayless {Lcut : StableSite → Prop} {k : Nat} (hk : Occurs X k)
    (hr : ∀ p, X.rayRef k p = none) :
    (LinkDiagram.single X R k hk).CorrectSaturated ∧
      (LinkDiagram.single X R k hk).CutDischarged Lcut :=
  ⟨⟨LinkDiagram.single_correct k hk, LinkDiagram.single_saturated hk fun d =>
      ⟨fun hs => (by
          have h1 := hr d.left.index.val
          rw [← hs, d.left.rayRef_eq] at h1
          cases h1),
        fun ht => (by
          have h1 := hr d.right.index.val
          rw [← ht, d.right.rayRef_eq] at h1
          cases h1)⟩⟩,
    fun q _ => absurd ((LinkDiagram.single X R k hk).rayRef_starAt q.1 q.2) (by
      rw [show (LinkDiagram.single X R k hk).map.vertex q.1 = k from rfl, hr]
      exact fun h => by cases h)⟩

/-- **Two diagrams of one vertex and no edge, at one star, are isomorphic** (support; ledger
S0.exec). No choice. -/
theorem isoRel_of_lone {δ ε : LinkDiagram X R} {v : Fin δ.graph.vertexCount}
    {w : Fin ε.graph.vertexCount} (hδ : ∀ x, x = v) (hε : ∀ y, y = w)
    (eδ : δ.graph.edgeCount = 0) (eε : ε.graph.edgeCount = 0)
    (hk : δ.map.vertex v = ε.map.vertex w) : δ.IsoRel ε :=
  ⟨{ vertex := ⟨fun _ => w, fun _ => v, fun x => (hδ x).symm, fun y => (hε y).symm⟩
     edge := ⟨fun e => absurd e.isLt (by omega), fun e => absurd e.isLt (by omega),
       fun e => absurd e.isLt (by omega), fun e => absurd e.isLt (by omega)⟩
     starLabel := fun x => by rw [hδ x]; exact hk
     rayLink := fun e => absurd e.isLt (by omega) }⟩

/-- **A diagram with no edge has the identity as a principal solution** (support; ledger S0.exec):
its family of equations is empty. No choice. -/
def principalOfEdgeless (δ : LinkDiagram X R) (he : δ.graph.edgeCount = 0) :
    ScopedEquation.PrincipalFamilySolution δ.equation :=
  ⟨fun v x => .var v x, fun e => absurd e.isLt (by omega), fun η _ => ⟨η, fun _ _ => rfl⟩⟩

/-- **A diagram on rayless stars outputs a star of no ray** (support; ledger S0.exec): it has no
port. No choice. -/
theorem outputStar_zero (δ : LinkDiagram X R) (hr : ∀ v p, X.rayRef (δ.map.vertex v) p = none)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) (Lcut : StableSite → Prop) :
    (δ.outputStar u Lcut).1 = 0 := by
  show (δ.freePorts.map (δ.outputRay u Lcut)).length = 0
  cases hq : δ.freePorts with
  | nil => rfl
  | cons q _ =>
      have h := δ.rayRef_starAt q.1 q.2
      rw [hr] at h
      cases h

end Lone

/-! ## The cut of `[] ⊎ []` against an R_c-shaped arrow -/

section BlankCut

variable {B C : ZeroSort} {g : RawConstellation signature} {ρ₀ ρ₁ : SiteRelocation}

/-- **The rays of the cut of `[] ⊎ []` against `g`** (support; ledger S1.wire): the wire's two at
`2`, and `g`'s, relocated, at odd indices: an input `+(3)(π)` or an output `−(1)(t)`, both
payloads plain, or a pad. No choice beyond the relocation's. -/
theorem rayRef_blankCut (hρ : CompositeRelocations ρ₀ ρ₁)
    (hg : RcShaped (arrowQuotientTyping B C) (arrowPlacement 0 1) g) {k p : Nat}
    {x : Term signature} (hx : (compositeUnion 1 ρ₀ ρ₁ (blanks 2) g).rayRef k p = some x) :
    (k = 2 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 2) X) ∨
      (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 3) X))) ∨
    (k % 2 = 1 ∧ ((∃ π, x = LocalisedStellar.siteRay true (rootSite 3) π ∧ PlainTerm π) ∨
      (∃ t, x = LocalisedStellar.siteRay false (rootSite 1) t ∧ PlainTerm t) ∨ PlainTerm x)) := by
  unfold compositeUnion at hx
  rw [cutUnion_rayRef] at hx
  split at hx
  · rename_i hk
    refine .inr ⟨hk, ?_⟩
    rcases relocate_arrow_rays (κ := arrowQuotientTyping B C) (a := 0) rfl hg ρ₁ hx with
      ⟨π, rfl, -, hπ⟩ | ⟨t, rfl, -, ht⟩ | ⟨hp, -⟩
    · exact .inl ⟨π, by rw [hρ.2.2.1], hπ⟩
    · exact .inr (.inl ⟨t, by rw [hρ.2.2.2], ht⟩)
    · exact .inr (.inr hp)
  · split at hx
    · rw [RawConstellation.rayRef_mapRays, rayRef_blanks] at hx
      cases hx
    · rename_i hk hk4
      obtain ⟨-, hp⟩ := wire_negAtom_rayRef 1 (2, []) (3, []) hx
      have hk2 : k = 2 := by
        have := RawConstellation.isSome_of_rayRef hx
        have := wire_negAtom_isSome 1 (2, []) (3, []) this
        omega
      exact .inl ⟨hk2, hp⟩

/-- **No ray at a blank star of the cut** (support; ledger S1.wire): the relocated blank stars, at
the indices `4j`. No choice beyond the relocation's. -/
theorem rayRef_blankCut_blank {k : Nat} (hk : k % 4 = 0) (p : Nat) :
    (compositeUnion 1 ρ₀ ρ₁ (blanks 2) g).rayRef k p = none := by
  unfold compositeUnion
  rw [cutUnion_rayRef, ite_eq_right (by omega), ite_eq_left hk, RawConstellation.rayRef_mapRays,
    rayRef_blanks]
  rfl

/-- **The links of the cut of `[] ⊎ []` under ES2022's `D`** (support; ledger S0.exec): an input of
`g`, `+(3)(π)`, against the wire's `−(3)(x)`, and nothing else; the wire's `+(2)(x)` meets no `−`
ray at `(2, [])`. No choice beyond the relocation's. -/
theorem dualD_blankCut (hρ : CompositeRelocations ρ₀ ρ₁)
    (hg : RcShaped (arrowQuotientTyping B C) (arrowPlacement 0 1) g) {k p j q : Nat}
    {x y : Term signature} (hx : (compositeUnion 1 ρ₀ ρ₁ (blanks 2) g).rayRef k p = some x)
    (hy : (compositeUnion 1 ρ₀ ρ₁ (blanks 2) g).rayRef j q = some y) (hd : DualD x y) :
    (k % 2 = 1 ∧ j = 2 ∧ q = 1) ∨ (k = 2 ∧ p = 1 ∧ j % 2 = 1) := by
  have site : ∀ {m r z}, (compositeUnion 1 ρ₀ ρ₁ (blanks 2) g).rayRef m r = some z →
      ¬ PlainTerm z → ∃ b ℓ t, z = LocalisedStellar.siteRay b ℓ t ∧ PlainTerm t ∧
        ((m = 2 ∧ r = 0 ∧ b = true ∧ ℓ = rootSite 2) ∨ (m = 2 ∧ r = 1 ∧ b = false ∧
          ℓ = rootSite 3) ∨ (m % 2 = 1 ∧ b = true ∧ ℓ = rootSite 3) ∨
          (m % 2 = 1 ∧ b = false ∧ ℓ = rootSite 1)) := fun {m r z} hz hnp => by
    rcases rayRef_blankCut hρ hg hz with ⟨hm, ⟨hr, rfl⟩ | ⟨hr, rfl⟩⟩ |
        ⟨hm, ⟨π, rfl, hπ⟩ | ⟨t, rfl, ht⟩ | hp⟩
    · exact ⟨true, _, X, rfl, plainTerm_X, .inl ⟨hm, hr, rfl, rfl⟩⟩
    · exact ⟨false, _, X, rfl, plainTerm_X, .inr (.inl ⟨hm, hr, rfl, rfl⟩)⟩
    · exact ⟨true, _, π, rfl, hπ, .inr (.inr (.inl ⟨hm, rfl, rfl⟩))⟩
    · exact ⟨false, _, t, rfl, ht, .inr (.inr (.inr ⟨hm, rfl, rfl⟩))⟩
    · exact (hnp hp).elim
  obtain ⟨b, ℓ, t, rfl, ht, hcx⟩ := site hx fun hp => PlainTerm.not_hasSelectedColour hp hd.1
  obtain ⟨b', ℓ', s, rfl, hs, hcy⟩ := site hy fun hp => PlainTerm.not_hasSelectedColour hp hd.2.1
  obtain ⟨hb, hℓ, -⟩ := (LocalisedStellar.dual_siteRay_iff ht hs).mp hd
  rcases hcx with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h3, h4⟩ | ⟨h1, h3, h4⟩ <;>
    rcases hcy with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩ | ⟨g1, g3, g4⟩ | ⟨g1, g3, g4⟩ <;>
    first
      | omega
      | exact absurd (h4.symm.trans (hℓ.trans g4)) (by decide)
      | (subst h3 g3; exact absurd hb (by decide))

/-- **The diagrams that discharge the cut are the lone blank stars** (support; ledger S0.exec; the
brief: "every discharged diagram is a lone blank star, since K's +c ray is free and each h-star
forces K"): in a correct saturated diagram that discharges the cut, the wire's `+(2)(x)` would be
a free port at a cut site, and an input of `g` would be linked to the wire, so no vertex is at
either; the blank stars have no ray, so the diagram is one of them alone. No choice beyond the
relocation's. -/
theorem lone_of_discharged (hρ : CompositeRelocations ρ₀ ρ₁)
    (hg : RcShaped (arrowQuotientTyping B C) (arrowPlacement 0 1) g)
    {δ : LinkDiagram (compositeUnion 1 ρ₀ ρ₁ (blanks 2) g) DualD} (hδ : δ.CorrectSaturated)
    (hd : δ.CutDischarged (cutSites (.negAtom 1) (2, []) (3, []))) :
    δ.map.vertex ⟨0, δ.connected.1⟩ % 4 = 0 ∧
      (∀ w : Fin δ.graph.vertexCount, w = ⟨0, δ.connected.1⟩) ∧
      δ.graph.edgeCount = 0 := by
  have other : ∀ e : Fin δ.graph.edgeCount,
      (δ.map.vertex (δ.map.endPort e false).vertex % 2 = 1 ∧
        δ.map.vertex (δ.map.endPort e true).vertex = 2 ∧ (δ.map.endPort e true).position = 1) ∨
      (δ.map.vertex (δ.map.endPort e false).vertex = 2 ∧ (δ.map.endPort e false).position = 1 ∧
        δ.map.vertex (δ.map.endPort e true).vertex % 2 = 1) := fun e =>
    dualD_blankCut hρ hg (δ.rayRef_endPort e false) (δ.rayRef_endPort e true) (δ.map.edge e).link
  have noK : ∀ w, δ.map.vertex w ≠ 2 := fun w hw => by
    have r0 : (compositeUnion 1 ρ₀ ρ₁ (blanks 2) g).rayRef (δ.map.vertex w) 0 =
        some (LocalisedStellar.siteRay true (rootSite 2) X) := by
      rw [hw]
      exact compositeUnion_rayRef_wire_zero
    have hlt := δ.lt_of_rayRef_vertex r0
    have hfree : (⟨w, ⟨0, hlt⟩⟩ : δ.Port) ∈ δ.freePorts := δ.mem_freePorts.mpr fun ⟨e, c, he⟩ => by
      have o := other e
      have hv : δ.map.vertex (δ.map.endPort e c).vertex = 2 := by rw [he]; exact hw
      have hp : (δ.map.endPort e c).position = 0 := by rw [he]
      cases c <;> omega
    refine hd _ hfree true (rootSite 2) ⟨X, ?_⟩ (Or.inl rfl)
    have h := δ.rayRef_starAt w ⟨0, hlt⟩
    rw [r0] at h
    exact (Option.some.inj h).symm
  have noG : ∀ w, δ.map.vertex w % 2 = 1 → False := fun w hw => by
    have hocc : (g (δ.map.vertex w / 2)).isSome = true := by
      rcases compositeUnion_isSome (δ.map.vertexDefined w) with ⟨h4, -⟩ | h2 | ⟨-, hs⟩
      · omega
      · omega
      · exact hs
    obtain ⟨p, t, hp⟩ := holdsPlusAt_input hg hocc
    have ht : PlainTerm t := by
      rcases arrow_rays (κ := arrowQuotientTyping B C) (a := 0) rfl hg hp with ⟨π, he, hπ⟩ |
          ⟨u, he, -⟩ | hpl
      · rw [(LocalisedStellar.siteRay_inj he).2.2]; exact hπ
      · exact absurd (LocalisedStellar.siteRay_inj he).1 (by decide)
      · exact absurd hpl LocalisedStellar.siteRay_not_plain
    have rx : (compositeUnion 1 ρ₀ ρ₁ (blanks 2) g).rayRef (δ.map.vertex w) p =
        some (LocalisedStellar.siteRay true (rootSite 3) t) := by
      rw [show δ.map.vertex w = 2 * (δ.map.vertex w / 2) + 1 by omega,
        compositeUnion_rayRef_second, relocate_rayRef_siteRay ρ₁ hp, hρ.2.2.1]
    obtain ⟨r, hri, hrv⟩ := RawConstellation.exists_ray_of_rayRef rx
    obtain ⟨r', -, hr'v⟩ := RawConstellation.exists_ray_of_rayRef
      (compositeUnion_rayRef_wire_one (b := 1) (ρ₀ := ρ₀) (ρ₁ := ρ₁) (f := blanks 2) (g := g))
    have hl : DualD r.value r'.value := by
      rw [hrv, hr'v]
      exact (LocalisedStellar.dual_siteRay_iff ht plainTerm_X).mpr
        ⟨rfl, rfl, fun y => .var y, fun _ => t, by rw [Term.subst_var]; rfl⟩
    obtain ⟨e, c, he⟩ := hδ.2 ⟨w, p⟩ ⟨true, ⟨_, _, r, r', hl⟩, rfl, hri⟩
    have o := other e
    have hv : δ.map.vertex (δ.map.endPort e c).vertex = δ.map.vertex w := by rw [he]
    cases c
    · exact noK (δ.map.endPort e true).vertex (by omega)
    · exact noK (δ.map.endPort e false).vertex (by omega)
  have h4 : ∀ w, δ.map.vertex w % 4 = 0 := fun w => by
    rcases compositeUnion_isSome (δ.map.vertexDefined w) with ⟨h4, -⟩ | h2 | ⟨h1, -⟩
    · exact h4
    · exact (noK w h2).elim
    · exact (noG w h1).elim
  obtain ⟨hall, he0⟩ := δ.eq_of_noLinkAt ⟨0, δ.connected.1⟩ fun d =>
    ⟨fun hs => (by
        have h1 := rayRef_blankCut_blank (ρ₀ := ρ₀) (ρ₁ := ρ₁) (g := g) (h4 ⟨0, δ.connected.1⟩)
          d.left.index.val
        rw [← hs, d.left.rayRef_eq] at h1
        cases h1),
      fun ht => (by
        have h1 := rayRef_blankCut_blank (ρ₀ := ρ₀) (ρ₁ := ρ₁) (g := g) (h4 ⟨0, δ.connected.1⟩)
          d.right.index.val
        rw [← ht, d.right.rayRef_eq] at h1
        cases h1)⟩
  exact ⟨h4 _, hall, he0⟩

end BlankCut

/-! ## The selected composite exists, and `[] ⊎ []` meets the three requirements -/

/-- **The cut of `[] ⊎ []` against an R_c-shaped arrow has a selected execution, proved**
(generated; ledger G2.trilemma, given S0.*, S1.wire, S2.zero and S2.Ex0; the target
`Empty.blankPairSelectedExists`): `[] ⊎ []` itself, its two stars represented by the two blank
stars alone (`single_selected_of_rayless`), the only diagrams that discharge the cut
(`lone_of_discharged`); with no edge, their principal solution is the identity
(`principalOfEdgeless`), and their outputs have no ray. No principal unifier (`HMGU`) is asked.
No choice beyond the relocation's. -/
theorem blankPairSelectedExists_holds : blankPairSelectedExists := by
  intro B _ C g hg ρ₀ ρ₁ hρ
  have hocc : ∀ o : (blanks 2).Occurrence,
      Occurs (compositeUnion 1 ρ₀ ρ₁ (blanks 2) g) (4 * o.val) :=
    fun o => compositeUnion_isSome_first o.property
  refine ⟨blanks 2, fun o => LinkDiagram.single _ DualD (4 * o.val) (hocc o),
    fun o => single_selected_of_rayless (hocc o) (rayRef_blankCut_blank (by omega)),
    fun o o' ⟨i⟩ => Subtype.ext ?_, fun δ hδ hd => ?_,
    fun o => ⟨principalOfEdgeless _ rfl, variant_of_zero
      (starAt_zero_of_rayless o (rayRef_blanks 2 o.val))
      (outputStar_zero _ (fun _ p => rayRef_blankCut_blank (k := 4 * o.val) (by omega) p) _ _)⟩⟩
  · have h := i.starLabel ⟨0, Nat.one_pos⟩
    change 4 * o.val = 4 * o'.val at h
    omega
  · obtain ⟨h4, hall, he0⟩ := lone_of_discharged hρ hg hδ hd
    have hlt : (blanks 2 (δ.map.vertex ⟨0, δ.connected.1⟩ / 4)).isSome = true := by
      rcases compositeUnion_isSome (δ.map.vertexDefined ⟨0, δ.connected.1⟩) with ⟨-, hs⟩ | h2 |
          ⟨h1, -⟩
      · exact hs
      · omega
      · omega
    exact ⟨⟨_, hlt⟩, isoRel_of_lone (w := ⟨0, Nat.one_pos⟩) hall
      (fun y => Fin.ext (by have : y.val < 1 := y.isLt; show y.val = 0; omega)) he0 rfl
      (by show δ.map.vertex ⟨0, δ.connected.1⟩ = 4 * (δ.map.vertex ⟨0, δ.connected.1⟩ / 4); omega)⟩

/-- **The two blank stars meet the three requirements and fail every test, proved** (generated;
ledger G2.trilemma, given S0.*, S1.wire, S2.zero, S2.RA and S2.Ex0; the target
`Empty.blankPairMeetsAll`; VET report §1.1 (c), ll. 94–113):
1. `[] ⊎ []` is a member out of `0`, the sequent having no test (`noTest_of_uninhabited`), and not
   RA: no R_c-shaped arrow out of `0` (`not_rcShaped_of_uninhabited`), and it has stars;
2. it fails every test (`Fixtures.fixtureBlankPair_holds`);
3. against an R_c-shaped `h`, every selected execution `E` of the cut has two stars, of no ray,
   one for each blank star (`lone_of_discharged`), so `E ~ps [] ⊎ []`; and the closure principle
   holds, both sides failing: the relocated blank pair beside `K ⊎ h ⊎ T`, and `E` beside `T`,
   each with two rayless stars (`not_pSh_of_two_rayless`).
The executions are not vacuous (`blankPairSelectedExists_holds`). No choice beyond the
relocation's. -/
theorem blankPairMeetsAll_holds : blankPairMeetsAll := by
  intro B _
  refine ⟨⟨((noTest_of_uninhabited (κ := arrowQuotientTyping zero B) (a := 0) (b := 1) rfl
      (not_sortInhabited_base ())).2 _).mpr ⟨typed_blanks 2, 2, fun j hj => occurs_blanks.mp hj⟩,
      fun hra => ?_⟩, fun T _ => Fixtures.fixtureBlankPair_holds _ _ T,
    fun C h hh ρ₀ ρ₁ hρ E hE => ?_⟩
  · rcases hra with hrc | hnone
    · exact not_rcShaped_of_uninhabited (κ := arrowQuotientTyping zero B) (a := 0) (b := 1) rfl
        rfl (.inl (not_sortInhabited_base ())) _ hrc.toRcShaped
    · have h0 := hnone 0
      rw [blanks_apply, ite_eq_left (by decide : 0 < 2)] at h0
      cases h0
  obtain ⟨rep, hrep, hinj, hcov, hvar⟩ := hE
  have hl := fun o => lone_of_discharged hρ hh (hrep o).1 (hrep o).2
  have hz : ∀ o, (E.starAt o).1 = 0 := fun o => by
    obtain ⟨u, hu⟩ := hvar o
    exact zero_of_variant hu (outputStar_zero _ (fun v p => by
      obtain rfl := (hl o).2.1 v
      exact rayRef_blankCut_blank (hl o).1 p) u _)
  have hsel := fun (j : Nat) (hj : j < 2) => single_selected_of_rayless (R := DualD)
    (Lcut := cutSites (.negAtom 1) (2, []) (3, []))
    (compositeUnion_isSome_first (ρ₀ := ρ₀) (ρ₁ := ρ₁) (b := 1) (f := blanks 2) (g := h)
      ((occurs_blanks (k := 2)).mpr hj)) (rayRef_blankCut_blank (by omega))
  obtain ⟨o₀, ⟨i₀⟩⟩ := hcov _ (hsel 0 (by decide)).1 (hsel 0 (by decide)).2
  obtain ⟨o₄, ⟨i₄⟩⟩ := hcov _ (hsel 1 (by decide)).1 (hsel 1 (by decide)).2
  have k₀ : (rep o₀).map.vertex ⟨0, (rep o₀).connected.1⟩ = 0 := by
    have h := i₀.starLabel ⟨0, Nat.one_pos⟩
    rw [(hl o₀).2.1 (i₀.vertex.forward _)] at h
    exact h.symm
  have k₄ : (rep o₄).map.vertex ⟨0, (rep o₄).connected.1⟩ = 4 := by
    have h := i₄.starLabel ⟨0, Nat.one_pos⟩
    rw [(hl o₄).2.1 (i₄.vertex.forward _)] at h
    exact h.symm
  have hcase : ∀ o, ((rep o).map.vertex ⟨0, (rep o).connected.1⟩ = 0 ∧ o = o₀) ∨
      ((rep o).map.vertex ⟨0, (rep o).connected.1⟩ = 4 ∧ o = o₄) := fun o => by
    have hk2 : (rep o).map.vertex ⟨0, (rep o).connected.1⟩ / 4 < 2 := by
      rcases compositeUnion_isSome ((rep o).map.vertexDefined ⟨0, (rep o).connected.1⟩) with
          ⟨-, hs⟩ | h2 | ⟨h1, -⟩
      · exact occurs_blanks.mp hs
      · have := (hl o).1; omega
      · have := (hl o).1; omega
    have h4 := (hl o).1
    by_cases hk : (rep o).map.vertex ⟨0, (rep o).connected.1⟩ = 0
    · exact .inl ⟨hk, hinj _ _ (isoRel_of_lone (hl o).2.1 (hl o₀).2.1 (hl o).2.2 (hl o₀).2.2
        (by rw [hk, k₀]))⟩
    · have hk' : (rep o).map.vertex ⟨0, (rep o).connected.1⟩ = 4 := by omega
      exact .inr ⟨hk', hinj _ _ (isoRel_of_lone (hl o).2.1 (hl o₄).2.1 (hl o).2.2 (hl o₄).2.2
        (by rw [hk', k₄]))⟩
  have hne : o₀.val ≠ o₄.val := fun h => by
    have := congrArg (fun o => (rep o).map.vertex ⟨0, (rep o).connected.1⟩) (Subtype.ext h)
    simp only [k₀, k₄] at this
    omega
  have hne4 : o₄ ≠ o₀ := fun h => hne (congrArg Subtype.val h).symm
  refine ⟨LocalisedStellar.plainSiteEquivalent_iff.mpr ⟨⟨fun o =>
      if o = o₀ then ⟨0, rfl⟩ else ⟨1, rfl⟩,
      fun j => if j.val = 0 then o₀ else o₄, fun o => ?_, fun j => ?_⟩,
      fun o => ⟨finZeroBijection (hz o) (starAt_zero_of_rayless _ (rayRef_blanks 2 _)),
        ⟨id, id, fun _ => rfl, fun _ => rfl⟩, fun i => absurd i.isLt (by have := hz o; omega)⟩⟩,
    fun T _ => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · rcases hcase o with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · simp
    · simp [hne4]
  · have hj : j.val < 2 := occurs_blanks.mp j.property
    apply Subtype.ext
    by_cases h0 : j.val = 0
    · simp [h0]
    · simp [h0, hne4]
      omega
  · exact not_pSh_of_two_rayless (Φ := ρ₀.relocate (blanks 2)) (k₁ := 0) (k₂ := 1) (by decide)
      (by show ((ρ₀.relocate (blanks 2)) 0).isSome = true; rw [relocate_isSome]; rfl)
      (by show ((ρ₀.relocate (blanks 2)) 1).isSome = true; rw [relocate_isSome]; rfl)
      (fun p => by rw [RawConstellation.rayRef_mapRays, rayRef_blanks]; rfl)
      (fun p => by rw [RawConstellation.rayRef_mapRays, rayRef_blanks]; rfl) hp |>.elim
  · exact not_pSh_of_two_rayless hne o₀.property o₄.property
      (rayRef_none_of_starAt_zero o₀ (hz o₀)) (rayRef_none_of_starAt_zero o₄ (hz o₄)) hp |>.elim

end TranscendentalSyntax.MLL.CaseTyped.Empty
