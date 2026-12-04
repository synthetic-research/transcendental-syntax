import Experiments.CaseTyped.Empty.HomSetProofs

/-!
# R_c⁰: the trilemma at `0`, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves targets of `CaseTyped.Empty.Targets` about
GC's closure principle (B2) at `0`, the third step of the review of #577's proof order (§4, item 3:
"Prove `trilemmaAtEmpty`, then VET's passing-arrow version and the two-blank counterexample. These
settle a real Question III/IV constraint and should remain independent of any chosen resolution").
It is a proofs module, apart from the specification, which was committed before it.

**What it proves.**
- *ET's obstruction R7 at `∅`* (`trilemmaAtEmpty_holds`), for every inhabited `B` and every
  relocations of a composite, with the pole `P_sh` unchanged:
  1. `∅`, relocated, passes `K ⊎ id_B` (with the empty test) at the cut's location
     (`pSh_emptyClosure`): the union has two stars, R00's wire `K = [+c(x), −d(x)]` and `id_B`
     relocated, `[+d(x), −q(x)]`, whose one link is `−d(x)`–`+d(x)` (`partnerC_emptyClosure`); no
     star is an alternative; so the skeleton is one edge between two vertices, a tree, and the
     one-edge diagram, correct since both payloads are `x`, and saturated since the other two rays
     have no partner, gives the one shadow class (F3, `pSh_of_tree_of_labelled`);
  2. `∅` fails the empty test: `∅ ⊎ ∅` has no diagram (`not_pSh_empty_empty`);
  3. so no `E` is both `≃_c` to `∅` and the composite of the closure principle at `(∅, id_B)`: the
     principle at the empty test would make `E` pass it, and `≃_c` would make `∅` pass it.
  Only the class of `E` against the one test `∅` is used, so it holds for every execution (VET's
  report, l. 58).

**Source contract.** The targets', in `CaseTyped.Empty.Targets`: ET's record
(issuecomment-7237443079), ll. 58–70; ET's report (evidence/judgment-P1/ET), §1.4, R7,
ll. 223–259; VET's record (issuecomment-7238094827), ll. 36–56; VET's report, §1.1, ll. 43–140.
The supplied items read: S1's sort `0` with Z2, through `zeroLocation`; R00's wire (S1.wire), in
`closureTest`; the relocations of a composite (`CompositeRelocations`). The base's F3
(`CaseTyped.TreeComponents`: `pSh_of_tree_of_labelled`, `skeletonForest_of_star`, l. 527, and
`SkeletonTree`, l. 451), the one-link diagram (`LinkDiagram.ofLink`, `CaseTyped.Diagrams`, l. 436)
and its correctness (`correct_of_solves`, `edgeHolds_iff_payloads`, `CaseTyped.Grounding`,
ll. 1331 and 1374), as `exists_correctSaturated_pointHolder` (`CaseTyped.Members`, l. 375) reads
them.

**What is not claimed.** VET's proposition (`trilemmaPassingArrows`) and the two blank stars
(`blankPairMeetsAll`) stay targets: they are not proved here. No resolution among A, B and C: the
trilemma is a constraint, not a choice;
neither Resolution B's pole, nor GC's `Ex_sl`, nor GC's dead constellation is defined or used.
No global congruence of `EquivInBy`, and no replacement of `EquivC`. No closure of any gate, and
nothing about identity types.

**Choices made here.**
- *The private helper copies, since calibration modules cannot be imported*: from
  `CaseTyped.EmptyTypeCalibration`, `rayRef_of_relocate` (its `exists_rayRef_of_relocate`).
- *The tree route*: the one shadow class is F3's, through the stars' labels given explicitly (no
  star is an alternative), so with no choice, rather than by a shadow isomorphism built by hand.

**Choice.** `closureLocation_sortAt` and `closureLocation_sites` use none. The lemmas on the union,
`rayRef_emptyClosure` to `typed_emptyClosure`, `pSh_emptyClosure` and `trilemmaAtEmpty_holds` use
`Classical.choice`, through `SiteRelocation.relocate`, whose colour renaming uses it, as every
statement with a relocated constellation does.

**Ledger** (plan §4). Scope: empty. Generated, proved: `trilemmaAtEmpty_holds` (G2.trilemma, given
S0.*, S1.wire and S2.zero), so the target `trilemmaAtEmpty` is proved. Support, proved:
`rayRef_emptyClosure`, `occurs_emptyClosure` (S1.wire); `partnerC_emptyClosure`,
`not_altIn_emptyClosure` and `h3c_emptyClosure` (S0.H3c); `closureLocation_sortAt` and
`closureLocation_sites` (S0.interface);
`typed_emptyClosure` (S0.universe); `pSh_emptyClosure` (S0.psh). The private helpers have no rows.
Supplied here: nothing.

**Imports.** `CaseTyped.Empty.HomSetProofs`, and through it `CaseTyped.Empty.Targets` and the base:
`CaseTyped.TreeComponents` (F3), `CaseTyped.CopyLawExecutions` (`wire_negAtom_rayRef`, `inT_X`),
`CaseTyped.Composition` (`rayRef_idArrow`), `CaseTyped.InternalCompleteness` (`not_pSh_empty_empty`,
`testUniverse_empty`, `hasPartner_of_linkable`). No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Empty

open SourceStellar

/-! ## The location of the cut -/

/-- **The sorts of the cut's location** (support; ledger S0.interface): `A` at the input, `C` at
the output, `B` at both cut sites. No choice. -/
theorem closureLocation_sortAt (A B C : ZeroSort) :
    (closureLocation A B C).sortAt (rootSite 0) = some A ∧
      (closureLocation A B C).sortAt (rootSite 1) = some C ∧
      (closureLocation A B C).sortAt (rootSite 2) = some B ∧
      (closureLocation A B C).sortAt (rootSite 3) = some B := by
  simp [closureLocation, zeroLocation, arrowLocation, placedLocation, arrowPlacement, rootPlacement,
    formulaLocation, Location.union, Location.single, Location.empty, rootSite, arrowQuotientTyping]

/-- **The sites of the cut's location** (support; ledger S0.interface): the roots `0` to `3`. No
choice. -/
theorem closureLocation_sites (A B C : ZeroSort) :
    ∀ {n : Nat}, n ≤ 3 → (closureLocation A B C).sites (rootSite n)
  | 0, _ => .inl (arrowLocation_sites.mpr (.inl rfl))
  | 1, _ => .inl (arrowLocation_sites.mpr (.inr rfl))
  | 2, _ => .inr (.inl rfl)
  | 3, _ => .inr (.inr rfl)
  | _ + 4, h => absurd h (by omega)

/-- **Distinct roots are distinct sites** (support; no ledger item). -/
private theorem rootSite_ne {m m' : Nat} (h : m ≠ m') : rootSite m ≠ rootSite m' := fun e => by
  unfold rootSite at e
  injection e with e
  injection e with e
  exact h e

/-! ## `∅` against `K ⊎ id_B` -/

section EmptyClosure

variable {ρ₀ ρ₁ : SiteRelocation}

/-- **A ray of a relocated constellation is a relocated ray** (copy of
`CaseTyped.EmptyTypeCalibration`'s `exists_rayRef_of_relocate`). -/
private theorem rayRef_of_relocate (ρ : SiteRelocation) {Φ : RawConstellation signature}
    {j p : Nat} {x : Term signature} (h : (ρ.relocate Φ).rayRef j p = some x) :
    ∃ y, Φ.rayRef j p = some y ∧ x = ρ.ray y := by
  change (Φ.mapRays ρ.ray).rayRef j p = some x at h
  rw [RawConstellation.rayRef_mapRays] at h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨y, hy, rfl⟩

/-- **The rays of `∅ ⊎ (K ⊎ id_B ⊎ ∅)`** (support; ledger S1.wire): `∅`, relocated, has none; the
wire `K = [+(2)(x), −(3)(x)]` is star `1`, and `id_B`, relocated so that its input is `(3, [])`,
`[+(3)(x), −(1)(x)]`, is star `5`. -/
theorem rayRef_emptyClosure (hρ : CompositeRelocations ρ₀ ρ₁) {n p : Nat} {x : Term signature}
    (h : (pairUnion (ρ₀.relocate (emptyConstellation signature))
      (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature))).rayRef n p = some x) :
    (n = 1 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 2) X) ∨
      (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 3) X))) ∨
    (n = 5 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 3) X) ∨
      (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) X))) := by
  rw [rayRef_pairUnion] at h
  split at h
  · obtain ⟨y, hy, -⟩ := rayRef_of_relocate ρ₀ h
    cases hy
  · rename_i hn
    unfold closureTest at h
    rw [RawConstellation.rayRef_disjointUnion, RawConstellation.rayRef_disjointUnion] at h
    split at h
    · rename_i hm
      split at h
      · rename_i hi
        obtain ⟨hj, hp⟩ := wire_negAtom_rayRef 1 (2, []) (3, []) h
        exact .inl ⟨by omega, hp⟩
      · rename_i hi
        obtain ⟨y, hy, rfl⟩ := rayRef_of_relocate ρ₁ h
        obtain ⟨hj, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := rayRef_idArrow hy
        · refine .inr ⟨by omega, .inl ⟨rfl, ?_⟩⟩
          rw [LocalisedStellar.relocate_siteRay, hρ.2.2.1]
        · refine .inr ⟨by omega, .inr ⟨rfl, ?_⟩⟩
          rw [LocalisedStellar.relocate_siteRay, hρ.2.2.2]
    · cases h

/-- **The stars of `∅ ⊎ (K ⊎ id_B ⊎ ∅)`** (support; ledger S1.wire): `1` and `5`. -/
theorem occurs_emptyClosure {n : Nat}
    (h : Occurs (pairUnion (ρ₀.relocate (emptyConstellation signature))
      (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature))) n) : n = 1 ∨ n = 5 := by
  unfold Occurs pairUnion RawConstellation.disjointUnion at h
  split at h
  · exact absurd h (by rw [relocate_isSome]; exact Bool.false_ne_true)
  · rename_i hn
    unfold closureTest RawConstellation.disjointUnion at h
    split at h
    · rename_i hm
      split at h
      · rename_i hi
        have := wire_negAtom_isSome 1 (2, []) (3, []) h
        omega
      · rename_i hi
        rw [relocate_isSome] at h
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
        have := (idArrow_apply hs).1
        omega
    · exact absurd h Bool.false_ne_true

/-- **The one link of `∅ ⊎ (K ⊎ id_B ⊎ ∅)`** (support; ledger S0.H3c): `K`'s `−(3)(x)`, ray
`(1, 1)`, and the relocated identity's `+(3)(x)`, ray `(5, 0)`. The other two rays face no ray of
the opposite sign at their sites. -/
theorem partnerC_emptyClosure (hρ : CompositeRelocations ρ₀ ρ₁) {L : Location emptyBaseSignature}
    {k p j q : Nat}
    (h : PartnerC L (pairUnion (ρ₀.relocate (emptyConstellation signature))
      (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature))) k p j q) :
    (k = 1 ∧ p = 1 ∧ j = 5 ∧ q = 0) ∨ (k = 5 ∧ p = 0 ∧ j = 1 ∧ q = 1) := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  obtain ⟨b, ℓ, t, u, rfl, rfl, -⟩ := hd
  rcases rayRef_emptyClosure hρ hx with
      ⟨rfl, ⟨rfl, hx'⟩ | ⟨rfl, hx'⟩⟩ | ⟨rfl, ⟨rfl, hx'⟩ | ⟨rfl, hx'⟩⟩ <;>
    obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hx' <;>
    rcases rayRef_emptyClosure hρ hy with ⟨rfl, ⟨rfl, hy'⟩ | ⟨rfl, hy'⟩⟩ |
      ⟨rfl, ⟨rfl, hy'⟩ | ⟨rfl, hy'⟩⟩ <;>
    obtain ⟨hb, hℓ, -⟩ := LocalisedStellar.siteRay_inj hy' <;>
    first
      | exact absurd hb (by decide)
      | exact absurd hℓ (rootSite_ne (by decide))
      | exact .inl ⟨rfl, rfl, rfl, rfl⟩
      | exact .inr ⟨rfl, rfl, rfl, rfl⟩

/-- **No star of `∅ ⊎ (K ⊎ id_B ⊎ ∅)` is an alternative** (support; ledger S0.H3c): the relocated
`∅` has no star, and of the test's stars `K` alone holds a `+` ray at `(2, [])` and the relocated
identity alone at `(3, [])`. -/
theorem not_altIn_emptyClosure (hρ : CompositeRelocations ρ₀ ρ₁) {L : Location emptyBaseSignature}
    (k : Nat) (d : StableSite) :
    ¬ AltIn L (ρ₀.relocate (emptyConstellation signature))
      (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature)) k d := by
  rintro (⟨-, -, ⟨p, t, hp⟩, -⟩ | ⟨-, -, ⟨p, t, hp⟩, k', hk', ⟨p', t', hp'⟩⟩)
  · obtain ⟨y, hy, -⟩ := rayRef_of_relocate ρ₀ hp
    cases hy
  · have hpl : ∀ {j r u}, (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature)).rayRef
        j r = some (LocalisedStellar.siteRay true d u) →
        (j = 0 ∧ d = rootSite 2) ∨ (j = 2 ∧ d = rootSite 3) := fun {j r u} h => by
      have h' : (pairUnion (ρ₀.relocate (emptyConstellation signature))
          (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature))).rayRef (2 * j + 1) r =
          some (LocalisedStellar.siteRay true d u) := by
        rw [rayRef_pairUnion, ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]
        exact h
      rcases rayRef_emptyClosure hρ h' with ⟨hj, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨hj, ⟨-, he⟩ | ⟨-, he⟩⟩ <;>
        obtain ⟨hb, hd, -⟩ := LocalisedStellar.siteRay_inj he
      · exact .inl ⟨by omega, hd⟩
      · cases hb
      · exact .inr ⟨by omega, hd⟩
      · cases hb
    rcases hpl hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hpl hp' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · exact hk' (by omega)
    · exact rootSite_ne (by decide) (h₂.symm.trans h₄)
    · exact rootSite_ne (by decide) (h₂.symm.trans h₄)
    · exact hk' (by omega)

/-- **H3_c on `(∅, K ⊎ id_B ⊎ ∅)`** (support; ledger S0.H3c): no star is an alternative, so each
ray is its own skeleton key, and each ray has at most one partner (`partnerC_emptyClosure`). -/
theorem h3c_emptyClosure (hρ : CompositeRelocations ρ₀ ρ₁) {L : Location emptyBaseSignature} :
    H3c L (ρ₀.relocate (emptyConstellation signature))
      (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature)) := by
  have hnalt := not_altIn_emptyClosure (L := L) hρ
  have hkey : ∀ {k p K}, SkelOf L (ρ₀.relocate (emptyConstellation signature))
      (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature)) k p K → K = .ray k p := by
    rintro k p K (⟨d, hd, -⟩ | ⟨-, rfl⟩)
    · exact (hnalt k d hd).elim
    · rfl
  refine ⟨splitsWellShaped_of_noAlt fun k d h => ?_, splitsWellShaped_of_noAlt fun k d h => ?_,
    fun k p k' p' j q j' q' K K₁ K₂ hK hK' hP hP' hK₁ hK₂ => ?_, fun k p j q q' hP hP' => ?_⟩
  · refine hnalt (2 * k) d (.inl ⟨?_, ?_⟩)
    · omega
    · rw [show 2 * k / 2 = k by omega]
      exact h
  · refine hnalt (2 * k + 1) d (.inr ⟨?_, ?_⟩)
    · omega
    · rw [show (2 * k + 1) / 2 = k by omega]
      exact h
  · rw [hkey hK] at hK'
    injection hkey hK' with hk hp
    rw [hkey hK₁, hkey hK₂]
    rcases partnerC_emptyClosure hρ hP with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ <;>
      rcases partnerC_emptyClosure hρ hP' with ⟨h₅, h₆, h₇, h₈⟩ | ⟨h₅, h₆, h₇, h₈⟩
    all_goals first | (subst h₃ h₄ h₇ h₈; rfl) | omega
  · rcases partnerC_emptyClosure hρ hP with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ <;>
      rcases partnerC_emptyClosure hρ hP' with ⟨h₅, h₆, h₇, h₈⟩ | ⟨h₅, h₆, h₇, h₈⟩ <;> omega

/-- **`K ⊎ id_B ⊎ ∅` is typed at the cut's location** (support; ledger S0.universe): each of its
two stars has the one variable `x`, at `B` (Z2: `B` inhabited), at sites of sort `B`. -/
theorem typed_emptyClosure (hρ : CompositeRelocations ρ₀ ρ₁) {A B : ZeroSort}
    (hB : SortInhabited emptyBaseSignature B) :
    Typed emptyBaseSignature (closureLocation A B B)
      (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature)) := by
  obtain ⟨-, hq, hc, hd⟩ := closureLocation_sortAt A B B
  have hray : ∀ (b : Bool) (n : Nat), (n = 1 ∨ n = 2 ∨ n = 3) →
      (closureLocation A B B).sortAt (rootSite n) = some B →
      RayTyped emptyBaseSignature (closureLocation A B B) (fun y => if y = 0 then some B else none)
        (LocalisedStellar.siteRay b (rootSite n) X) := fun b n hn hs =>
    .inl ⟨b, rootSite n, X, rfl, closureLocation_sites A B B (by omega), .inl ⟨B, hs, inT_X hB⟩⟩
  intro k s hk
  refine ⟨fun y => if y = 0 then some B else none, fun i => ?_⟩
  obtain ⟨r, hri, hrv⟩ : ∃ r : IndexedRay (closureTest ρ₁ Fixtures.idArrow
      (emptyConstellation signature)) k, r.index.val = i.val ∧ r.value = s.2 i :=
    ⟨⟨s.1, s.2, hk, i⟩, rfl, rfl⟩
  have h' : (pairUnion (ρ₀.relocate (emptyConstellation signature))
      (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature))).rayRef (2 * k + 1) i.val =
      some (s.2 i) := by
    rw [rayRef_pairUnion, ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega, ← hri,
      ← hrv]
    exact r.rayRef_eq
  rcases rayRef_emptyClosure hρ h' with ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨-, ⟨-, he⟩ | ⟨-, he⟩⟩ <;>
    rw [he]
  · exact hray true 2 (by omega) hc
  · exact hray false 3 (by omega) hd
  · exact hray true 3 (by omega) hd
  · exact hray false 1 (by omega) hq

/-- **`∅` passes `K ⊎ id_B` at the cut's location, with the pole unchanged** (support; ledger
S0.psh; ET record ll. 58–59: "The cut union K ⊎ id_B is one tree component with one shadow, so it
passes"; VET report §1.1 (a), ll. 52–56): the pair is in the universe (`typed_emptyClosure`,
`h3c_emptyClosure`), no star is an alternative, so the bundle hypotheses hold vacuously; the
skeleton is the one edge between `K` and the relocated identity (`partnerC_emptyClosure`), a tree;
and the one-link diagram is correct, both payloads being `x`, and saturated, the other two rays
having no partner. So one shadow class (F3, `pSh_of_tree_of_labelled`), with the stars labelled
explicitly. -/
theorem pSh_emptyClosure (hρ : CompositeRelocations ρ₀ ρ₁) {B : ZeroSort}
    (hB : SortInhabited emptyBaseSignature B) :
    PSh (closureLocation zero B B) (ρ₀.relocate (emptyConstellation signature))
      (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature)) := by
  have hnalt := not_altIn_emptyClosure (L := closureLocation zero B B) hρ
  have hkey : ∀ {k p K}, SkelOf (closureLocation zero B B)
      (ρ₀.relocate (emptyConstellation signature))
      (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature)) k p K → K = .ray k p := by
    rintro k p K (⟨d, hd, -⟩ | ⟨-, rfl⟩)
    · exact (hnalt k d hd).elim
    · rfl
  have hlink : ∀ {K K'}, SkelLink (closureLocation zero B B)
      (ρ₀.relocate (emptyConstellation signature))
      (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature)) K K' →
      (K = .ray 1 1 ∧ K' = .ray 5 0) ∨ (K = .ray 5 0 ∧ K' = .ray 1 1) := by
    rintro K K' ⟨k, p, j, q, hK, hK', hP⟩
    rw [hkey hK, hkey hK']
    rcases partnerC_emptyClosure hρ hP with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  -- The rays of the link, and its existence.
  have hr₁ : (pairUnion (ρ₀.relocate (emptyConstellation signature))
      (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature))).rayRef 1 1 =
      some (LocalisedStellar.siteRay false (rootSite 3) X) := by
    rw [rayRef_pairUnion, ite_eq_right (by omega)]
    unfold closureTest
    rw [RawConstellation.rayRef_disjointUnion, RawConstellation.rayRef_disjointUnion]
    exact wire_negAtom_rayRef_one 1 (2, []) (3, [])
  have hr₂ : (pairUnion (ρ₀.relocate (emptyConstellation signature))
      (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature))).rayRef 5 0 =
      some (LocalisedStellar.siteRay true (rootSite 3) X) := by
    rw [rayRef_pairUnion, ite_eq_right (by omega)]
    unfold closureTest
    rw [RawConstellation.rayRef_disjointUnion, RawConstellation.rayRef_disjointUnion]
    show (ρ₁.relocate Fixtures.idArrow).rayRef 0 0 = _
    have hid : Fixtures.idArrow.rayRef 0 0 = some (LocalisedStellar.siteRay true (rootSite 0) X) :=
      rfl
    rw [relocate_rayRef_siteRay ρ₁ hid, hρ.2.2.1]
  have hP : PartnerC (closureLocation zero B B) (pairUnion (ρ₀.relocate (emptyConstellation
      signature)) (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature))) 1 1 5 0 :=
    ⟨_, _, hr₁, hr₂, dualC_of_caseTyped (b := false)
      ⟨B, closureLocation_sites zero B B (by omega), (closureLocation_sortAt zero B B).2.2.2⟩
      plainTerm_X plainTerm_X⟩
  have hjoin : SkelLink (closureLocation zero B B) (ρ₀.relocate (emptyConstellation signature))
      (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature)) (.ray 1 1) (.ray 5 0) :=
    ⟨1, 1, 5, 0, .inr ⟨fun ⟨d, hd⟩ => hnalt 1 d hd, rfl⟩, .inr ⟨fun ⟨d, hd⟩ => hnalt 5 d hd, rfl⟩,
      hP⟩
  -- The tree.
  have hvert : ∀ {V}, SkelVertex (closureLocation zero B B)
      (ρ₀.relocate (emptyConstellation signature))
      (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature)) V →
      V = .star 1 ∨ V = .star 5 := by
    rintro V ⟨k, hk, ⟨d, hd, -⟩ | ⟨-, rfl⟩⟩
    · exact (hnalt k d hd).elim
    · rcases occurs_emptyClosure hk with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
  have h15 : SkelJoined (closureLocation zero B B) (ρ₀.relocate (emptyConstellation signature))
      (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature)) (.star 1) (.star 5) :=
    .step ⟨_, _, hjoin, rfl, rfl⟩ (.refl _)
  have htree : SkeletonTree (closureLocation zero B B) (ρ₀.relocate (emptyConstellation signature))
      (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature)) := by
    refine ⟨skeletonForest_of_star (.star 1) (fun K K' h => ?_)
      (fun K₁ K₁' K₂ K₂' h₁ h₂ e hc => ?_), fun V W hV hW => ?_⟩
    · rcases hlink h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, by decide⟩
      · exact .inr ⟨by decide, rfl⟩
    · rcases hlink h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hc rfl).elim
      · rcases hlink h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd e (by decide)
        · exact ⟨rfl, rfl⟩
    · rcases hvert hV with rfl | rfl <;> rcases hvert hW with rfl | rfl
      · exact .refl _
      · exact h15
      · exact h15.symm
      · exact .refl _
  -- The one-link diagram, correct and saturated.
  obtain ⟨r₁, hr₁i, hr₁v⟩ := RawConstellation.exists_ray_of_rayRef hr₁
  obtain ⟨r₂, hr₂i, hr₂v⟩ := RawConstellation.exists_ray_of_rayRef hr₂
  have hl : DualC (closureLocation zero B B) r₁.value r₂.value := by
    rw [hr₁v, hr₂v]
    exact dualC_of_caseTyped (b := false)
      ⟨B, closureLocation_sites zero B B (by omega), (closureLocation_sortAt zero B B).2.2.2⟩
      plainTerm_X plainTerm_X
  let δ := LinkDiagram.ofLink r₁ r₂ hl
  have hδ : δ.CorrectSaturated := by
    refine ⟨δ.correct_of_solves (ξ := fun _ y => .var y) fun e => ?_, ?_⟩
    · exact (δ.edgeHolds_iff_payloads (e := e) hr₁v hr₂v plainTerm_X plainTerm_X).mpr rfl
    · rintro ⟨w, pos⟩ hlk
      obtain ⟨j, q, hP'⟩ := hasPartner_of_linkable hlk
      rcases fin_two_eq_zero_or_one w with rfl | rfl
      · change PartnerC _ _ 1 pos j q at hP'
        rcases partnerC_emptyClosure hρ hP' with ⟨-, rfl, -, -⟩ | ⟨h, -⟩
        · exact ⟨⟨0, Nat.one_pos⟩, false, rayPort_ext rfl hr₁i⟩
        · omega
      · change PartnerC _ _ 5 pos j q at hP'
        rcases partnerC_emptyClosure hρ hP' with ⟨h, -⟩ | ⟨-, rfl, -, -⟩
        · omega
        · exact ⟨⟨0, Nat.one_pos⟩, true, rayPort_ext rfl hr₂i⟩
  refine pSh_of_tree_of_labelled ⟨⟨fun k s hk => ?_, 0, fun k hk => ?_⟩,
      ⟨typed_emptyClosure hρ hB, 3, fun k hk => ?_⟩, h3c_emptyClosure hρ⟩
    (fun k _ => ⟨.star k, .inr ⟨fun ⟨d, hd⟩ => hnalt k d hd, rfl⟩⟩)
    (fun k d _ _ _ _ _ _ hd => (hnalt k d hd).elim) (fun k _ d _ _ _ _ hd => (hnalt k d hd).elim)
    htree ⟨δ, hδ⟩
  · exact absurd hk (by
      change ¬ ((emptyConstellation signature k).map _ = some s)
      exact fun h => by cases h)
  · exact absurd hk (by rw [relocate_isSome]; exact Bool.false_ne_true)
  · have := occurs_emptyClosure (ρ₀ := ρ₀) (n := 2 * k + 1) (by
      unfold Occurs
      rw [show (pairUnion (ρ₀.relocate (emptyConstellation signature))
        (closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature))) (2 * k + 1) =
        closureTest ρ₁ Fixtures.idArrow (emptyConstellation signature) k by
          show (if (2 * k + 1) % 2 = 0 then _ else _) = _
          rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]]
      exact hk)
    omega

end EmptyClosure

/-! ## The trilemma at `∅` -/

/-- **The trilemma at `∅`, ET's obstruction R7, proved** (generated; ledger G2.trilemma, given S0.*,
S1.wire and S2.zero; the target `Empty.trilemmaAtEmpty`; ET record ll. 58–65; ET report §1.4,
R7 (a); VET report §1.1 (a)): for every inhabited `B` and every relocations of a composite, `∅`
passes `K ⊎ id_B` with the empty test (`pSh_emptyClosure`), and fails the empty test
(`not_pSh_empty_empty`); so GC's closure principle at `(∅, id_B)` would make any composite `E` pass
the empty test, and `E ≃_c ∅` would make `∅` pass it. These three cannot all hold: the identity law
at the located arrow `∅`, even only up to `≃_c`; the arrow `∅`; and (B2) with the pole unchanged.
Only `E`'s verdict against the one test `∅` is used, so this holds for every execution. No
resolution among A, B and C is claimed: the trilemma is a constraint, not a choice. -/
theorem trilemmaAtEmpty_holds : trilemmaAtEmpty := by
  intro B hB ρ₀ ρ₁ hρ
  have hpass := pSh_emptyClosure hρ ((inhabited_iff_sortInhabited B).mp hB)
  refine ⟨hpass, not_pSh_empty_empty, fun E ⟨hE, hcl⟩ =>
    not_pSh_empty_empty (L := zeroLocation zero B) ?_⟩
  exact (hE _ testUniverse_empty).mp ((hcl _ testUniverse_empty).mp hpass)

end TranscendentalSyntax.MLL.CaseTyped.Empty
