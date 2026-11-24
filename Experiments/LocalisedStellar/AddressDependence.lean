import Experiments.LocalisedStellar.IdentityFailures

/-!
# The localised stellar model: the addresses of a cut, up to presentation

Up to presentation alone, the frozen contraction does not commute with relocation, and the frozen
cut and the wired cut of members depend on the addresses of the cut formula, for one-formula members
and for morphisms of two-formula members, in the localised stellar model ((V0) in #58, C3), under
the library's assumption on unification (`hMGU`). Up to the sites of plain rays they do commute and
do not depend on them (`LocalisedStellar.CutRelocation`, `LocalisedStellar.AddressIndependence`):
the frozen rays keep their sites as the symbols of plain rays. Like the rest of the model, this is
an experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**What it proves.**
- *Relocation* (`not_frozenContraction_relocate`, `not_cut_relocate`). For `[±ℓ(X)]` and a
  relocation that moves `ℓ`, the frozen contraction at `ρℓ` of the relocated constellation is
  `[(ρℓ)(X)]`, and the relocated frozen contraction at `ℓ` is `[ℓ(X)]`: plain rays with different
  symbols. Likewise for the frozen cut of `∅`, a member of `⊢ Xᵢ^⊥`, and the axiom's vehicle, with a
  relocation that moves the address of the cut formula and keeps the context.
- *Addresses* (`cut_address_dependent`, `wiredCut_address_dependent`). The same members cut at `w`
  and at `w'` give `[w(X), −u(X)]` and `[w'(X), −u(X)]`, and through the wiring, at `w` and `v` and
  at `w'` and `v'`, likewise, whatever the second addresses.
  ```lean
  theorem wiredCut_address_dependent
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) (i : Nat)
      {w v w' v' u : SequentVertex} (hwv : w ≠ v)
      (hwu : w ≠ u) (hvu : v ≠ u) (hwv' : w' ≠ v') (hwu' : w' ≠ u) (hvu' : v' ≠ u) (hne : w ≠ w') :
      (placed [(.negAtom i, w)] (emptyConstellation signature) ∧
          placed [(Formula.dual (.negAtom i), v), (.negAtom i, u)] (wire v u)) ∧
        (placed [(.negAtom i, w')] (emptyConstellation signature) ∧
          placed [(Formula.dual (.negAtom i), v'), (.negAtom i, u)] (wire v' u)) ∧
        ¬ (wiredCut hMGU (.negAtom i) w v (emptyConstellation signature)
            (wire v u)).PresentationEquivalent
          (wiredCut hMGU (.negAtom i) w' v' (emptyConstellation signature) (wire v' u))
  ```
- *Morphisms* (`comp_address_dependent`). The morphism `Xⱼ → Xᵢ^⊥ ⊗ Xⱼ` that misses a leaf, composed
  with the wiring of `B = Xᵢ^⊥ ⊗ Xⱼ`, which presents its canonical identity
  (`canonicalIdentity_equivalent_wiring`, `LocalisedStellar.CanonicalIdentity`), at the roots, with
  `B` at `1` and `B^⊥` at `2`, and with `B` at `4` and `B^⊥` at `5`: each composite keeps the
  wiring's ray at the missed leaf, frozen into a plain ray with the symbol of that leaf, at `1` in
  the one and at `4` in the other. They are equal as morphisms (`comp_independent_of_addresses`),
  and not equivalent presentations.

**The proof** (#58 issuecomment-7130762144). A plain site ray keeps its symbol under a renaming, so
under presentation equivalence (`HasPlainSiteRay.of_equivalent`, `LocalisedStellar.FrozenWires`).
The constellations here are one ray or lists of wires: a one-ray constellation, and a list of wires
with no link, are only frozen, and the other cuts are computed as lists of wires.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`.
- Item 2 [H4]: located rays, relocated and frozen.
- Items 4–9 [H1–H4]: the members, of formulas, placements and sequents.
- Item 10: the axiom's vehicle and the polarised cut wiring.
Item 3 (the selection) is the colours of the cut formulas' sites.

**Changes from the research proofs.** The statements are those of the probe, but for two.
`wiredCut_address_dependent` is for the staged wired cut of `LocalisedStellar.WiredCut`, where the
probe's is for the frozen contraction of the two members and the wiring, with the same hypotheses;
its two cuts are computed through the coherence of two cuts (`exists_twoCuts_ofPairs`).
`comp_address_dependent` is new. The probe's `frozenContraction_of_unlinked`, `wire_unlinked` and
`not_equivalent_frozen_wires` are replaced by the plain site rays of frozen wires
(`LocalisedStellar.FrozenWires`).

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The other results that bound the model stay where they bound: the unrestricted cut
rule (`naive_cut_fails`, `LocalisedStellar.Cut`), completeness on an unbalanced sequent
(`negLeavesLinking_mem_sequent`, `LocalisedStellar.BalancedCompleteness`) and associativity on
arbitrary behaviours (`par_not_assoc`, `tensor_not_assoc`, `LocalisedStellar.Associativity`).
Statements of the research probe `Probe/FrozenCutRelocation.lean` (its failures up to presentation),
of branch `research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ## One ray -/

section OneRay

/-- **No link in a one-ray constellation.** -/
theorem oneRay_unlinked {b : Bool} {ℓ : StableSite} {B : Bool → Nat → Prop}
    (hB : ∀ p f, B p f → selectStable p f) : DependencyEdge (oneRay b ℓ X) B → False := fun d => by
  have hl := (oneRay_rayRef d.left.rayRef_eq).2.2
  have hr := (oneRay_rayRef d.right.rayRef_eq).2.2
  have hd := Dual.mono hB d.dual
  rw [hl, hr] at hd
  simpa using ((dual_siteRay_iff plainTerm_X plainTerm_X).mp hd).1

/-- **A one-ray constellation frozen at its site**: the plain ray with the site's symbol. -/
theorem freeze_oneRay {L : StableSite → Prop} {b : Bool} {ℓ : StableSite} (h : L ℓ) :
    freeze L (oneRay b ℓ X) = RawConstellation.ofList [unaryStar (unaryApp ℓ.colour X)] := by
  unfold freeze
  rw [RawConstellation.mapRays_ofList]
  show RawConstellation.ofList [unaryStar (freezeRay L (siteRay b ℓ X))] = _
  rw [freezeRay_siteRay plainTerm_X h]

/-- **The rays of a one-star constellation are its star's.** -/
theorem rayRef_singleton {s : RawStar signature} {k p : Nat} {v : Term signature}
    (h : (RawConstellation.ofList [s]).rayRef k p = some v) : ∃ q : Fin s.1, v = s.2 q := by
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef h
  obtain ⟨n, f, hf, q⟩ := r
  have hk : ([s] : List (RawStar signature))[k]? = some ⟨n, f⟩ := hf
  cases k with
  | zero =>
      have e := Option.some.inj hk
      subst e
      exact ⟨q, rfl⟩
  | succ k => simp at hk

/-- **The frozen contraction does not commute with relocation up to presentation alone.** For the
one-star constellation `[±ℓ(X)]` and a relocation that moves `ℓ`: the frozen contraction at `ρℓ` of
the relocated constellation is `[(ρℓ)(X)]`, the relocated frozen contraction at `ℓ` is `[ℓ(X)]`,
both plain, with different symbols. -/
theorem not_frozenContraction_relocate {ρ : SiteRelocation} {ℓ : StableSite} (h : ρ.map ℓ ≠ ℓ)
    (b : Bool) :
    ¬ (frozenContraction hMGU (ρ.imageSites (· = ℓ))
        (ρ.relocate (oneRay b ℓ X))).PresentationEquivalent
      (ρ.relocate (frozenContraction hMGU (· = ℓ) (oneRay b ℓ X))) := by
  rintro ⟨e⟩
  rw [relocate_oneRay, SiteRelocation.imageSites_singleton] at e
  obtain ⟨e₁⟩ := contracted_of_unlinked hMGU (B := siteColours (· = ρ.map ℓ))
    (oneRay_unlinked (b := b) (ℓ := ρ.map ℓ) (siteColours_le_selectStable _))
  obtain ⟨e₂⟩ := contracted_of_unlinked hMGU (B := siteColours (· = ℓ))
    (oneRay_unlinked (b := b) (ℓ := ℓ) (siteColours_le_selectStable _))
  obtain ⟨e₃⟩ := relocate_presentationEquivalent (ρ := ρ) ⟨freeze_presentationEquiv (· = ℓ) e₂⟩
  have e₄ := ((freeze_presentationEquiv (· = ρ.map ℓ) e₁).symm.trans e).trans e₃
  rw [freeze_oneRay (L := (· = ρ.map ℓ)) rfl, freeze_oneRay (L := (· = ℓ)) rfl,
    SiteRelocation.relocate, RawConstellation.mapRays_ofList] at e₄
  obtain ⟨k', p', π, hr⟩ := exists_ray_of_equivalent ⟨e₄⟩ (k := 0) (p := 0)
    (x := unaryApp (ρ.map ℓ).colour X) rfl
  obtain ⟨q, hq⟩ := rayRef_singleton hr
  exact h (unaryApp_site_inj (hq.trans (ρ.ray_plain (plainTerm_unaryApp plainTerm_X)))).1

end OneRay

/-! ## Two members, at one address and through a wiring -/

section Members

/-- **The frozen cut of `∅` against an axiom's vehicle**, at the address `w` of `Xᵢ^⊥` and `Xᵢ`: the
star `[w(X), −u(X)]`, the axiom's ray at `w` frozen. -/
theorem frozenCut_wire (i : Nat) {w u : SequentVertex} (hwu : w ≠ u) :
    (frozenCut hMGU (formulaSites (.negAtom i) w) (emptyConstellation signature)
        (wire w u)).PresentationEquivalent
      (freeze (formulaSites (.negAtom i) w)
        (ofPairs [((true, .address w), (false, .address u))])) := by
  rw [wire_eq_ofPairs]
  obtain ⟨e₁⟩ := frozenContraction_congr hMGU (L := formulaSites (.negAtom i) w)
    ⟨RawConstellation.disjointUnion_empty_left
      (ofPairs [((true, .address w), (false, .address u))])⟩
  obtain ⟨e₂⟩ := frozenContraction_ofPairs_of_linkless hMGU
    (l := [((true, .address w), (false, .address u))])
    (by simp [Linkless, pairEnds, siteOpposite, hwu, Ne.symm hwu]) (formulaSites (.negAtom i) w)
  exact ⟨e₁.trans e₂⟩

/-- **The frozen cut of two members depends on the address**, up to presentation alone. `∅` is a
member of `⊢ Xᵢ^⊥` at `w` and at `w'`, the axiom's vehicle one of `⊢ Xᵢ, Xᵢ^⊥` with `Xᵢ` at `w` and
at `w'`, and the two frozen cuts, `[w(X), −u(X)]` and `[w'(X), −u(X)]`, are not equivalent
presentations. -/
theorem cut_address_dependent (i : Nat) {w w' u : SequentVertex} (hwu : w ≠ u) (hwu' : w' ≠ u)
    (hne : w ≠ w') :
    (placed [(.negAtom i, w)] (emptyConstellation signature) ∧
        placed [(Formula.dual (.negAtom i), w), (.negAtom i, u)] (wire w u)) ∧
      (placed [(.negAtom i, w')] (emptyConstellation signature) ∧
        placed [(Formula.dual (.negAtom i), w'), (.negAtom i, u)] (wire w' u)) ∧
      ¬ (frozenCut hMGU (formulaSites (.negAtom i) w) (emptyConstellation signature)
          (wire w u)).PresentationEquivalent
        (frozenCut hMGU (formulaSites (.negAtom i) w') (emptyConstellation signature)
          (wire w' u)) := by
  refine ⟨⟨empty_placed_negAtom i w, wire_placed i hwu⟩,
    ⟨empty_placed_negAtom i w', wire_placed i hwu'⟩, fun ⟨h⟩ => ?_⟩
  obtain ⟨e₁⟩ := frozenCut_wire hMGU i hwu
  obtain ⟨e₂⟩ := frozenCut_wire hMGU i hwu'
  have hp : HasPlainSiteRay (freeze (formulaSites (.negAtom i) w)
      (ofPairs [((true, .address w), (false, .address u))])) (.address w) :=
    hasPlainSiteRay_freeze_ofPairs_iff.mpr ⟨⟨true, by simp [pairEnds]⟩, rfl⟩
  obtain ⟨-, hL⟩ := hasPlainSiteRay_freeze_ofPairs_iff.mp
    (hp.of_equivalent ⟨e₁.symm.trans (h.trans e₂)⟩)
  exact hne (StableSite.address.inj hL)

/-- **So the frozen cut of two members does not commute with relocation up to presentation alone**:
with a relocation that moves `w` onto another address `w'` and keeps the context's `u`. -/
theorem not_cut_relocate (i : Nat) {w w' u : SequentVertex} (hwu : w ≠ u) (hwu' : w' ≠ u)
    (hne : w ≠ w') {ρ : SiteRelocation} (hw : ρ.MovesBelow w w') (hu : ρ.MovesBelow u u) :
    placed [(.negAtom i, w)] (emptyConstellation signature) ∧
      placed [(Formula.dual (.negAtom i), w), (.negAtom i, u)] (wire w u) ∧
      ¬ (frozenCut hMGU (formulaSites (.negAtom i) w') (ρ.relocate (emptyConstellation signature))
          (ρ.relocate (wire w u))).PresentationEquivalent
        (ρ.relocate (frozenCut hMGU (formulaSites (.negAtom i) w) (emptyConstellation signature)
          (wire w u))) := by
  obtain ⟨⟨h₁, h₂⟩, -, hnot⟩ := cut_address_dependent hMGU i hwu hwu' hne
  refine ⟨h₁, h₂, ?_⟩
  have hloc := located_frozenCut_members hMGU (A := .negAtom i) (Γ := []) (Δ := [(.negAtom i, u)])
    h₁ h₂
  have hwire : ρ.relocate (wire w u) = wire w' u := by
    rw [wire_eq_ofPairs, wire_eq_ofPairs, relocate_ofPairs]
    show ofPairs [((true, ρ.map (.address w)), (false, ρ.map (.address u)))] = _
    rw [hw.root, hu.root]
  rw [(MovesPlacement.cons (Formula.negAtom i) hu .nil).relocate_self hloc, hwire]
  exact fun ⟨h⟩ => hnot ⟨h.symm⟩

/-- **The wired cut of `∅` against an axiom's vehicle**, through the wire of `Xᵢ^⊥` from `w` to `v`:
a list of wires frozen at `w` and `v`, whose signed sites are the free ends of `[+w, −v]` and
`[+v, −u]`, those of `[w(X), −u(X)]`. -/
theorem wiredCut_wire (i : Nat) {w v u : SequentVertex} (hwv : w ≠ v) (hwu : w ≠ u)
    (hvu : v ≠ u) :
    ∃ E, (pairEnds E).Perm (freeEnds [((true, .address w), (false, .address v)),
        ((true, .address v), (false, .address u))]) ∧
      (wiredCut hMGU (.negAtom i) w v (emptyConstellation signature)
        (wire v u)).PresentationEquivalent
        (freeze (sitesUnion (formulaSites (.negAtom i) w) (formulaSites (.negAtom i) v))
          (ofPairs E)) := by
  have hnd : (pairEnds (twoStar (true, .address w) (false, .address v)
      (false, .address u))).Nodup := by
    simp [twoStar, pairEnds, siteOpposite, hwv, hwu, hvu]
  have hwz : (true, StableSite.address w).2 ≠ (false, StableSite.address u).2 := fun h =>
    hwu (StableSite.address.inj h)
  rw [wire_eq_ofPairs, show emptyConstellation signature = ofPairs [] from rfl]
  exact exists_twoCuts_ofPairs hMGU (l₁ := []) (l₂ := [((true, .address w), (false, .address v))])
    hnd (dependencyAcyclic_of_contract hnd (dependencyAcyclic_of_linkless (by
      simp [Linkless, pairEnds, siteOpposite, hwu, Ne.symm hwu])))
    (by simp [pairEnds]) (by simp [pairEnds, formulaSites, addressSite, Ne.symm hwv, Ne.symm hwu])
    fun y hy hy' => .inr (twoStar_link hnd hwz hy hy')

/-- **The wired cut of two members depends on the interface addresses**, up to presentation alone:
with the same members, `[w(X), −u(X)]` and `[w'(X), −u(X)]`, whatever the second addresses. -/
theorem wiredCut_address_dependent (i : Nat) {w v w' v' u : SequentVertex} (hwv : w ≠ v)
    (hwu : w ≠ u) (hvu : v ≠ u) (hwv' : w' ≠ v') (hwu' : w' ≠ u) (hvu' : v' ≠ u) (hne : w ≠ w') :
    (placed [(.negAtom i, w)] (emptyConstellation signature) ∧
        placed [(Formula.dual (.negAtom i), v), (.negAtom i, u)] (wire v u)) ∧
      (placed [(.negAtom i, w')] (emptyConstellation signature) ∧
        placed [(Formula.dual (.negAtom i), v'), (.negAtom i, u)] (wire v' u)) ∧
      ¬ (wiredCut hMGU (.negAtom i) w v (emptyConstellation signature)
          (wire v u)).PresentationEquivalent
        (wiredCut hMGU (.negAtom i) w' v' (emptyConstellation signature) (wire v' u)) := by
  refine ⟨⟨empty_placed_negAtom i w, wire_placed i hvu⟩,
    ⟨empty_placed_negAtom i w', wire_placed i hvu'⟩, fun ⟨h⟩ => ?_⟩
  obtain ⟨E, hp, ⟨e⟩⟩ := wiredCut_wire hMGU i hwv hwu hvu
  obtain ⟨E', hp', ⟨e'⟩⟩ := wiredCut_wire hMGU i hwv' hwu' hvu'
  have hfree : (true, StableSite.address w) ∈ pairEnds E :=
    hp.mem_iff.mpr (mem_freeEnds.mpr ⟨by simp [pairEnds], by
      simp [pairEnds, siteOpposite, hwv, hwu]⟩)
  obtain ⟨⟨c, hc⟩, -⟩ := hasPlainSiteRay_freeze_ofPairs_iff.mp
    ((hasPlainSiteRay_freeze_ofPairs_iff.mpr ⟨⟨true, hfree⟩, .inl rfl⟩).of_equivalent
      ⟨e.symm.trans (h.trans e')⟩)
  obtain ⟨hm, hn⟩ := mem_freeEnds.mp (hp'.mem_iff.mp hc)
  simp only [pairEnds, List.mem_cons, Prod.mk.injEq, StableSite.address.injEq, List.not_mem_nil,
    or_false] at hm
  rcases hm with ⟨-, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl⟩
  · exact hne rfl
  · exact hn (by simp [pairEnds, siteOpposite])
  · exact hn (by simp [pairEnds, siteOpposite])
  · exact hwu rfl

end Members

/-! ## Two-formula members -/

section Morphisms

/-- **For two-formula members too, the choice of the interface addresses is visible up to
presentation alone.** For `B = Xᵢ^⊥ ⊗ Xⱼ`, the wire from the leaf `Xⱼ` of `B` to `Xⱼ^⊥`, at `0`, is
a morphism `Xⱼ → B` with `B` at `1`, and at `4`; the wiring of `B` is a morphism `B → B` from `2`,
and from `5`, to `3`. The two composites keep the wiring's ray at the leaf `Xᵢ^⊥` that the morphism
misses, frozen into a plain ray with the symbol of that leaf, at `1` in the one and at `4` in the
other; so they are not equivalent presentations, though they are equal as morphisms
(`comp_independent_of_addresses`). -/
theorem comp_address_dependent (i j : Nat) :
    IsMorphism (.atom j) (.tensor (.negAtom i) (.atom j)) (0, []) (1, [])
        (wire (child (1, []) .right) (0, [])) ∧
      IsMorphism (.tensor (.negAtom i) (.atom j)) (.tensor (.negAtom i) (.atom j)) (2, []) (3, [])
        (wiring (.tensor (.negAtom i) (.atom j)) (2, []) (3, [])) ∧
      IsMorphism (.atom j) (.tensor (.negAtom i) (.atom j)) (0, []) (4, [])
        (wire (child (4, []) .right) (0, [])) ∧
      IsMorphism (.tensor (.negAtom i) (.atom j)) (.tensor (.negAtom i) (.atom j)) (5, []) (3, [])
        (wiring (.tensor (.negAtom i) (.atom j)) (5, []) (3, [])) ∧
      ¬ (wiredCut hMGU (.tensor (.negAtom i) (.atom j)) (1, []) (2, [])
          (wire (child (1, []) .right) (0, []))
          (wiring (.tensor (.negAtom i) (.atom j)) (2, []) (3, []))).PresentationEquivalent
        (wiredCut hMGU (.tensor (.negAtom i) (.atom j)) (4, []) (5, [])
          (wire (child (4, []) .right) (0, []))
          (wiring (.tensor (.negAtom i) (.atom j)) (5, []) (3, []))) := by
  have hap : PlacedApart [((Formula.atom j).dual, ((0 : Nat), ([] : List Branch))),
      (.tensor (.negAtom i) (.atom j), (1, [])),
      ((Formula.tensor (.negAtom i) (.atom j)).dual, (2, [])),
      (.tensor (.negAtom i) (.atom j), (3, [])), (.tensor (.negAtom i) (.atom j), (4, [])),
      ((Formula.tensor (.negAtom i) (.atom j)).dual, (5, []))] :=
    rootPlacement_apart [_, _, _, _, _, _] 0
  have hap₀ : PlacedApart [((Formula.atom j).dual, ((0 : Nat), ([] : List Branch))),
      (.tensor (.negAtom i) (.atom j), (1, [])),
      ((Formula.tensor (.negAtom i) (.atom j)).dual, (2, [])),
      (.tensor (.negAtom i) (.atom j), (3, []))] := placedApart_of_addresses hap
  have hap₁ : PlacedApart [((Formula.atom j).dual, ((0 : Nat), ([] : List Branch))),
      (.tensor (.negAtom i) (.atom j), (4, [])),
      ((Formula.tensor (.negAtom i) (.atom j)).dual, (5, [])),
      (.tensor (.negAtom i) (.atom j), (3, []))] := placedApart_of_addresses hap
  refine ⟨missingWire_isMorphism hMGU i j (placedApart_of_addresses hap₀),
    ⟨placedApart_of_addresses hap₀, placed_wiring (Γ := []) (placedApart_of_addresses hap₀)⟩,
    missingWire_isMorphism hMGU i j (placedApart_of_addresses hap₁),
    ⟨placedApart_of_addresses hap₁, placed_wiring (Γ := []) (placedApart_of_addresses hap₁)⟩,
    fun ⟨h⟩ => ?_⟩
  obtain ⟨E, hp, ⟨e⟩⟩ := exists_missingWire_comp hMGU (a := (0, [])) (b := (1, [])) i j hap₀
    (by simp only [cutWirePairs]; decide)
  obtain ⟨E', -, ⟨e'⟩⟩ := exists_missingWire_comp hMGU (a := (0, [])) (b := (4, [])) i j hap₁
    (by simp only [cutWirePairs]; decide)
  have hfree : (true, StableSite.address (1, [.left])) ∈ pairEnds E := by
    refine hp.mem_iff.mpr ?_
    simp only [cutWirePairs]
    decide
  obtain ⟨-, hL⟩ := hasPlainSiteRay_freeze_ofPairs_iff.mp
    ((hasPlainSiteRay_freeze_ofPairs_iff.mpr ⟨⟨true, hfree⟩, .inl (.inl rfl)⟩).of_equivalent
      ⟨e.symm.trans (h.trans e')⟩)
  simp [sitesUnion, formulaSites, addressSite, child] at hL

end Morphisms

end TranscendentalSyntax.MLL.LocalisedStellar
