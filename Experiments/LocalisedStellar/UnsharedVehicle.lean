import Experiments.LocalisedStellar.DefinableArrows

/-!
# The localised stellar model: the axiom star with its variable unshared or a payload closed

`unshared u v` is the axiom star with its variable unshared, `[+u(X), −v(Y)]`: two site rays whose
payloads are two different variables (`unshared_eq_ofList`). Over `⊢ Xᵢ, Xᵢ^⊥`, with `Xᵢ` at `u`
and `Xᵢ^⊥` at `v`:
- it is a member, at distinct addresses and for all atoms `i` and `j` (`unshared_mem`): by the
  gluing theorem of `LocalisedStellar.Atoms`, as the two payloads share no variable, the two links
  are solved separately;
- it is an admissible arrow, at apart addresses (`unshared_isAdmissibleArrow`, through
  `admissibleAt_atom_of` and `admissibleAt_negAtom_of`, two readings of `admissibleAt_iff_leafSign`
  for literals, and `hasSiteRay_ofList_listStar`);
- it is not wire-shaped, as its two payloads are different variables (`unshared_not_wireShaped`),
  so it is not a definable arrow over any placement (`unshared_not_definable`).
So the padded vehicle of `LocalisedStellar.PaddedVehicle` is not the only admissible member that is
not definable, and this one has no plain ray to erase.

The star `[+u(X), −v(j·r)]` of `LocalisedStellar.IdentityCriterion` (`closedTwoRay`), a member of
`⊢ Xᵢ, Xⱼ^⊥` whose second payload is closed, is another:
- it is an admissible arrow over `⊢ Xᵢ, Xᵢ^⊥`, at apart addresses (`closedTwoRay_isAdmissibleArrow`,
  in the same way, through `closedTwoRay_eq_ofList`);
- it is not wire-shaped, as a payload is not a variable (`closedTwoRay_not_wireShaped`), so it is
  not a definable arrow over any placement (`closedTwoRay_not_definable`).

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**What it does not say.** That some orthogonality separates these two from the definable vehicles
is not proved in this module. The sign test of `LocalisedStellar.SignTest` does: at `⊢ Xᵢ, Xᵢ^⊥`,
which meets its zero-defect condition, an admissible arrow is orthogonal to the sign test exactly
when its erasure is definable (`signTest_iff_erasePlain_definable`), and neither star has a plain
ray to erase, so by that theorem neither passes it. And the biorthogonal of the definable arrows is
the definable arrows up to erasure (`definable_biorthogonal`,
`LocalisedStellar.DefinabilityBehaviour`). No `hMGU` is used.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.Interpretation` and `LocalisedStellar.Atoms` (membership and the gluing
theorem), `LocalisedStellar.Admissibility`, `LocalisedStellar.DefinableArrows` and
`LocalisedStellar.IdentityCriterion` (the closed star and its membership), through their
theorems.

**Changes from the research proofs.** The statements of `unshared`, `unshared_mem`,
`unshared_eq_ofList`, `unshared_isAdmissibleArrow`, `unshared_not_wireShaped` and
`unshared_not_definable` of the probe `Probe/PolycategoryUnsharedVehicle.lean`, with
`hasSiteRay_ofList_listStar`, `admissibleAt_atom_of` and `admissibleAt_negAtom_of` of
`Probe/ResidualProjection.lean` and `ne_of_placedApart` of `Probe/ResidualStarDeletion.lean`, of
branch `research/c3-v0-profiles` at 2a1c06f, unchanged. The same files are at
`research/c3-v0-multiplicative` 97f7640, and the last two at `research/c3-v0-formula-associativity`
e950331. Not ported: `unshared_plainSite_not_definable`, `erasePlain_unshared` and
`unshared_not_sameErased_wire`, which no promoted result uses.

The closed star is here since layer 13c of #58's promotion: `closedTwoRay_not_wireShaped` and
`closedTwoRay_not_definable` of the same probe, at 2a1c06f and 97f7640, unchanged, and
`closedTwoRay_isAdmissibleArrow`, re-proved directly, as `unshared_isAdmissibleArrow` is, with the
new `closedTwoRay_eq_ofList`. Its statement drops the probe's `hMGU`, which only the probe's proof
used: there it is the first conjunct of a comparison up to `~P`, which executes and stays research.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## One-star constellations and atoms -/

section OneStar

/-- **The site rays of a one-star constellation** are the site rays of its list. -/
theorem hasSiteRay_ofList_listStar {l : List (Term signature)} {s : Bool} {ℓ : StableSite} :
    HasSiteRay (RawConstellation.ofList [listStar l]) s ℓ ↔ ∃ t, siteRay s ℓ t ∈ l := by
  constructor
  · rintro ⟨k, p, t, h⟩
    rw [rayRef_ofList_listStar] at h
    split at h
    · exact ⟨t, List.mem_of_getElem? h⟩
    · cases h
  · rintro ⟨t, ht⟩
    obtain ⟨p, hp⟩ := List.getElem?_of_mem ht
    exact ⟨0, p, t, by rw [rayRef_ofList_listStar, ite_eq_left rfl]; exact hp⟩

/-- **An entry with one positive atom**: the admissibility of a member, from its site rays. -/
theorem admissibleAt_atom_of {i : Nat} {w : SequentVertex} {Φ : RawConstellation signature}
    (h : ∀ s, HasSiteRay Φ s (.address w) ↔ s = true) : AdmissibleAt (.atom i) w Φ :=
  admissibleAt_iff_leafSign.mpr fun ℓ hℓ s => by
    have hℓ' : ℓ = .address w := hℓ
    subst hℓ'
    exact h s

/-- **And with one negative atom.** -/
theorem admissibleAt_negAtom_of {j : Nat} {w : SequentVertex} {Φ : RawConstellation signature}
    (h : ∀ s, HasSiteRay Φ s (.address w) ↔ s = false) : AdmissibleAt (.negAtom j) w Φ :=
  admissibleAt_iff_leafSign.mpr fun ℓ hℓ s => by
    have hℓ' : ℓ = .address w := hℓ
    subst hℓ'
    have hσ : leafSign (.negAtom j) w (.address w) = false := by
      have := leafSign_route (Formula.negAtom j) w (π := []) (by simp [Formula.leafRoutes])
      simpa [isNegativeRoute] using this
    rw [hσ]
    exact h s

variable {u v : SequentVertex}

/-- **Apart addresses are distinct.** -/
theorem ne_of_placedApart {C D : Formula} (hap : PlacedApart [(C, u), (D, v)]) : u ≠ v :=
  fun e => hap.head (D, v) List.mem_cons_self _ (below_self u) (by rw [e]; exact below_self v)

end OneStar

/-! ## The axiom star with its variable unshared -/

section Unshared

variable {u v : SequentVertex} {i j : Nat}

/-- **The axiom star with its variable unshared**, `[+u(X), −v(Y)]`. -/
abbrev unshared (u v : SequentVertex) : RawConstellation signature :=
  twoRay true (.address u) X false (.address v) (.var 1)

/-- **It is a member of `⊢ Xᵢ, Xⱼ^⊥`**, for all `i` and `j`: by the gluing theorem, as the two
payloads share no variable. -/
theorem unshared_mem (huv : u ≠ v) (i j : Nat) :
    placed [(.atom i, u), (.negAtom j, v)] (unshared u v) := by
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  have hN : (unshared u v).SupportBelow 1 := fun n hn => by
    have := RawConstellation.ofList_isSome_iff.mp hn
    simp at this
    omega
  refine ⟨⟨RawConstellation.linearConstellations_of_noLink (fun a b x y hx hy => ?_) hN,
    fun k p x hx => ?_⟩, ?_⟩
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hx <;>
      obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hy
    all_goals
      exact twoRay_not_dual (c₁ := true) (c₂ := false) hne plainTerm_X (PlainTerm.var 1)
        (by first | exact .inl rfl | exact .inr rfl) (by first | exact .inl rfl | exact .inr rfl)
  · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := twoRay_rayRef hx
    · exact .inl ⟨_, _, _, placedSites_of_sitesUnion (j := j) _ (.inl rfl), plainTerm_X, rfl⟩
    · exact .inl ⟨_, _, _, placedSites_of_sitesUnion (i := i) _ (.inr rfl), PlainTerm.var 1, rfl⟩
  · rintro _ ⟨a, _, ha, ⟨b, _, hb, rfl, rfl⟩, rfl⟩
    obtain ⟨t, ra, hA, -⟩ := test_side ha
    obtain ⟨s, rb, hB, hBne, -⟩ := member_side_neg_neg hb
    have hg := gluing_universe_singleClass (c₁ := true) (c₂ := false) (w₁ := X)
      (w₂ := .var 1) (α := Term.var) (μ := fun x => if x = 0 then t else s) (β := Term.var) hA hB
      hBne hne plainTerm_X (PlainTerm.var 1) ha.1.1.1.choose_spec hb.1.1.1.choose_spec
      ⟨by rw [Term.subst_var]; rfl, by rw [Term.subst_var]; rfl⟩
    exact (show Orthogonal (fun ℓ => ℓ = .address u ∨ ℓ = .address v) a
      ((unshared u v).disjointUnion b) from hg).of_equiv
        (axiomEquiv a b (unshared u v)).symm placedSites_of_sitesUnion

/-- **The unshared star, as a list star.** -/
theorem unshared_eq_ofList (u v : SequentVertex) :
    unshared u v = RawConstellation.ofList [listStar [siteRay true (.address u) X,
      siteRay false (.address v) (.var 1)]] := by
  rw [listStar_pair]

/-- **It is an admissible arrow over the placement of `Xᵢ` and `Xᵢ^⊥`.** -/
theorem unshared_isAdmissibleArrow
    (hΘ : PlacedApart [(Formula.atom i, u), (Formula.negAtom i, v)]) :
    IsAdmissibleArrow [(.atom i, u), (.negAtom i, v)] (unshared u v) := by
  have huv : u ≠ v := ne_of_placedApart hΘ
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  refine ⟨⟨hΘ, unshared_mem huv i i⟩, fun c hc => ?_⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · refine admissibleAt_atom_of fun s => ?_
    rw [unshared_eq_ofList, hasSiteRay_ofList_listStar]
    constructor
    · rintro ⟨t, ht⟩
      rcases List.mem_cons.mp ht with ht | ht
      · exact (siteRay_inj ht).1
      · rw [List.mem_singleton] at ht
        exact absurd (siteRay_inj ht).2.1 hne
    · rintro rfl
      exact ⟨X, List.mem_cons_self⟩
  · rw [List.mem_singleton.mp hc]
    refine admissibleAt_negAtom_of fun s => ?_
    rw [unshared_eq_ofList, hasSiteRay_ofList_listStar]
    constructor
    · rintro ⟨t, ht⟩
      rcases List.mem_cons.mp ht with ht | ht
      · exact absurd (siteRay_inj ht).2.1.symm hne
      · rw [List.mem_singleton] at ht
        exact (siteRay_inj ht).1
    · rintro rfl
      exact ⟨.var 1, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩

/-- **It is not wire-shaped**: its two payloads are two different variables. -/
theorem unshared_not_wireShaped : ¬ WireShaped (unshared u v) := by
  intro h
  obtain ⟨b, ℓ, ℓ', x, hs⟩ := h 0 _ rfl
  have hl : siteRay true (.address u) X = siteRay b ℓ (.var x) ∧
      siteRay false (.address v) (.var 1) = siteRay (!b) ℓ' (.var x) := by
    have := congrArg (fun s : RawStar signature => List.ofFn s.2) hs
    simpa [binaryStar, List.ofFn_succ] using this
  obtain ⟨-, -, e₀⟩ := siteRay_inj hl.1
  obtain ⟨-, -, e₁⟩ := siteRay_inj hl.2
  have h₀ : x = 0 := by injection e₀ with h; exact h.symm
  have h₁ : x = 1 := by injection e₁ with h; exact h.symm
  omega

/-- **So it is not a definable arrow.** -/
theorem unshared_not_definable {Θ : Placement} : ¬ IsDefinableArrow Θ (unshared u v) :=
  fun h => unshared_not_wireShaped h.wires

end Unshared

/-! ## The closed two-ray star -/

section Closed

variable {u v : SequentVertex} {i : Nat}

/-- **The star `[+u(X), −v(j·r)]`, as a list star.** -/
theorem closedTwoRay_eq_ofList (u v : SequentVertex) (j : Nat) :
    closedTwoRay u v j = RawConstellation.ofList [listStar [siteRay true (.address u) X,
      siteRay false (.address v) (closedPayload j)]] := by
  rw [listStar_pair]

/-- **It is an admissible arrow over `Xᵢ` and `Xᵢ^⊥`**, at apart addresses: at each entry it has
the ray of the members' sign and no other (`admissibleAt_atom_of`, `admissibleAt_negAtom_of`). No
`hMGU`, which the research statement took only for its proof. -/
theorem closedTwoRay_isAdmissibleArrow
    (hΘ : PlacedApart [(Formula.atom i, u), (Formula.negAtom i, v)]) :
    IsAdmissibleArrow [(.atom i, u), (.negAtom i, v)] (closedTwoRay u v i) := by
  have huv : u ≠ v := ne_of_placedApart hΘ
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  refine ⟨⟨hΘ, closedTwoRay_mem huv i i⟩, fun c hc => ?_⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · refine admissibleAt_atom_of fun s => ?_
    rw [closedTwoRay_eq_ofList, hasSiteRay_ofList_listStar]
    constructor
    · rintro ⟨t, ht⟩
      rcases List.mem_cons.mp ht with ht | ht
      · exact (siteRay_inj ht).1
      · rw [List.mem_singleton] at ht
        exact absurd (siteRay_inj ht).2.1 hne
    · rintro rfl
      exact ⟨X, List.mem_cons_self⟩
  · rw [List.mem_singleton.mp hc]
    refine admissibleAt_negAtom_of fun s => ?_
    rw [closedTwoRay_eq_ofList, hasSiteRay_ofList_listStar]
    constructor
    · rintro ⟨t, ht⟩
      rcases List.mem_cons.mp ht with ht | ht
      · exact absurd (siteRay_inj ht).2.1.symm hne
      · rw [List.mem_singleton] at ht
        exact (siteRay_inj ht).1
    · rintro rfl
      exact ⟨closedPayload i, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩

/-- **It is not wire-shaped**: a payload is not a variable. -/
theorem closedTwoRay_not_wireShaped : ¬ WireShaped (closedTwoRay u v i) := by
  intro h
  obtain ⟨b, ℓ, ℓ', x, hs⟩ := h 0 _ rfl
  have hl : siteRay true (.address u) X = siteRay b ℓ (.var x) ∧
      siteRay false (.address v) (closedPayload i) = siteRay (!b) ℓ' (.var x) := by
    have := congrArg (fun s : RawStar signature => List.ofFn s.2) hs
    simpa [binaryStar, List.ofFn_succ] using this
  obtain ⟨-, -, e₁⟩ := siteRay_inj hl.2
  cases e₁

/-- **So it is not a definable arrow.** -/
theorem closedTwoRay_not_definable {Θ : Placement} :
    ¬ IsDefinableArrow Θ (closedTwoRay u v i) :=
  fun h => closedTwoRay_not_wireShaped h.wires

end Closed

end TranscendentalSyntax.MLL.LocalisedStellar
