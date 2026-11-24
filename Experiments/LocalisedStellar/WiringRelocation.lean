import Experiments.LocalisedStellar.Admissibility

/-!
# The localised stellar model: the wiring relocates an admissible member

Cutting a member with the wiring of a cut formula relocates the member, when it is admissible at
that formula, in the localised stellar model ((V0) in #58, C3), under the library's assumption on
unification (`hMGU`). Like the rest of the model, this is an experimental alternative in the
blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction in the
main library.

**What it defines and proves.**
- *The wiring, leaf route by leaf route* (`wirePairAt`, `cutWirePairs_eq_map`, `rayRef_wiring`): the
  star of the wiring numbered by a leaf route of `B` has its first ray at the leaf below the first
  address, its second at the leaf below the second, both with the payload `X`, of opposite signs.
- *The rays of a member at the leaves of `B`* (`Attached`, `exists_attached`): a member of a
  placement that is admissible at `B` has exactly one active ray at each leaf of `B`, the designated
  one. The links of `Φ ⊎ wiring` at the sites of `B` join the first ray of each wire to that ray of
  `Φ`, and there are no others (`Attached.linked`); the classes of the contraction are the stars of
  `Φ`, each with the wires of the leaves that it holds (`Attached.owner`, `Attached.reach_owner`),
  and each contracts to its star, relocated (`Attached.star_variant`).
- *Cutting with the wiring relocates*, up to presentation, and nothing is frozen:
  ```lean
  theorem frozenCut_wiring_equivalent
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      {B : Formula} {w w' : SequentVertex} {Φ : RawConstellation signature}
      {ρ : SiteRelocation} {Γ : Placement} (hap : PlacedApart ((B, w) :: (B, w') :: Γ))
      (hΦ : placed ((B, w) :: Γ) Φ) (hB : AdmissibleAt B w Φ)
      (hρ : MovesPlacement ρ ((B, w) :: Γ) ((B, w') :: Γ)) :
      (frozenCut hMGU (formulaSites B w) Φ (wiring B w w')).PresentationEquivalent
        (ρ.relocate Φ)
  ```
- *Two wirings in a row are one*, up to presentation (`wiring_wiring_equivalent`, the wiring being
  admissible at its second end, `admissibleAt_wiring`), so cutting any member with two wirings in a
  row is cutting it with one (`frozenCut_wiring_wiring`), with no admissibility asked of it.

**What it does not say.** The member must be admissible at the cut formula: otherwise the cut with
the wiring keeps, frozen, what its leaves miss, and is not a relocation
(`identity_law_fails_morphism`, `LocalisedStellar.IdentityFailures`). Nothing is asked of the rest
of the placement. Freezing is the model's operation, not ES2022's. The closest precedent is Girard's
explicit forms (Transcendental syntax I, revised 2016, §2.4), which replace residual colours by
uncoloured duplicates: there for the residues of all correct diagrams, with one duplicate for each
colour, here only for what the saturated classes leave, with the site kept and the sign dropped.
With them Girard states the Church–Rosser property for several cuts and anticipates the
compositionality of cut (§4.2). The model realises that programme locally: it is neither the
explicit-form construction nor ES2022's semantics, and it is not a proof of the result that Eng and
Seiller state and omit (a ∗-autonomous category of conducts and vehicles, ES2020, p. 17).

**The proof** (#58 issuecomment-7134282713). Two members at a cut are a solvable forest
(`cut_solvableForest`, `LocalisedStellar.ExternalCoverage`), so the contraction is that of the
forest's classes (`LocalisedStellar.ForestContraction`). The explicit solution, the identity on `Φ`
and on each wire the payload of the ray that it is attached to (`Attached.solution`), solves the
links, so it factors through the principal one (`exists_factor_principalSubst`), which gives a
substitution back; the free rays of a class are its star's rays, relocated, so the two are variants
(`rawStar_variant_of_mutual_instances`). The result has no active ray at the sites of `B` at the
first address, so freezing changes nothing (`freeze_eq_self`). Two wirings in a row: the first is
admissible at its second end, so cutting it with the second relocates it.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`, and the contraction of solvable
  forests.
- Item 2 [H4]: located rays and their links.
- Items 4–9 [H1–H4]: the membership of placements, through the one-class tree of a cut.
- Item 10: the polarised cut wiring and the canonical identity.
Item 3 (the selection) is the colours of the sites of the cut formula.

**Changes from the research proofs.** The statements are the probes', with `MovesPlacement` for the
probe's `Moves`. `frozenCut_wiring_equivalent` puts `hMGU` first, where the probe puts it after the
formula, the addresses, the member and the relocation. The probe's `ofFamily_occurrences` (an
equality) gives way to the main library's `RawConstellation.ofFamilyStarAt` (a presentation), its
`map_eq_of_moves_self` to `MovesPlacement.map_eq`, and its `AdmissibleAt.rays_unique` to
`placed_memberSign_unique`; `isNegativeRoute` is its `litNeg`.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** What this gives: the unit laws on the admissible entries and the middle insertion
(`LocalisedStellar.UnitLaws`). Statements of the research probes `Probe/IdentityAdmissible.lean`
(the wiring and its cut), `Probe/CanonicalRetraction.lean` (two wirings) and
`Probe/CutWiringMembership.lean` (`wirePairAt`, `cutWirePairs_eq_map`), of branch
`research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The wires along the leaf routes -/

section Routes

/-- **The wire at a leaf route of `A`**, by the sign of its literal. -/
def wirePairAt (A : Formula) (w w' : SequentVertex) (π : List Branch) : SignedSite × SignedSite :=
  if isNegativeRoute A π = true then
    ((true, .address (w.1, w.2 ++ π)), (false, .address (w'.1, w'.2 ++ π)))
  else ((false, .address (w.1, w.2 ++ π)), (true, .address (w'.1, w'.2 ++ π)))

/-- **The cut wires, along the leaf routes.** -/
theorem cutWirePairs_eq_map : ∀ (A : Formula) (w w' : SequentVertex),
    A.leafRoutes.map (wirePairAt A w w') = cutWirePairs A w w'
  | .atom _, w, w' => by
      simp [Formula.leafRoutes, wirePairAt, isNegativeRoute, cutWirePairs]
  | .negAtom _, w, w' => by
      simp [Formula.leafRoutes, wirePairAt, isNegativeRoute, cutWirePairs]
  | .tensor a b, w, w' => by
      have ha := cutWirePairs_eq_map a (child w .left) (child w' .left)
      have hb := cutWirePairs_eq_map b (child w .right) (child w' .right)
      simp only [Formula.leafRoutes, List.map_append, List.map_map, cutWirePairs]
      rw [← ha, ← hb]
      congr 1
      · refine List.map_congr_left fun π _ => ?_
        simp only [Function.comp, wirePairAt, isNegativeRoute, child, List.append_assoc,
          List.cons_append, List.nil_append]
        rfl
      · refine List.map_congr_left fun π _ => ?_
        simp only [Function.comp, wirePairAt, isNegativeRoute, child, List.append_assoc,
          List.cons_append, List.nil_append]
        rfl
  | .par a b, w, w' => by
      have ha := cutWirePairs_eq_map a (child w .left) (child w' .left)
      have hb := cutWirePairs_eq_map b (child w .right) (child w' .right)
      simp only [Formula.leafRoutes, List.map_append, List.map_map, cutWirePairs]
      rw [← ha, ← hb]
      congr 1
      · refine List.map_congr_left fun π _ => ?_
        simp only [Function.comp, wirePairAt, isNegativeRoute, child, List.append_assoc,
          List.cons_append, List.nil_append]
        rfl
      · refine List.map_congr_left fun π _ => ?_
        simp only [Function.comp, wirePairAt, isNegativeRoute, child, List.append_assoc,
          List.cons_append, List.nil_append]
        rfl

end Routes

/-! ## The rays of a wiring -/

section Rays

/-- **The rays of the cut wiring** between `A^⊥` at `w` and `A` at `w'`: the star numbered by a leaf
route of `A` has its first ray at the leaf below `w`, and its second one at the leaf below `w'`,
both with the payload `X`, of opposite signs. -/
theorem rayRef_wiring {A : Formula} {w w' : SequentVertex} {q p : Nat} {x : Term signature} :
    (wiring A w w').rayRef q p = some x ↔ ∃ π, A.leafRoutes[q]? = some π ∧
      ((p = 0 ∧ x = siteRay (isNegativeRoute A π) (.address (w.1, w.2 ++ π)) X) ∨
        (p = 1 ∧ x = siteRay (!isNegativeRoute A π) (.address (w'.1, w'.2 ++ π)) X)) := by
  have hpair : ∀ π, (wirePairAt A w w' π).1 = (isNegativeRoute A π, .address (w.1, w.2 ++ π)) ∧
      (wirePairAt A w w' π).2 = (!isNegativeRoute A π, .address (w'.1, w'.2 ++ π)) := fun π => by
    unfold wirePairAt
    cases isNegativeRoute A π <;> simp
  have hends : ∀ π, A.leafRoutes[q]? = some π →
      (pairEnds (A.leafRoutes.map (wirePairAt A w w')))[2 * q]? =
          some (isNegativeRoute A π, .address (w.1, w.2 ++ π)) ∧
        (pairEnds (A.leafRoutes.map (wirePairAt A w w')))[2 * q + 1]? =
          some (!isNegativeRoute A π, .address (w'.1, w'.2 ++ π)) := fun π hπ => by
    have h := getElem?_pairEnds (A.leafRoutes.map (wirePairAt A w w')) q (wirePairAt A w w' π)
      (by rw [List.getElem?_map, hπ]; rfl)
    rwa [(hpair π).1, (hpair π).2] at h
  show (ofPairs (cutWirePairs A w w')).rayRef q p = some x ↔ _
  rw [← cutWirePairs_eq_map, rayRef_ofPairs]
  constructor
  · intro hx
    by_cases hp : p < 2
    · rw [ite_eq_left hp] at hx
      have hq : q < A.leafRoutes.length := by
        obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.mp hx
        have := (List.getElem?_eq_some_iff.mp hy).1
        rw [length_pairEnds, List.length_map] at this
        omega
      have hπ : A.leafRoutes[q]? = some A.leafRoutes[q] := List.getElem?_eq_getElem hq
      refine ⟨_, hπ, ?_⟩
      have hp' : p = 0 ∨ p = 1 := by omega
      rcases hp' with rfl | rfl
      · rw [Nat.add_zero, (hends _ hπ).1] at hx
        exact .inl ⟨rfl, (Option.some.inj hx).symm⟩
      · rw [(hends _ hπ).2] at hx
        exact .inr ⟨rfl, (Option.some.inj hx).symm⟩
    · rw [ite_eq_right hp] at hx
      cases hx
  · rintro ⟨π, hπ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rw [ite_eq_left (by decide), Nat.add_zero, (hends π hπ).1]
      rfl
    · rw [ite_eq_left (by decide), (hends π hπ).2]
      rfl

/-- **A star of the wiring is numbered by a leaf route.** -/
theorem exists_route_of_wiring {A : Formula} {w w' : SequentVertex} {q : Nat}
    (h : (wiring A w w' q).isSome) : ∃ π, A.leafRoutes[q]? = some π := by
  have h' : ((ofPairs (cutWirePairs A w w')) q).isSome := h
  rw [← cutWirePairs_eq_map] at h'
  have hlt := RawConstellation.ofList_isSome_iff.mp h'
  simp only [List.length_map] at hlt
  exact ⟨A.leafRoutes[q], List.getElem?_eq_getElem hlt⟩

/-- **Links of site rays, for the colours of some sites.** -/
theorem dual_siteColours_iff {K : StableSite → Prop} {b b' : Bool} {ℓ ℓ' : StableSite}
    {t t' : Term signature} (ht : PlainTerm t) (ht' : PlainTerm t') :
    Dual (siteColours K) (siteRay b ℓ t) (siteRay b' ℓ' t') ↔
      K ℓ ∧ b = (!b') ∧ ℓ = ℓ' ∧ Unifiable t t' := by
  constructor
  · intro h
    exact ⟨(hasSelectedColour_siteRay_iff ht).mp h.1,
      (dual_siteRay_iff ht ht').mp (Dual.mono (siteColours_le_selectStable K) h)⟩
  · rintro ⟨hK, h⟩
    refine ⟨(hasSelectedColour_siteRay_iff ht).mpr hK,
      (hasSelectedColour_siteRay_iff ht').mpr (h.2.1 ▸ hK), ?_⟩
    exact ((dual_siteRay_iff ht ht').mpr h).2.2

end Rays

/-! ## The rays of a constellation at the leaves of a formula -/

section Attached

variable {B : Formula} {w w' : SequentVertex} {Φ : RawConstellation signature}
  {S : StableSite → Prop}

/-- **The rays of `Φ` at the leaves of `B`**, when there is exactly one at each, and it is the
designated one: for the leaf route numbered `q`, its star, its position and its payload. -/
structure Attached (B : Formula) (w : SequentVertex) (Φ : RawConstellation signature) where
  star : Nat → Nat
  pos : Nat → Nat
  val : Nat → Term signature
  ray : ∀ {q : Nat} {π : List Branch}, B.leafRoutes[q]? = some π →
    Φ.rayRef (star q) (pos q) =
      some (siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) (val q))
  only : ∀ {q : Nat} {π : List Branch} {s : Bool} {k p : Nat} {t : Term signature},
    B.leafRoutes[q]? = some π → Φ.rayRef k p = some (siteRay s (.address (w.1, w.2 ++ π)) t) →
      s = (!isNegativeRoute B π) ∧ k = star q ∧ p = pos q

/-- **A member that is admissible at `B` has these rays.** -/
theorem exists_attached {Θ : Placement} (hΘ : PlacedApart Θ) (hΦ : placed Θ Φ)
    (hc : (B, w) ∈ Θ) (h : AdmissibleAt B w Φ) : Nonempty (Attached B w Φ) := by
  have key : ∀ q : Nat, ∃ r : Nat × Nat × Term signature, ∀ π, B.leafRoutes[q]? = some π →
      Φ.rayRef r.1 r.2.1 =
        some (siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) r.2.2) := by
    intro q
    rcases hq : B.leafRoutes[q]? with _ | π
    · exact ⟨(0, 0, X), fun π hπ => by cases hπ⟩
    · obtain ⟨k, p, t, ht⟩ := (h.complete π (List.mem_of_getElem? hq)).2
      refine ⟨(k, p, t), fun π' hπ' => ?_⟩
      rw [← Option.some.inj hπ']
      exact ht
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice key
  refine ⟨⟨fun q => (r q).1, fun q => (r q).2.1, fun q => (r q).2.2, fun hq => hr _ _ hq, ?_⟩⟩
  intro q π s k p t hq hray
  have hℓ : formulaSites B w (.address (w.1, w.2 ++ π)) :=
    formulaSites_of_route B w (List.mem_of_getElem? hq)
  have hs := (admissibleAt_iff_leafSign.mp h _ hℓ s).mp ⟨k, p, t, hray⟩
  rw [leafSign_route B w (List.mem_of_getElem? hq)] at hs
  subst hs
  have hsign : placedSign Θ (.address (w.1, w.2 ++ π)) = !isNegativeRoute B π := by
    rw [placedSign_eq_leafSign hΘ hc hℓ, leafSign_route B w (List.mem_of_getElem? hq)]
  have hu := placed_memberSign_unique hΘ hΦ (by rw [hsign]; exact hray)
    (by rw [hsign]; exact hr q π hq)
  exact ⟨rfl, congrArg Prod.fst hu, congrArg Prod.snd hu⟩

/-- **The star of `Φ` that owns a star of `Φ ⊎ wiring`**: itself, or the one that its wire is
attached to. -/
def Attached.owner (D : Attached B w Φ) (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else D.star (n / 2)

theorem Attached.owner_even (D : Attached B w Φ) (i : Nat) : D.owner (2 * i) = i := by
  unfold Attached.owner
  rw [ite_eq_left (by omega)]
  omega

theorem Attached.owner_odd (D : Attached B w Φ) (q : Nat) : D.owner (2 * q + 1) = D.star q := by
  unfold Attached.owner
  rw [ite_eq_right (by omega), show (2 * q + 1) / 2 = q by omega]

/-- **A ray of `Φ ⊎ wiring`** is one of `Φ` or one of the wiring. -/
theorem rayRef_union_wiring {a : Nat × Nat} {x : Term signature}
    (h : (Φ.disjointUnion (wiring B w w')).rayRef a.1 a.2 = some x) :
    (∃ i, a.1 = 2 * i ∧ Φ.rayRef i a.2 = some x) ∨
      ∃ q, a.1 = 2 * q + 1 ∧ (wiring B w w').rayRef q a.2 = some x := by
  rcases Nat.mod_two_eq_zero_or_one a.1 with e | e
  · rw [rayRef_disjointUnion_of_even e] at h
    exact .inl ⟨a.1 / 2, by omega, h⟩
  · rw [rayRef_disjointUnion_of_odd e] at h
    exact .inr ⟨a.1 / 2, by omega, h⟩

/-- **A ray with a colour of the sites `K`** of a located constellation is a ray at a site of
`K`. -/
theorem siteRay_of_selected {K : StableSite → Prop} {x : Term signature} (hx : LocatedRay S x)
    (h : HasSelectedColour (siteColours K) x) :
    ∃ (s : Bool) (ℓ : StableSite) (t : Term signature), x = siteRay s ℓ t ∧ PlainTerm t ∧ S ℓ ∧
      K ℓ := by
  rcases hx with ⟨s, ℓ, t, hℓ, ht, rfl⟩ | hp
  · exact ⟨s, ℓ, t, rfl, ht, hℓ, (hasSelectedColour_siteRay_iff ht).mp h⟩
  · exact absurd h (PlainTerm.not_hasSelectedColour hp)

/-- **The leaf below `w'` is not a leaf below `w`**, for apart addresses. -/
theorem not_formulaSites_of_apart (hap : Apart (Below w) (Below w')) (π : List Branch) :
    ¬ formulaSites B w (.address (w'.1, w'.2 ++ π)) := fun h =>
  hap _ (formulaSites_below _ _ h) ⟨π, rfl⟩

/-- **The links of `Φ ⊎ wiring`** at the sites of `B` at `w` join the first ray of the wire of a
route with the ray of `Φ` at its leaf. -/
theorem Attached.linked (D : Attached B w Φ) (hΦ : Located S Φ)
    (hap : Apart (Below w) (Below w')) {a b : Nat × Nat} {x y : Term signature}
    (ha : (Φ.disjointUnion (wiring B w w')).rayRef a.1 a.2 = some x)
    (hb : (Φ.disjointUnion (wiring B w w')).rayRef b.1 b.2 = some y)
    (hd : Dual (siteColours (formulaSites B w)) x y) :
    ∃ q π, B.leafRoutes[q]? = some π ∧
      ((a = (2 * D.star q, D.pos q) ∧ b = (2 * q + 1, 0) ∧
          x = siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) (D.val q) ∧
          y = siteRay (isNegativeRoute B π) (.address (w.1, w.2 ++ π)) X) ∨
        (b = (2 * D.star q, D.pos q) ∧ a = (2 * q + 1, 0) ∧
          y = siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) (D.val q) ∧
          x = siteRay (isNegativeRoute B π) (.address (w.1, w.2 ++ π)) X)) := by
  -- a ray of `Φ` at a leaf of `B`, linked with a ray of the wiring
  have main : ∀ {a b : Nat × Nat} {x y : Term signature} {i q : Nat}, a.1 = 2 * i →
      Φ.rayRef i a.2 = some x → b.1 = 2 * q + 1 → (wiring B w w').rayRef q b.2 = some y →
      Dual (siteColours (formulaSites B w)) x y →
      ∃ π, B.leafRoutes[q]? = some π ∧ a = (2 * D.star q, D.pos q) ∧ b = (2 * q + 1, 0) ∧
          x = siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) (D.val q) ∧
          y = siteRay (isNegativeRoute B π) (.address (w.1, w.2 ++ π)) X := by
    intro a b x y i q ha₁ hx hb₁ hy hd
    obtain ⟨π, hπ, ⟨hp, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_wiring.mp hy
    · obtain ⟨s, ℓ, t, rfl, ht, -, -⟩ := siteRay_of_selected (hΦ _ _ _ hx) hd.1
      obtain ⟨-, -, rfl, -⟩ := (dual_siteColours_iff ht plainTerm_X).mp hd
      obtain ⟨rfl, hk, hp'⟩ := D.only hπ hx
      have hv := D.ray hπ
      rw [← hk, ← hp', hx] at hv
      exact ⟨π, hπ, Prod.ext (by rw [ha₁, hk]) hp', Prod.ext hb₁ hp, Option.some.inj hv, rfl⟩
    · exact absurd ((hasSelectedColour_siteRay_iff plainTerm_X).mp hd.2.1)
        (not_formulaSites_of_apart hap π)
  rcases rayRef_union_wiring ha with ⟨i, hi, hx⟩ | ⟨q, hq, hx⟩ <;>
    rcases rayRef_union_wiring hb with ⟨j, hj, hy⟩ | ⟨q', hq', hy⟩
  · -- both in `Φ`: the two rays have the designated sign
    exfalso
    obtain ⟨s, ℓ, t, rfl, ht, -, hℓ⟩ := siteRay_of_selected (hΦ _ _ _ hx) hd.1
    obtain ⟨s', ℓ', t', rfl, ht', -, -⟩ := siteRay_of_selected (hΦ _ _ _ hy) hd.2.1
    obtain ⟨-, hs, rfl, -⟩ := (dual_siteColours_iff ht ht').mp hd
    obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route B w).mp hℓ
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hπ
    have h₁ := (D.only hn hx).1
    have h₂ := (D.only hn hy).1
    rw [h₁, h₂] at hs
    exact Bool.eq_not.mp hs rfl
  · obtain ⟨π, hπ, h₁, h₂, h₃, h₄⟩ := main hi hx hq' hy hd
    exact ⟨q', π, hπ, .inl ⟨h₁, h₂, h₃, h₄⟩⟩
  · obtain ⟨π, hπ, h₁, h₂, h₃, h₄⟩ := main hj hy hq hx hd.symm
    exact ⟨q, π, hπ, .inr ⟨h₁, h₂, h₃, h₄⟩⟩
  · -- both in the wiring: the two rays have one sign
    exfalso
    obtain ⟨π, hπ, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_wiring.mp hx
    · obtain ⟨π', hπ', ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_wiring.mp hy
      · obtain ⟨-, hs, hℓ, -⟩ := (dual_siteColours_iff plainTerm_X plainTerm_X).mp hd
        rw [route_eq_of_address hℓ] at hs
        exact Bool.eq_not.mp hs rfl
      · exact absurd ((hasSelectedColour_siteRay_iff plainTerm_X).mp hd.2.1)
          (not_formulaSites_of_apart hap π')
    · exact absurd ((hasSelectedColour_siteRay_iff plainTerm_X).mp hd.1)
        (not_formulaSites_of_apart hap π)

/-- **The link of a wire**: its first ray with the ray of `Φ` at the leaf. -/
theorem Attached.dual (D : Attached B w Φ) (hΦ : Located S Φ) {q : Nat} {π : List Branch}
    (hπ : B.leafRoutes[q]? = some π) :
    (Φ.disjointUnion (wiring B w w')).rayRef (2 * D.star q) (D.pos q) =
        some (siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) (D.val q)) ∧
      (Φ.disjointUnion (wiring B w w')).rayRef (2 * q + 1) 0 =
        some (siteRay (isNegativeRoute B π) (.address (w.1, w.2 ++ π)) X) ∧
      PlainTerm (D.val q) ∧
      Dual (siteColours (formulaSites B w))
        (siteRay (!isNegativeRoute B π) (.address (w.1, w.2 ++ π)) (D.val q))
        (siteRay (isNegativeRoute B π) (.address (w.1, w.2 ++ π)) X) := by
  have hv : PlainTerm (D.val q) := (hΦ.rayRef_siteRay (D.ray hπ)).1
  refine ⟨by rw [rayRef_disjointUnion_even]; exact D.ray hπ, ?_, hv, ?_⟩
  · rw [rayRef_disjointUnion_odd]
    exact rayRef_wiring.mpr ⟨π, hπ, .inl ⟨rfl, rfl⟩⟩
  · exact (dual_siteColours_iff hv plainTerm_X).mpr
      ⟨formulaSites_of_route B w (List.mem_of_getElem? hπ), rfl, rfl, (unifiable_X _).symm⟩

end Attached

/-! ## The contraction of `Φ ⊎ wiring` -/

section Contract

variable {B : Formula} {w w' : SequentVertex} {Φ : RawConstellation signature}
  {S : StableSite → Prop} {ρ : SiteRelocation} {N : Nat}

/-- **The explicit solution** of the links of `Φ ⊎ wiring`: the identity on the stars of `Φ`, and on
a wire the payload of the ray that it is attached to. -/
def Attached.solution (D : Attached B w Φ) (n : Nat) : Nat → Term signature :=
  if n % 2 = 0 then Term.var else fun _ => D.val (n / 2)

theorem Attached.solution_even (D : Attached B w Φ) (i : Nat) : D.solution (2 * i) = Term.var := by
  unfold Attached.solution
  rw [ite_eq_left (by omega)]

theorem Attached.solution_odd (D : Attached B w Φ) (q : Nat) :
    D.solution (2 * q + 1) = fun _ => D.val q := by
  unfold Attached.solution
  rw [ite_eq_right (by omega), show (2 * q + 1) / 2 = q by omega]

theorem Attached.solution_solves (D : Attached B w Φ) (hΦ : Located S Φ)
    (hap : Apart (Below w) (Below w')) :
    (Φ.disjointUnion (wiring B w w')).LinksSolvedBySubstitutions (siteColours (formulaSites B w))
      D.solution :=
  linksSolvedBySubstitutions_of_refs fun a b x y hx hy hd => by
    obtain ⟨q, π, hπ, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ := D.linked hΦ hap hx hy hd
    all_goals
      have hv := (D.dual (w' := w') hΦ hπ).2.2.1
      simp only [D.solution_even, D.solution_odd]
      rw [subst_underlying_siteRay _ _ _ hv, subst_underlying_siteRay _ _ _ plainTerm_X,
        Term.subst_var]
      rfl

/-- **Linked stars have one owner.** -/
theorem Attached.owner_eq_of_reach (D : Attached B w Φ) (hΦ : Located S Φ)
    (hap : Apart (Below w) (Below w')) {i j : Nat}
    (h : (Φ.disjointUnion (wiring B w w')).LinkReach (siteColours (formulaSites B w)) i j) :
    D.owner i = D.owner j := by
  refine RawConstellation.LinkReach.img_eq (img := D.owner) (fun i j hl => ?_) h
  obtain ⟨r, s, hd⟩ := hl
  obtain ⟨q, π, hπ, ⟨ha, hb, -, -⟩ | ⟨hb, ha, -, -⟩⟩ := D.linked hΦ hap
    (a := (i, r.index.val)) (b := (j, s.index.val)) r.rayRef_eq s.rayRef_eq hd
  · rw [(Prod.mk.inj ha).1, (Prod.mk.inj hb).1, D.owner_even, D.owner_odd]
  · rw [(Prod.mk.inj ha).1, (Prod.mk.inj hb).1, D.owner_even, D.owner_odd]

/-- **A star is linked to the star of `Φ` that owns it.** -/
theorem Attached.reach_owner (D : Attached B w Φ) (hΦ : Located S Φ) {n : Nat}
    (hn : ((Φ.disjointUnion (wiring B w w')) n).isSome) :
    (Φ.disjointUnion (wiring B w w')).LinkReach (siteColours (formulaSites B w)) n
      (2 * D.owner n) := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i := ⟨n / 2, by omega⟩
    rw [D.owner_even]
    exact .refl
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    rw [D.owner_odd]
    rw [isSome_disjointUnion_of_odd e, show (2 * q + 1) / 2 = q by omega] at hn
    obtain ⟨π, hπ⟩ := exists_route_of_wiring hn
    obtain ⟨h₁, h₂, -, hd⟩ := D.dual (w' := w') hΦ hπ
    exact RawConstellation.LinkReach.single (RawConstellation.linked_of_rayRef (a := (2 * q + 1, 0))
      (b := (2 * D.star q, D.pos q)) h₂ h₁ hd.symm)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The class of a star of `Φ` contracts to the star, relocated.** The free rays of the class of
the star `i` of `Φ` in `Φ ⊎ wiring` are the rays of `i` off the leaves of `B` at `w`, and, for each
leaf that `i` holds, the second ray of its wire, at the leaf below `w'`. Under the principal
solution they are the rays of `i`, relocated, under one substitution; and the explicit solution
gives a substitution back. -/
theorem Attached.star_variant (D : Attached B w Φ) (hΦ : Located S Φ)
    (hap : Apart (Below w) (Below w'))
    (H : SolvableForest (Φ.disjointUnion (wiring B w w')) (siteColours (formulaSites B w)) N)
    (hmove : ρ.MovesBelow w w') (hfix : ∀ ℓ, S ℓ → ¬ formulaSites B w ℓ → ρ.map ℓ = ℓ) {i : Nat}
    (hi : ((Φ.disjointUnion (wiring B w w')) (2 * i)).isSome) {st : RawStar signature}
    (hst : ρ.relocate Φ i = some st) :
    (contractedStar hMGU (forestClass H ⟨2 * i, hi⟩)).Variant st := by
  let d := forestClass H ⟨2 * i, hi⟩
  let θ := principalSubst hMGU H (2 * i)
  -- the positions of the star, and of the relocated one
  have hrel : ∀ p, (ρ.relocate Φ).rayRef i p = (Φ.rayRef i p).map ρ.ray := fun p =>
    RawConstellation.rayRef_mapRays _ _ _ _
  have hst' : ∀ p, (ρ.relocate Φ).rayRef i p =
      if h : p < st.1 then some (st.2 ⟨p, h⟩) else none :=
    RawConstellation.rayRef_of_eq hst
  have hpos : ∀ {p : Nat} {x : Term signature}, Φ.rayRef i p = some x →
      ∃ h : p < st.1, st.2 ⟨p, h⟩ = ρ.ray x := by
    intro p x hx
    have h := hrel p
    rw [hst', hx] at h
    by_cases hp : p < st.1
    · rw [dite_eq_left hp] at h
      exact ⟨hp, Option.some.inj h⟩
    · rw [dite_eq_right hp] at h
      cases h
  -- a free port is at the star `i`, or at the second ray of a wire attached to it
  have hport : ∀ g : Fin (freePortCount d), (freeRayRef d g).1 = 2 * i ∨
      ∃ q π, B.leafRoutes[q]? = some π ∧ freeRayRef d g = (2 * q + 1, 1) ∧ D.star q = i := by
    intro g
    have hocc : ((Φ.disjointUnion (wiring B w w')) (freeRayRef d g).1).isSome :=
      d.onRaw.presentation.map.vertexDefined _
    have hcl : forestClass H ⟨(freeRayRef d g).1, hocc⟩ = d :=
      (eq_forestClass H (d := d) (o := ⟨(freeRayRef d g).1, hocc⟩)
        ⟨presentedDiagramOver d.onRaw, d.onRaw_class, (freePortAt d g).val.vertex, rfl⟩).symm
    have hown : D.owner (freeRayRef d g).1 = i := by
      have := D.owner_eq_of_reach hΦ hap ((forestClass_eq_iff H _ _).mp hcl)
      rwa [D.owner_even] at this
    rcases rayRef_union_wiring (rayRef_freeRayRef d g) with ⟨j, hj, -⟩ | ⟨q, hq, hx⟩
    · rw [hj, D.owner_even] at hown
      exact .inl (by rw [hj, hown])
    · rw [hq, D.owner_odd] at hown
      obtain ⟨π, hπ, ⟨hp, -⟩ | ⟨hp, -⟩⟩ := rayRef_wiring.mp hx
      · exfalso
        obtain ⟨h₁, h₂, -, hd⟩ := D.dual (w' := w') hΦ hπ
        have e : freeRayRef d g = (2 * q + 1, 0) := Prod.ext hq hp
        exact not_dual_freeRayRef d g (b := (2 * D.star q, D.pos q)) (by rw [e]; exact h₂) h₁
          hd.symm
      · exact .inr ⟨q, π, hπ, Prod.ext hq hp, hown⟩
  -- the position of the star that a free port stands for
  let G : Fin (freePortCount d) → Nat := fun g =>
    if (freeRayRef d g).1 % 2 = 0 then (freeRayRef d g).2 else D.pos ((freeRayRef d g).1 / 2)
  have hGe : ∀ g, (freeRayRef d g).1 = 2 * i → G g = (freeRayRef d g).2 := fun g h => by
    show (if _ then _ else _) = _
    rw [ite_eq_left (by omega)]
  have hGo : ∀ g q, freeRayRef d g = (2 * q + 1, 1) → G g = D.pos q := fun g q h => by
    show (if _ then _ else _) = _
    rw [h, ite_eq_right (by omega)]
    show D.pos ((2 * q + 1) / 2) = _
    rw [show (2 * q + 1) / 2 = q by omega]
  -- the ray at that position, and the ray of the class there
  have hG : ∀ g, ∃ x, Φ.rayRef i (G g) = some x ∧
      (contractedStar hMGU d).2 g = Term.subst θ (ρ.ray x) := by
    intro g
    rcases hport g with he | ⟨q, π, hπ, he, hq⟩
    · have hx := rayRef_freeRayRef d g
      rw [he, rayRef_disjointUnion_even, ← hGe g he] at hx
      refine ⟨_, hx, ?_⟩
      have hx' : (Φ.disjointUnion (wiring B w w')).rayRef (freeRayRef d g).1 (freeRayRef d g).2 =
          some _ := rayRef_freeRayRef d g
      have hfixed : ρ.ray ((presentedDiagramOver d.onRaw).freeRayValue (freePortAt d g)) =
          (presentedDiagramOver d.onRaw).freeRayValue (freePortAt d g) := by
        rcases hΦ _ _ _ hx with ⟨s, ℓ, t, hℓ, -, e⟩ | hp
        · rw [e, relocate_siteRay]
          by_cases hB : formulaSites B w ℓ
          · exfalso
            obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route B w).mp hB
            obtain ⟨q, hq⟩ := List.getElem?_of_mem hπ
            obtain ⟨h₁, h₂, -, hd⟩ := D.dual (w' := w') hΦ hq
            rw [e] at hx hx'
            obtain ⟨rfl, hk, hp⟩ := D.only hq hx
            have hv := D.ray hq
            rw [← hk, ← hp, hx] at hv
            rw [Option.some.inj hv] at hx'
            exact not_dual_freeRayRef d g hx' (b := (2 * q + 1, 0)) h₂ hd
          · rw [hfix ℓ hℓ hB]
        · exact ρ.ray_plain hp
      rw [hfixed, contractedStar_freeRayRef hMGU H d g hx', he]
    · rw [hGo g q he]
      refine ⟨_, hq ▸ D.ray hπ, ?_⟩
      obtain ⟨h₁, h₂, hv, hd⟩ := D.dual (w' := w') hΦ hπ
      have hy : (Φ.disjointUnion (wiring B w w')).rayRef (freeRayRef d g).1 (freeRayRef d g).2 =
          some (siteRay (!isNegativeRoute B π) (.address (w'.1, w'.2 ++ π)) X) := by
        rw [he, rayRef_disjointUnion_odd]
        exact rayRef_wiring.mpr ⟨π, hπ, .inr ⟨rfl, rfl⟩⟩
      have hθ := subst_underlying_siteRay_inj hv plainTerm_X
        (principalSubst_solves hMGU H (a := (2 * D.star q, D.pos q)) (b := (2 * q + 1, 0)) h₁ h₂ hd)
      rw [contractedStar_freeRayRef hMGU H d g hy, he, relocate_siteRay, hmove π]
      show siteRay _ _ (Term.subst (principalSubst hMGU H (2 * q + 1)) X) =
        siteRay _ _ (Term.subst θ (D.val q))
      rw [← hθ]
      show siteRay _ _ (Term.subst (principalSubst hMGU H (2 * D.star q)) (D.val q)) = _
      rw [hq]
  -- the correspondence of the rays
  let F : Fin (freePortCount d) → Fin st.1 := fun g =>
    ⟨G g, (hpos (Classical.choose_spec (hG g)).1).1⟩
  have hF : ∀ g, (contractedStar hMGU d).2 g = Term.subst θ (st.2 (F g)) := by
    intro g
    obtain ⟨hx, hc⟩ := Classical.choose_spec (hG g)
    rw [hc, ← (hpos hx).2]
  have hlink : ∀ g q π, B.leafRoutes[q]? = some π → freeRayRef d g ≠ (2 * D.star q, D.pos q) := by
    intro g q π hπ e
    obtain ⟨h₁, h₂, -, hd⟩ := D.dual (w' := w') hΦ hπ
    exact not_dual_freeRayRef d g (b := (2 * q + 1, 0)) (by rw [e]; exact h₁) h₂ hd
  have hinj : Function.Injective F := by
    intro g g' e
    have e' : G g = G g' := congrArg Fin.val e
    refine Fin.ext (freeRayRef_inj H ?_).2
    rcases hport g with h | ⟨q, π, hπ, h, hq⟩ <;> rcases hport g' with h' | ⟨q', π', hπ', h', hq'⟩
    · rw [hGe g h, hGe g' h'] at e'
      exact Prod.ext (h.trans h'.symm) e'
    · rw [hGe g h, hGo g' q' h'] at e'
      exact absurd (Prod.ext (by rw [h, hq']) e') (hlink g q' π' hπ')
    · rw [hGo g q h, hGe g' h'] at e'
      exact absurd (Prod.ext (by rw [h', hq]) e'.symm) (hlink g' q π hπ)
    · rw [hGo g q h, hGo g' q' h'] at e'
      have hr := D.ray hπ
      rw [hq, e', ← hq', D.ray hπ'] at hr
      have hππ := route_eq_of_address (siteRay_inj (Option.some.inj hr)).2.1
      subst hππ
      have hqq : q' = q :=
        (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hπ').1
          (Formula.leafRoutes_nodup B)).mp (hπ'.trans hπ.symm)
      rw [h, h', hqq]
  have hsurj : ∀ p : Fin st.1, ∃ g, F g = p := by
    intro p
    have hp := hst' p.val
    rw [dite_eq_left p.isLt, hrel] at hp
    obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.mp hp
    by_cases hatt : ∃ q π, B.leafRoutes[q]? = some π ∧ D.star q = i ∧ D.pos q = p.val
    · obtain ⟨q, π, hπ, hq, hqp⟩ := hatt
      have hy : (Φ.disjointUnion (wiring B w w')).rayRef (2 * q + 1) 1 =
          some (siteRay (!isNegativeRoute B π) (.address (w'.1, w'.2 ++ π)) X) := by
        rw [rayRef_disjointUnion_odd]
        exact rayRef_wiring.mpr ⟨π, hπ, .inr ⟨rfl, rfl⟩⟩
      have hno : ∀ (b : Nat × Nat) (z : Term signature),
          (Φ.disjointUnion (wiring B w w')).rayRef b.1 b.2 = some z →
            ¬ Dual (siteColours (formulaSites B w))
              (siteRay (!isNegativeRoute B π) (.address (w'.1, w'.2 ++ π)) X) z := fun _ _ _ hd =>
        not_formulaSites_of_apart hap π ((hasSelectedColour_siteRay_iff plainTerm_X).mp hd.1)
      have hocc := RawConstellation.isSome_of_rayRef hy
      have hcl : forestClass H ⟨2 * q + 1, hocc⟩ = d := by
        refine (forestClass_eq_iff H _ _).mpr ?_
        have := D.reach_owner hΦ hocc
        rwa [D.owner_odd, hq] at this
      have hv : d.HasVertexAt (2 * q + 1) := hcl ▸ forestClass_hasVertexAt H ⟨2 * q + 1, hocc⟩
      obtain ⟨g, hg⟩ := exists_freeRayRef_of_hasVertexAt H (a := (2 * q + 1, 1)) hy hv hno
      exact ⟨g, Fin.ext ((hGo g q hg).trans hqp)⟩
    · have hno : ∀ (b : Nat × Nat) (z : Term signature),
          (Φ.disjointUnion (wiring B w w')).rayRef b.1 b.2 = some z →
            ¬ Dual (siteColours (formulaSites B w)) x z := by
        intro b z hz hd
        have hx' : (Φ.disjointUnion (wiring B w w')).rayRef (2 * i) p.val = some x := by
          rw [rayRef_disjointUnion_even]
          exact hx
        obtain ⟨q, π, hπ, ⟨ha, -, -, -⟩ | ⟨-, ha, -, -⟩⟩ :=
          D.linked hΦ hap (a := (2 * i, p.val)) hx' hz hd
        · have h₁ := (Prod.mk.inj ha).1
          exact hatt ⟨q, π, hπ, by omega, (Prod.mk.inj ha).2.symm⟩
        · have h₁ := (Prod.mk.inj ha).1
          omega
      have hx' : (Φ.disjointUnion (wiring B w w')).rayRef (2 * i) p.val = some x := by
        rw [rayRef_disjointUnion_even]
        exact hx
      obtain ⟨g, hg⟩ := exists_freeRayRef_of_hasVertexAt H (a := (2 * i, p.val)) hx'
        (forestClass_hasVertexAt H ⟨2 * i, hi⟩) hno
      refine ⟨g, Fin.ext ?_⟩
      show G g = p.val
      rw [hGe g (by rw [hg]), hg]
  let π : IndexBijection (Fin (freePortCount d)) (Fin st.1) :=
    IndexBijection.ofBijective F hinj hsurj
  -- the two substitutions
  obtain ⟨τ, hτ⟩ := exists_factor_principalSubst hMGU H (D.solution_solves hΦ hap) ⟨2 * i, hi⟩
  have h : ∀ g, Term.subst τ ((contractedStar hMGU d).2 g) = st.2 (π.forward g) := by
    intro g
    rw [hF g, SourceDualDescent.subst_subst]
    have hid : (fun z => Term.subst τ (θ z)) = Term.var := funext fun z => by
      rw [hτ ⟨2 * i, hi⟩ rfl z, D.solution_even]
    rw [hid, Term.subst_var]
    rfl
  have h' : ∀ p, Term.subst θ (st.2 p) = (contractedStar hMGU d).2 (π.backward p) := by
    intro p
    rw [hF (π.backward p)]
    show _ = Term.subst θ (st.2 (π.forward (π.backward p)))
    rw [π.rightInv p]
  exact rawStar_variant_of_mutual_instances
    (a := fun g : Fin (freePortCount d) => (contractedStar hMGU d).2 g)
    (b := st.2) π h h'

/-- **The star of `Φ` that owns a star of `Φ ⊎ wiring` occurs.** -/
theorem Attached.owner_occurs (D : Attached B w Φ) {n : Nat}
    (hn : ((Φ.disjointUnion (wiring B w w')) n).isSome) : (Φ (D.owner n)).isSome := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i := ⟨n / 2, by omega⟩
    rw [isSome_disjointUnion_of_even e, show 2 * i / 2 = i by omega] at hn
    rwa [D.owner_even]
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    rw [isSome_disjointUnion_of_odd e, show (2 * q + 1) / 2 = q by omega] at hn
    obtain ⟨π, hπ⟩ := exists_route_of_wiring hn
    rw [D.owner_odd]
    exact RawConstellation.isSome_of_rayRef (D.ray hπ)

/-- **The contraction of `Φ ⊎ wiring`** at the leaves of `B` at `w` is `Φ`, relocated. Its classes
are the stars of `Φ` (each with the wires of the leaves that it holds). -/
theorem Attached.contracted_equivalent (D : Attached B w Φ) (hΦ : Located S Φ)
    (hap : Apart (Below w) (Below w'))
    (H : SolvableForest (Φ.disjointUnion (wiring B w w')) (siteColours (formulaSites B w)) N)
    (hmove : ρ.MovesBelow w w') (hfix : ∀ ℓ, S ℓ → ¬ formulaSites B w ℓ → ρ.map ℓ = ℓ) :
    (contracted hMGU (Φ.disjointUnion (wiring B w w'))
      (siteColours (formulaSites B w))).PresentationEquivalent (ρ.relocate Φ) := by
  have hocc : ∀ o : (ρ.relocate Φ).Occurrence,
      ((Φ.disjointUnion (wiring B w w')) (2 * o.val)).isSome := fun o => by
    have h : (Φ o.val).isSome := (isSome_mapRays ρ.ray Φ o.val).symm.trans o.property
    rwa [isSome_disjointUnion_of_even (by omega), show 2 * o.val / 2 = o.val by omega]
  let f : (ρ.relocate Φ).Occurrence → RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (Φ.disjointUnion (wiring B w w'))) (siteColours (formulaSites B w)) :=
    fun o => forestClass H ⟨2 * o.val, hocc o⟩
  have hinj : Function.Injective f := fun o o' e => Subtype.ext (by
    have := D.owner_eq_of_reach hΦ hap ((forestClass_eq_iff H _ _).mp e)
    rwa [D.owner_even, D.owner_even] at this)
  have hsurj : ∀ d, ∃ o, f o = d := by
    intro d
    obtain ⟨o, rfl⟩ := exists_eq_forestClass H d
    have ho : (ρ.relocate Φ (D.owner o.val)).isSome :=
      (isSome_mapRays ρ.ray Φ (D.owner o.val)).trans (D.owner_occurs o.property)
    exact ⟨⟨D.owner o.val, ho⟩,
      ((forestClass_eq_iff H o ⟨2 * D.owner o.val, hocc ⟨D.owner o.val, ho⟩⟩).mpr
        (D.reach_owner hΦ o.property)).symm⟩
  let b := IndexBijection.ofBijective f hinj hsurj
  have e : (contracted hMGU (Φ.disjointUnion (wiring B w w'))
      (siteColours (formulaSites B w))).PresentationEquivalent (RawConstellation.ofFamily
        (fun o : (ρ.relocate Φ).Occurrence => o.val) (ρ.relocate Φ).starAt) := by
    refine ⟨RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
      (fun _ _ h => Subtype.ext h) b.symm fun d => ?_⟩
    have hv := D.star_variant hMGU hΦ hap H hmove hfix (hocc (b.backward d))
      (st := (ρ.relocate Φ).starAt (b.backward d)) (Option.some_get (b.backward d).property).symm
    have hd : forestClass H ⟨2 * (b.backward d).val, hocc (b.backward d)⟩ = d := b.rightInv d
    rw [hd] at hv
    exact hv
  obtain ⟨e⟩ := e
  exact ⟨e.trans (RawConstellation.ofFamilyStarAt _)⟩

end Contract


/-! ## Cutting with the wiring -/

section Cut

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {B : Formula} {w w' : SequentVertex} {Φ : RawConstellation signature} {ρ : SiteRelocation}

/-- **Cutting a member with the wiring relocates it.** Let `Φ` be a member of `⊢ B, Γ`, with `B` at
`w`, admissible at `B`, and `w'` an address apart from `w` and from `Γ`. The frozen cut of `Φ` with
the wiring from `B` at `w` to `B` at `w'` is `Φ`, with `B` relocated from `w` to `w'` and `Γ` kept,
up to presentation: nothing is frozen. -/
theorem frozenCut_wiring_equivalent {Γ : Placement} (hap : PlacedApart ((B, w) :: (B, w') :: Γ))
    (hΦ : placed ((B, w) :: Γ) Φ) (hB : AdmissibleAt B w Φ)
    (hρ : MovesPlacement ρ ((B, w) :: Γ) ((B, w') :: Γ)) :
    (frozenCut hMGU (formulaSites B w) Φ (wiring B w w')).PresentationEquivalent
      (ρ.relocate Φ) := by
  have hww' : Apart (Below w) (Below w') := hap.head (B, w') List.mem_cons_self
  obtain ⟨D⟩ := exists_attached (placedApart_of_addresses hap) hΦ List.mem_cons_self hB
  obtain ⟨N, H⟩ := cut_solvableForest hMGU (Γ := Γ) (Δ := [(B, w')])
    (placedApart_of_addresses hap) hΦ (placed_wiring hap)
  have hfix : ∀ ℓ, placedSites ((B, w) :: Γ) ℓ → ¬ formulaSites B w ℓ → ρ.map ℓ = ℓ := by
    intro ℓ hℓ hn
    rw [placedSites_cons] at hℓ
    exact hρ.tail.map_eq (ρ' := ⟨id, id⟩) (MovesPlacement.of_fixed fun _ _ _ => rfl) ℓ
      (hℓ.resolve_left hn)
  obtain ⟨e⟩ := D.contracted_equivalent hMGU hΦ.1.2 hww' H hρ.head hfix
  have e' := freeze_presentationEquiv (formulaSites B w) e
  rw [freeze_eq_self (formulaSites_apart_placed hap.head) (hρ.placed_iff.mpr hΦ).1.2] at e'
  exact ⟨e'⟩

end Cut

/-! ## Two wirings in a row -/

section Wirings

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {B : Formula} {w w₁ w₂ : SequentVertex} {Γ : Placement} {Φ : RawConstellation signature}

/-- **The wiring is admissible at its second end.** -/
theorem admissibleAt_wiring (hap : Apart (Below w) (Below w₁)) :
    AdmissibleAt B w₁ (wiring B w w₁) :=
  (admissibleAt_plainSite (PlainSiteEquivalent.of_equivalent
    (canonicalIdentity_equivalent_wiring B w w₁))).mp (canonicalIdentity_isAdmissible B hap).output

/-- **Two wirings, cut against each other, are one**, up to presentation. -/
theorem wiring_wiring_equivalent (hap : PlacedApart ((B, w₁) :: (B, w₂) :: [(B.dual, w)])) :
    (frozenCut hMGU (formulaSites B w₁) (wiring B w w₁) (wiring B w₁ w₂)).PresentationEquivalent
      (wiring B w w₂) := by
  have hw₁ : Apart (Below w) (Below w₁) := fun ℓ h₁ h₂ =>
    hap.head (B.dual, w) (List.mem_cons_of_mem _ List.mem_cons_self) ℓ h₂ h₁
  have hK : placed ((B, w₁) :: [(B.dual, w)]) (wiring B w w₁) :=
    placed_perm (List.Perm.swap _ _ _) (placed_wiring (Γ := []) (placedApart_of_addresses hap))
  obtain ⟨σ, hσ, -⟩ := exists_movesPlacement (Θ := (B, w₁) :: [(B.dual, w)])
    (Θ' := (B, w₂) :: [(B.dual, w)]) rfl (placedApart_of_addresses hap)
    (placedApart_of_addresses hap) [] fun _ _ _ hc => absurd hc List.not_mem_nil
  have e := frozenCut_wiring_equivalent hMGU hap hK (admissibleAt_wiring hw₁) hσ
  rwa [relocate_ofPairs, cutWirePairs_relocate B hσ.tail.head hσ.head] at e

/-- **Cutting any member with two wirings in a row is cutting it with one**, up to presentation. No
admissibility is asked of the member: what its leaves miss is frozen at the first end of the
wiring, in both. -/
theorem frozenCut_wiring_wiring (hap : PlacedApart ((B, w) :: (B, w₁) :: (B, w₂) :: Γ))
    (hΦ : placed ((B, w) :: Γ) Φ) :
    (frozenCut hMGU (formulaSites B w₁) (frozenCut hMGU (formulaSites B w) Φ (wiring B w w₁))
      (wiring B w₁ w₂)).PresentationEquivalent
        (frozenCut hMGU (formulaSites B w) Φ (wiring B w w₂)) := by
  have h₁ : placed ((B.dual, w) :: (B, w₁) :: []) (wiring B w w₁) := placed_wiring hap
  have h₂ : placed ((B.dual, w₁) :: [(B, w₂)]) (wiring B w₁ w₂) := placed_wiring hap.tail
  obtain ⟨e⟩ := (two_cuts_coherent hMGU (Δ' := []) (Δ := [(B, w₂)])
    (placedApart_of_addresses hap) hΦ h₁ h₂).2.2
  obtain ⟨e'⟩ := frozenCut_congr hMGU (L := formulaSites B w)
    ⟨RawConstellation.PresentationEquiv.refl Φ⟩
    (wiring_wiring_equivalent hMGU (B := B) (w := w) (w₁ := w₁) (w₂ := w₂)
      (placedApart_of_addresses hap))
  exact ⟨e.trans e'⟩

end Wirings

end TranscendentalSyntax.MLL.LocalisedStellar
