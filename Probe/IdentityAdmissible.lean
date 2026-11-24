import Probe.AdmissibleFixedPoints

/-!
# Probe (research only, #58 C3): the canonical identity on admissible morphisms (I3)

**Cutting with wires relocates** (`frozenCut_wiring_equivalent`). Let `Φ` be a member of `⊢ B, Γ`,
with `B` at `w`, that is admissible at `B`, and `w'` an address apart from `w` and from `Γ`. The
frozen cut of `Φ` with the wiring between `B^⊥` at `w` and `B` at `w'`, at the sites of `B` at `w`,
is `Φ` with `B` relocated from `w` to `w'` and `Γ` kept, as a presentation
(`PresentationEquivalent`). In particular nothing is frozen.
- *The links* (`Attached.linked`). Admissibility gives one ray of `Φ` at each leaf of `B`, of the
  members' sign (`Attached`, `exists_attached`). So the links of `Φ ⊎ wiring` at these sites join
  the first ray of each wire to the ray of `Φ` at its leaf, and there are no others: a wire is
  attached to one star of `Φ`, and two stars of `Φ` are not linked.
- *The classes* (`Attached.contracted_equivalent`). Each is a star of `Φ`, its owner, with the wires
  of the leaves that the star holds (`Attached.owner`): the classes are the stars of `Φ`.
- *The stars* (`Attached.star_variant`). The free rays of a class are the rays of its owner off the
  leaves of `B`, and the second rays of its wires, at the leaves below `w'`. The principal solution
  of the class gives them as one substitution of the owner's rays, relocated; and the explicit
  solution, the identity on `Φ` and the payload of its ray on each wire (`Attached.solution`),
  factors through the principal one, which gives a substitution back. So they are variants, by C6's
  `rawStar_variant_of_mutual`.
- *Freezing* does nothing, as the result has no active ray at `B` at `w`.

The forest is that of two members at a cut (`cut_solvableForest`); no other hypothesis is made.

**The identity laws** (`wiredCut_canonicalIdentity_left`, `wiredCut_canonicalIdentity_right`). Let
`f : A → B` be a morphism. If it is admissible at its output, its composite with the canonical
identity of `B` is `f`, with its output relocated. If it is admissible at its input, the composite
of the canonical identity of `A` with it is `f`, with its input relocated. Both hold as
presentations, at any apart addresses, and each law asks nothing of the other end of `f`. The
canonical identity of `B` is the wiring of `B`, up to the order of the two rays of a star
(`canonicalIdentity_equivalent_wiring`). So each of the two cuts of the staged composite relocates:
the left law is the lemma above twice. For the right law the first cut relocates the identity, and
the second, commuted, is the lemma for `f` at `A^⊥`.

**The characterisations** (I2 and I3), for a morphism `f : A → B` and at any apart addresses:
- `leftInvariant_iff`: `f` is left-invariant under the canonical identity of `B` exactly when it is
  admissible at its output;
- `rightInvariant_iff`: it is right-invariant under that of `A` exactly when it is admissible at its
  input;
- `isAdmissible_iff_invariant`: it is admissible exactly when it is both.

Invariance is up to `PlainSiteEquivalent`, the equality of morphisms, and the relocation of one
address; the laws above give it up to presentation.
- `canonicalIdentity_isLeftIdentity_iff`: the canonical identity is a left identity at `B` (X2's
  `IsLeftIdentity`) exactly when every morphism into `B` is admissible at its output;
- `exists_isLeftIdentity_iff`: there is a left identity at `B` exactly when the canonical identity
  is one;
- `canonicalIdentity_isRightIdentity_iff`, `exists_isRightIdentity_iff`: the same on the right.

**Not claimed.** Which objects have identities: the criterion is not decided here for any object
(`Probe/AtomIdentities.lean` decides it at the two literals). No category is assembled here
(`Probe/AdmissibleCategory.lean` does): the closure of the admissible morphisms under composition is
I1's, their identity laws are here, and associativity and congruence are those of all morphisms
(`semicategory_laws`).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeFrozenCut

open SourceStellar LocalisedStellar
open LocalisedStellar.CutWiring (litNeg litNeg_dual wirePairAt cutWirePairs_eq_map wires etaWires
  etaWires_eq_ofPairs relocate_etaWires)
open LocalisedStellar.TreeExecution (SolvableForest siteColours siteColours_le
  hasSelectedColour_siteRay rayRef_mapRays rayRef_union_even rayRef_union_odd rayRef_union_of_even
  rayRef_union_of_odd isSome_union_of_even isSome_union_of_odd isSome_mapRays contracted
  contractedStar freeCount freePortAt portRef rayRef_portRef noPartner_portRef portRef_inj
  exists_portRef_of_hasVertexAt classOf classOf_eq_iff classOf_hasVertexAt exists_eq_classOf
  eq_classOf linked_of_refs ofFamily_code ofFamily_none LinksSolved.of_refs)
open LocalisedStellar.FrozenCutStages (theta theta_solves theta_factor contractedStar_theta
  rawStar_variant_of_mutual)
open LocalisedStellar.FrozenCutCoherence (frozenCut frozenContraction_equivalent)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves exists_moves_head
  relocate_congr_located apart_of_index)

/-! ## The rays of a wiring -/

section Rays

/-- **The rays of the cut wiring** between `A^⊥` at `w` and `A` at `w'`: the star numbered by a leaf
route of `A` has its first ray at the leaf below `w`, and its second one at the leaf below `w'`,
both with the payload `X`, of opposite signs. -/
theorem rayRef_wiring {A : Formula} {w w' : SequentVertex} {q p : Nat} {x : Term signature} :
    (wiring A w w').rayRef q p = some x ↔ ∃ π, A.leafRoutes[q]? = some π ∧
      ((p = 0 ∧ x = siteRay (litNeg A π) (.address (w.1, w.2 ++ π)) X) ∨
        (p = 1 ∧ x = siteRay (!litNeg A π) (.address (w'.1, w'.2 ++ π)) X)) := by
  have hpair : ∀ π, (wirePairAt A w w' π).1 = (litNeg A π, .address (w.1, w.2 ++ π)) ∧
      (wirePairAt A w w' π).2 = (!litNeg A π, .address (w'.1, w'.2 ++ π)) := fun π => by
    unfold wirePairAt
    cases litNeg A π <;> simp
  have hends : ∀ π, A.leafRoutes[q]? = some π →
      (pairEnds (A.leafRoutes.map (wirePairAt A w w')))[2 * q]? =
          some (litNeg A π, .address (w.1, w.2 ++ π)) ∧
        (pairEnds (A.leafRoutes.map (wirePairAt A w w')))[2 * q + 1]? =
          some (!litNeg A π, .address (w'.1, w'.2 ++ π)) := fun π hπ => by
    have h := getElem?_pairEnds (A.leafRoutes.map (wirePairAt A w w')) q (wirePairAt A w w' π)
      (by rw [List.getElem?_map, hπ]; rfl)
    rwa [(hpair π).1, (hpair π).2] at h
  show (ofPairs (LocalisedStellar.CutWiring.cutWirePairs A w w')).rayRef q p = some x ↔ _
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
  have h' : ((ofPairs (LocalisedStellar.CutWiring.cutWirePairs A w w')) q).isSome := h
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
    exact ⟨(hasSelectedColour_siteRay ht).mp h.1,
      (dual_siteRay_iff ht ht').mp (Dual.mono (siteColours_le K) h)⟩
  · rintro ⟨hK, h⟩
    refine ⟨(hasSelectedColour_siteRay ht).mpr hK,
      (hasSelectedColour_siteRay ht').mpr (h.2.1 ▸ hK), ?_⟩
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
    Φ.rayRef (star q) (pos q) = some (siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) (val q))
  only : ∀ {q : Nat} {π : List Branch} {s : Bool} {k p : Nat} {t : Term signature},
    B.leafRoutes[q]? = some π → Φ.rayRef k p = some (siteRay s (.address (w.1, w.2 ++ π)) t) →
      s = (!litNeg B π) ∧ k = star q ∧ p = pos q

/-- **A member that is admissible at `B` has these rays.** -/
theorem exists_attached {Θ : Placement} (hΘ : PlacedApart Θ) (hΦ : placed Θ Φ)
    (hc : (B, w) ∈ Θ) (h : AdmissibleAt B w Φ) : Nonempty (Attached B w Φ) := by
  have key : ∀ q : Nat, ∃ r : Nat × Nat × Term signature, ∀ π, B.leafRoutes[q]? = some π →
      Φ.rayRef r.1 r.2.1 =
        some (siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) r.2.2) := by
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
  have hu := h.rays_unique hΘ hΦ hc hℓ hray (hr q π hq)
  exact ⟨hs, congrArg Prod.fst hu, congrArg Prod.snd hu⟩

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
  · rw [rayRef_union_of_even e] at h
    exact .inl ⟨a.1 / 2, by omega, h⟩
  · rw [rayRef_union_of_odd e] at h
    exact .inr ⟨a.1 / 2, by omega, h⟩

/-- **A ray with a colour of the sites `K`** of a located constellation is a ray at a site of
`K`. -/
theorem siteRay_of_selected {K : StableSite → Prop} {x : Term signature} (hx : LocatedRay S x)
    (h : HasSelectedColour (siteColours K) x) :
    ∃ (s : Bool) (ℓ : StableSite) (t : Term signature), x = siteRay s ℓ t ∧ PlainTerm t ∧ S ℓ ∧
      K ℓ := by
  rcases hx with ⟨s, ℓ, t, hℓ, ht, rfl⟩ | hp
  · exact ⟨s, ℓ, t, rfl, ht, hℓ, (hasSelectedColour_siteRay ht).mp h⟩
  · exact absurd h (PlainTerm.not_hasSelectedColour hp)

/-- **The leaf below `w'` is not a leaf below `w`**, for apart addresses. -/
theorem not_formulaSites_of_apart (hap : MLL.Apart (Below w) (Below w')) (π : List Branch) :
    ¬ formulaSites B w (.address (w'.1, w'.2 ++ π)) := fun h =>
  hap _ (formulaSites_below _ _ h) ⟨π, rfl⟩

/-- **The links of `Φ ⊎ wiring`** at the sites of `B` at `w` join the first ray of the wire of a
route with the ray of `Φ` at its leaf. -/
theorem Attached.linked (D : Attached B w Φ) (hΦ : Located S Φ)
    (hap : MLL.Apart (Below w) (Below w')) {a b : Nat × Nat} {x y : Term signature}
    (ha : (Φ.disjointUnion (wiring B w w')).rayRef a.1 a.2 = some x)
    (hb : (Φ.disjointUnion (wiring B w w')).rayRef b.1 b.2 = some y)
    (hd : Dual (siteColours (formulaSites B w)) x y) :
    ∃ q π, B.leafRoutes[q]? = some π ∧
      ((a = (2 * D.star q, D.pos q) ∧ b = (2 * q + 1, 0) ∧
          x = siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) (D.val q) ∧
          y = siteRay (litNeg B π) (.address (w.1, w.2 ++ π)) X) ∨
        (b = (2 * D.star q, D.pos q) ∧ a = (2 * q + 1, 0) ∧
          y = siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) (D.val q) ∧
          x = siteRay (litNeg B π) (.address (w.1, w.2 ++ π)) X)) := by
  -- a ray of `Φ` at a leaf of `B`, linked with a ray of the wiring
  have main : ∀ {a b : Nat × Nat} {x y : Term signature} {i q : Nat}, a.1 = 2 * i →
      Φ.rayRef i a.2 = some x → b.1 = 2 * q + 1 → (wiring B w w').rayRef q b.2 = some y →
      Dual (siteColours (formulaSites B w)) x y →
      ∃ π, B.leafRoutes[q]? = some π ∧ a = (2 * D.star q, D.pos q) ∧ b = (2 * q + 1, 0) ∧
          x = siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) (D.val q) ∧
          y = siteRay (litNeg B π) (.address (w.1, w.2 ++ π)) X := by
    intro a b x y i q ha₁ hx hb₁ hy hd
    obtain ⟨π, hπ, ⟨hp, rfl⟩ | ⟨-, rfl⟩⟩ := rayRef_wiring.mp hy
    · obtain ⟨s, ℓ, t, rfl, ht, -, -⟩ := siteRay_of_selected (hΦ _ _ _ hx) hd.1
      obtain ⟨-, -, rfl, -⟩ := (dual_siteColours_iff ht plainTerm_X).mp hd
      obtain ⟨rfl, hk, hp'⟩ := D.only hπ hx
      have hv := D.ray hπ
      rw [← hk, ← hp', hx] at hv
      exact ⟨π, hπ, Prod.ext (by rw [ha₁, hk]) hp', Prod.ext hb₁ hp, Option.some.inj hv, rfl⟩
    · exact absurd ((hasSelectedColour_siteRay plainTerm_X).mp hd.2.1)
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
      · exact absurd ((hasSelectedColour_siteRay plainTerm_X).mp hd.2.1)
          (not_formulaSites_of_apart hap π')
    · exact absurd ((hasSelectedColour_siteRay plainTerm_X).mp hd.1)
        (not_formulaSites_of_apart hap π)

/-- **The link of a wire**: its first ray with the ray of `Φ` at the leaf. -/
theorem Attached.dual (D : Attached B w Φ) (hΦ : Located S Φ) {q : Nat} {π : List Branch}
    (hπ : B.leafRoutes[q]? = some π) :
    (Φ.disjointUnion (wiring B w w')).rayRef (2 * D.star q) (D.pos q) =
        some (siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) (D.val q)) ∧
      (Φ.disjointUnion (wiring B w w')).rayRef (2 * q + 1) 0 =
        some (siteRay (litNeg B π) (.address (w.1, w.2 ++ π)) X) ∧
      PlainTerm (D.val q) ∧
      Dual (siteColours (formulaSites B w))
        (siteRay (!litNeg B π) (.address (w.1, w.2 ++ π)) (D.val q))
        (siteRay (litNeg B π) (.address (w.1, w.2 ++ π)) X) := by
  have hv : PlainTerm (D.val q) := (hΦ.rayRef_siteRay (D.ray hπ)).1
  refine ⟨by rw [rayRef_union_even]; exact D.ray hπ, ?_, hv, ?_⟩
  · rw [rayRef_union_odd]
    exact rayRef_wiring.mpr ⟨π, hπ, .inl ⟨rfl, rfl⟩⟩
  · exact (dual_siteColours_iff hv plainTerm_X).mpr
      ⟨formulaSites_of_route B w (List.mem_of_getElem? hπ), rfl, rfl, (unifiable_X _).symm⟩

end Attached

/-! ## The contraction of `Φ ⊎ wiring` -/

/-- **A constellation is the family of its stars**, numbered by their occurrences. -/
theorem ofFamily_occurrences {σ : Signature} (Ψ : RawConstellation σ) :
    RawConstellation.ofFamily (fun o : Ψ.Occurrence => o.val) Ψ.starAt = Ψ := by
  funext k
  by_cases h : (Ψ k).isSome
  · rw [ofFamily_code (code := fun o : Ψ.Occurrence => o.val) (star := Ψ.starAt)
      (fun _ _ e => Subtype.ext e) ⟨k, h⟩]
    exact Option.some_get h
  · rw [ofFamily_none (code := fun o : Ψ.Occurrence => o.val) (k := k)
      fun o (e : o.val = k) => h (e ▸ o.property)]
    exact (Option.not_isSome_iff_eq_none.mp h).symm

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
    (hap : MLL.Apart (Below w) (Below w')) :
    (Φ.disjointUnion (wiring B w w')).LinksSolvedBySubstitutions (siteColours (formulaSites B w))
      D.solution :=
  LinksSolved.of_refs fun a b x y hx hy hd => by
    obtain ⟨q, π, hπ, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ := D.linked hΦ hap hx hy hd
    all_goals
      have hv := (D.dual (w' := w') hΦ hπ).2.2.1
      simp only [D.solution_even, D.solution_odd]
      rw [subst_underlying_siteRay _ _ _ hv, subst_underlying_siteRay _ _ _ plainTerm_X,
        Term.subst_var]
      rfl

/-- **Linked stars have one owner.** -/
theorem Attached.owner_eq_of_reach (D : Attached B w Φ) (hΦ : Located S Φ)
    (hap : MLL.Apart (Below w) (Below w')) {i j : Nat}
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
    rw [isSome_union_of_odd e, show (2 * q + 1) / 2 = q by omega] at hn
    obtain ⟨π, hπ⟩ := exists_route_of_wiring hn
    obtain ⟨h₁, h₂, -, hd⟩ := D.dual (w' := w') hΦ hπ
    exact RawConstellation.LinkReach.single (linked_of_refs (a := (2 * q + 1, 0))
      (b := (2 * D.star q, D.pos q)) h₂ h₁ hd.symm)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The class of a star of `Φ` contracts to the star, relocated.** The free rays of the class of
the star `i` of `Φ` in `Φ ⊎ wiring` are the rays of `i` off the leaves of `B` at `w`, and, for each
leaf that `i` holds, the second ray of its wire, at the leaf below `w'`. Under the principal
solution they are the rays of `i`, relocated, under one substitution; and the explicit solution
gives a substitution back. -/
theorem Attached.star_variant (D : Attached B w Φ) (hΦ : Located S Φ)
    (hap : MLL.Apart (Below w) (Below w'))
    (H : SolvableForest (Φ.disjointUnion (wiring B w w')) (siteColours (formulaSites B w)) N)
    (hmove : ρ.MovesBelow w w') (hfix : ∀ ℓ, S ℓ → ¬ formulaSites B w ℓ → ρ.map ℓ = ℓ) {i : Nat}
    (hi : ((Φ.disjointUnion (wiring B w w')) (2 * i)).isSome) {st : RawStar signature}
    (hst : ρ.relocate Φ i = some st) :
    (contractedStar hMGU (classOf H ⟨2 * i, hi⟩)).Variant st := by
  let d := classOf H ⟨2 * i, hi⟩
  let θ := theta hMGU H (2 * i)
  -- the positions of the star, and of the relocated one
  have hrel : ∀ p, (ρ.relocate Φ).rayRef i p = (Φ.rayRef i p).map ρ.ray := fun p =>
    rayRef_mapRays _ _ _ _
  have hst' : ∀ p, (ρ.relocate Φ).rayRef i p =
      if h : p < st.1 then some (st.2 ⟨p, h⟩) else none :=
    LocalisedStellar.TreeExecution.rayRef_of_eq hst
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
  have hport : ∀ g : Fin (freeCount d), (portRef d g).1 = 2 * i ∨
      ∃ q π, B.leafRoutes[q]? = some π ∧ portRef d g = (2 * q + 1, 1) ∧ D.star q = i := by
    intro g
    have hocc : ((Φ.disjointUnion (wiring B w w')) (portRef d g).1).isSome :=
      d.onRaw.presentation.map.vertexDefined _
    have hcl : classOf H ⟨(portRef d g).1, hocc⟩ = d :=
      (eq_classOf H (d := d) (o := ⟨(portRef d g).1, hocc⟩)
        ⟨presentedDiagramOver d.onRaw, d.onRaw_class, (freePortAt d g).val.vertex, rfl⟩).symm
    have hown : D.owner (portRef d g).1 = i := by
      have := D.owner_eq_of_reach hΦ hap ((classOf_eq_iff H _ _).mp hcl)
      rwa [D.owner_even] at this
    rcases rayRef_union_wiring (rayRef_portRef d g) with ⟨j, hj, -⟩ | ⟨q, hq, hx⟩
    · rw [hj, D.owner_even] at hown
      exact .inl (by rw [hj, hown])
    · rw [hq, D.owner_odd] at hown
      obtain ⟨π, hπ, ⟨hp, -⟩ | ⟨hp, -⟩⟩ := rayRef_wiring.mp hx
      · exfalso
        obtain ⟨h₁, h₂, -, hd⟩ := D.dual (w' := w') hΦ hπ
        have e : portRef d g = (2 * q + 1, 0) := Prod.ext hq hp
        exact noPartner_portRef d g (b := (2 * D.star q, D.pos q)) (by rw [e]; exact h₂) h₁ hd.symm
      · exact .inr ⟨q, π, hπ, Prod.ext hq hp, hown⟩
  -- the position of the star that a free port stands for
  let G : Fin (freeCount d) → Nat := fun g =>
    if (portRef d g).1 % 2 = 0 then (portRef d g).2 else D.pos ((portRef d g).1 / 2)
  have hGe : ∀ g, (portRef d g).1 = 2 * i → G g = (portRef d g).2 := fun g h => by
    show (if _ then _ else _) = _
    rw [ite_eq_left (by omega)]
  have hGo : ∀ g q, portRef d g = (2 * q + 1, 1) → G g = D.pos q := fun g q h => by
    show (if _ then _ else _) = _
    rw [h, ite_eq_right (by omega)]
    show D.pos ((2 * q + 1) / 2) = _
    rw [show (2 * q + 1) / 2 = q by omega]
  -- the ray at that position, and the ray of the class there
  have hG : ∀ g, ∃ x, Φ.rayRef i (G g) = some x ∧
      (contractedStar hMGU d).2 g = Term.subst θ (ρ.ray x) := by
    intro g
    rcases hport g with he | ⟨q, π, hπ, he, hq⟩
    · have hx := rayRef_portRef d g
      rw [he, rayRef_union_even, ← hGe g he] at hx
      refine ⟨_, hx, ?_⟩
      have hx' : (Φ.disjointUnion (wiring B w w')).rayRef (portRef d g).1 (portRef d g).2 =
          some _ := rayRef_portRef d g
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
            exact noPartner_portRef d g hx' (b := (2 * q + 1, 0)) h₂ hd
          · rw [hfix ℓ hℓ hB]
        · exact ρ.ray_plain hp
      rw [hfixed, contractedStar_theta hMGU H d g hx', he]
    · rw [hGo g q he]
      refine ⟨_, hq ▸ D.ray hπ, ?_⟩
      obtain ⟨h₁, h₂, hv, hd⟩ := D.dual (w' := w') hΦ hπ
      have hy : (Φ.disjointUnion (wiring B w w')).rayRef (portRef d g).1 (portRef d g).2 =
          some (siteRay (!litNeg B π) (.address (w'.1, w'.2 ++ π)) X) := by
        rw [he, rayRef_union_odd]
        exact rayRef_wiring.mpr ⟨π, hπ, .inr ⟨rfl, rfl⟩⟩
      have hθ := subst_underlying_siteRay_inj hv plainTerm_X
        (theta_solves hMGU H (a := (2 * D.star q, D.pos q)) (b := (2 * q + 1, 0)) h₁ h₂ hd)
      rw [contractedStar_theta hMGU H d g hy, he, relocate_siteRay, hmove π]
      show siteRay _ _ (Term.subst (theta hMGU H (2 * q + 1)) X) =
        siteRay _ _ (Term.subst θ (D.val q))
      rw [← hθ]
      show siteRay _ _ (Term.subst (theta hMGU H (2 * D.star q)) (D.val q)) = _
      rw [hq]
  -- the correspondence of the rays
  let F : Fin (freeCount d) → Fin st.1 := fun g =>
    ⟨G g, (hpos (Classical.choose_spec (hG g)).1).1⟩
  have hF : ∀ g, (contractedStar hMGU d).2 g = Term.subst θ (st.2 (F g)) := by
    intro g
    obtain ⟨hx, hc⟩ := Classical.choose_spec (hG g)
    rw [hc, ← (hpos hx).2]
  have hlink : ∀ g q π, B.leafRoutes[q]? = some π → portRef d g ≠ (2 * D.star q, D.pos q) := by
    intro g q π hπ e
    obtain ⟨h₁, h₂, -, hd⟩ := D.dual (w' := w') hΦ hπ
    exact noPartner_portRef d g (b := (2 * q + 1, 0)) (by rw [e]; exact h₁) h₂ hd
  have hinj : Function.Injective F := by
    intro g g' e
    have e' : G g = G g' := congrArg Fin.val e
    refine Fin.ext (portRef_inj H ?_).2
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
          some (siteRay (!litNeg B π) (.address (w'.1, w'.2 ++ π)) X) := by
        rw [rayRef_union_odd]
        exact rayRef_wiring.mpr ⟨π, hπ, .inr ⟨rfl, rfl⟩⟩
      have hno : ∀ (b : Nat × Nat) (z : Term signature),
          (Φ.disjointUnion (wiring B w w')).rayRef b.1 b.2 = some z →
            ¬ Dual (siteColours (formulaSites B w))
              (siteRay (!litNeg B π) (.address (w'.1, w'.2 ++ π)) X) z := fun _ _ _ hd =>
        not_formulaSites_of_apart hap π ((hasSelectedColour_siteRay plainTerm_X).mp hd.1)
      have hocc := RawConstellation.isSome_of_rayRef hy
      have hcl : classOf H ⟨2 * q + 1, hocc⟩ = d := by
        refine (classOf_eq_iff H _ _).mpr ?_
        have := D.reach_owner hΦ hocc
        rwa [D.owner_odd, hq] at this
      have hv : d.HasVertexAt (2 * q + 1) := hcl ▸ classOf_hasVertexAt H ⟨2 * q + 1, hocc⟩
      obtain ⟨g, hg⟩ := exists_portRef_of_hasVertexAt H (a := (2 * q + 1, 1)) hy hv hno
      exact ⟨g, Fin.ext ((hGo g q hg).trans hqp)⟩
    · have hno : ∀ (b : Nat × Nat) (z : Term signature),
          (Φ.disjointUnion (wiring B w w')).rayRef b.1 b.2 = some z →
            ¬ Dual (siteColours (formulaSites B w)) x z := by
        intro b z hz hd
        have hx' : (Φ.disjointUnion (wiring B w w')).rayRef (2 * i) p.val = some x := by
          rw [rayRef_union_even]
          exact hx
        obtain ⟨q, π, hπ, ⟨ha, -, -, -⟩ | ⟨-, ha, -, -⟩⟩ :=
          D.linked hΦ hap (a := (2 * i, p.val)) hx' hz hd
        · have h₁ := (Prod.mk.inj ha).1
          exact hatt ⟨q, π, hπ, by omega, (Prod.mk.inj ha).2.symm⟩
        · have h₁ := (Prod.mk.inj ha).1
          omega
      have hx' : (Φ.disjointUnion (wiring B w w')).rayRef (2 * i) p.val = some x := by
        rw [rayRef_union_even]
        exact hx
      obtain ⟨g, hg⟩ := exists_portRef_of_hasVertexAt H (a := (2 * i, p.val)) hx'
        (classOf_hasVertexAt H ⟨2 * i, hi⟩) hno
      refine ⟨g, Fin.ext ?_⟩
      show G g = p.val
      rw [hGe g (by rw [hg]), hg]
  let π : IndexBijection (Fin (freeCount d)) (Fin st.1) := IndexBijection.ofBijective F hinj hsurj
  -- the two substitutions
  obtain ⟨τ, hτ⟩ := theta_factor hMGU H (D.solution_solves hΦ hap) ⟨2 * i, hi⟩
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
  exact rawStar_variant_of_mutual (a := fun g : Fin (freeCount d) => (contractedStar hMGU d).2 g)
    (b := st.2) π h h'

/-- **The star of `Φ` that owns a star of `Φ ⊎ wiring` occurs.** -/
theorem Attached.owner_occurs (D : Attached B w Φ) {n : Nat}
    (hn : ((Φ.disjointUnion (wiring B w w')) n).isSome) : (Φ (D.owner n)).isSome := by
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i := ⟨n / 2, by omega⟩
    rw [isSome_union_of_even e, show 2 * i / 2 = i by omega] at hn
    rwa [D.owner_even]
  · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    rw [isSome_union_of_odd e, show (2 * q + 1) / 2 = q by omega] at hn
    obtain ⟨π, hπ⟩ := exists_route_of_wiring hn
    rw [D.owner_odd]
    exact RawConstellation.isSome_of_rayRef (D.ray hπ)

/-- **The contraction of `Φ ⊎ wiring`** at the leaves of `B` at `w` is `Φ`, relocated. Its classes
are the stars of `Φ` (each with the wires of the leaves that it holds). -/
theorem Attached.contracted_equivalent (D : Attached B w Φ) (hΦ : Located S Φ)
    (hap : MLL.Apart (Below w) (Below w'))
    (H : SolvableForest (Φ.disjointUnion (wiring B w w')) (siteColours (formulaSites B w)) N)
    (hmove : ρ.MovesBelow w w') (hfix : ∀ ℓ, S ℓ → ¬ formulaSites B w ℓ → ρ.map ℓ = ℓ) :
    (contracted hMGU (Φ.disjointUnion (wiring B w w'))
      (siteColours (formulaSites B w))).PresentationEquivalent (ρ.relocate Φ) := by
  have hocc : ∀ o : (ρ.relocate Φ).Occurrence,
      ((Φ.disjointUnion (wiring B w w')) (2 * o.val)).isSome := fun o => by
    have h : (Φ o.val).isSome := (isSome_mapRays ρ.ray Φ o.val).symm.trans o.property
    rwa [isSome_union_of_even (by omega), show 2 * o.val / 2 = o.val by omega]
  let f : (ρ.relocate Φ).Occurrence → RayInjectiveCorrectSaturatedDiagram
      (quotientOfRaw (Φ.disjointUnion (wiring B w w'))) (siteColours (formulaSites B w)) :=
    fun o => classOf H ⟨2 * o.val, hocc o⟩
  have hinj : Function.Injective f := fun o o' e => Subtype.ext (by
    have := D.owner_eq_of_reach hΦ hap ((classOf_eq_iff H _ _).mp e)
    rwa [D.owner_even, D.owner_even] at this)
  have hsurj : ∀ d, ∃ o, f o = d := by
    intro d
    obtain ⟨o, rfl⟩ := exists_eq_classOf H d
    have ho : (ρ.relocate Φ (D.owner o.val)).isSome :=
      (isSome_mapRays ρ.ray Φ (D.owner o.val)).trans (D.owner_occurs o.property)
    exact ⟨⟨D.owner o.val, ho⟩,
      ((classOf_eq_iff H o ⟨2 * D.owner o.val, hocc ⟨D.owner o.val, ho⟩⟩).mpr
        (D.reach_owner hΦ o.property)).symm⟩
  let b := IndexBijection.ofBijective f hinj hsurj
  have e : (contracted hMGU (Φ.disjointUnion (wiring B w w'))
      (siteColours (formulaSites B w))).PresentationEquivalent (RawConstellation.ofFamily
        (fun o : (ρ.relocate Φ).Occurrence => o.val) (ρ.relocate Φ).starAt) := by
    refine ⟨RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
      (fun _ _ h => Subtype.ext h) b.symm fun d => ?_⟩
    have hv := D.star_variant hMGU hΦ hap H hmove hfix (hocc (b.backward d))
      (st := (ρ.relocate Φ).starAt (b.backward d)) (Option.some_get (b.backward d).property).symm
    have hd : classOf H ⟨2 * (b.backward d).val, hocc (b.backward d)⟩ = d := b.rightInv d
    rw [hd] at hv
    exact hv
  rwa [ofFamily_occurrences] at e

/-- **A relocation that keeps a placement keeps its sites.** -/
theorem map_eq_of_moves_self {Γ : Placement} (h : Moves ρ Γ Γ) {ℓ : StableSite}
    (hℓ : placedSites Γ ℓ) : ρ.map ℓ = ℓ := by
  have key : ∀ {Θ Θ' : Placement}, Moves ρ Θ Θ' → Θ = Θ' → placedSites Θ ℓ → ρ.map ℓ = ℓ := by
    intro Θ Θ' h
    induction h with
    | nil => exact fun _ ⟨c, hc, _⟩ => absurd hc List.not_mem_nil
    | cons C hw t ih =>
        intro e hℓ
        obtain ⟨e₁, e₂⟩ := List.cons.inj e
        have hw' := (Prod.mk.inj e₁).2
        subst hw'
        rw [placedSites_cons] at hℓ
        rcases hℓ with hℓ | hℓ
        · obtain ⟨π, -, rfl⟩ := (formulaSites_iff_route C _).mp hℓ
          exact hw π
        · exact ih e₂ hℓ
  exact key h rfl hℓ

/-- **Cutting a member with wires relocates it.** Let `Φ` be a member of `⊢ B, Γ`, with `B` at `w`,
admissible at `B`, and `w'` an address apart from `w` and from `Γ`. The frozen cut of `Φ` with the
wiring from `B` at `w` to `B` at `w'` is `Φ`, with `B` relocated from `w` to `w'` and `Γ` kept, as a
presentation: nothing is frozen. -/
theorem frozenCut_wiring_equivalent {Γ : Placement} (hap : PlacedApart ((B, w) :: (B, w') :: Γ))
    (hΦ : placed ((B, w) :: Γ) Φ) (hB : AdmissibleAt B w Φ)
    (hρ : Moves ρ ((B, w) :: Γ) ((B, w') :: Γ)) :
    (frozenCut hMGU (formulaSites B w) Φ (wiring B w w')).PresentationEquivalent
      (ρ.relocate Φ) := by
  have hΦap : PlacedApart ((B, w) :: Γ) := placedApart_of_snd_sublist (by
    simp only [List.map_cons]
    exact .cons_cons w (.cons w' (List.Sublist.refl _))) hap
  have hΨap : PlacedApart ((B.dual, w) :: [(B, w')]) := placedApart_of_snd_sublist (by
    simp only [List.map_cons, List.map_nil]
    exact .cons_cons w (.cons_cons w' (List.nil_sublist _))) hap
  have hΓap : PlacedApart (Γ ++ [(B, w')]) :=
    placedApart_perm (List.perm_append_singleton (B, w') Γ).symm hap.tail
  have hww' : MLL.Apart (Below w) (Below w') := hap.head (B, w') List.mem_cons_self
  obtain ⟨D⟩ := exists_attached hΦap hΦ List.mem_cons_self hB
  obtain ⟨N, H⟩ := cut_solvableForest hMGU hΦap hΨap hΓap hΦ (placed_wiring hap)
  cases hρ with
  | cons _ hmove hΓ =>
    have hfix : ∀ ℓ, placedSites ((B, w) :: Γ) ℓ → ¬ formulaSites B w ℓ → ρ.map ℓ = ℓ := by
      intro ℓ hℓ hn
      rw [placedSites_cons] at hℓ
      exact map_eq_of_moves_self hΓ (hℓ.resolve_left hn)
    obtain ⟨e⟩ := D.contracted_equivalent hMGU hΦ.1.2 hww' H hmove hfix
    have e' := LocalisedStellar.FrozenCutChecks.freeze_equiv (formulaSites B w) e
    have hloc : Located (placedSites ((B, w') :: Γ)) (ρ.relocate Φ) :=
      (Moves.placed_iff (.cons B hmove hΓ)).mpr hΦ |>.1.2
    rw [LocalisedStellar.FrozenCutChecks.freeze_eq_self (L := placedSites ((B, w') :: Γ))
      (fun ℓ h ⟨c, hc, hℓ⟩ => hap.head c hc ℓ (formulaSites_below _ _ h)
        (formulaSites_below _ _ hℓ)) hloc] at e'
    exact ⟨e'⟩

end Contract

/-! ## The identity's wires are a wiring -/

section Swap

/-- **Lists of binary stars with the same stars, up to the order of their rays**, give equivalent
presentations. -/
theorem ofPairs_map_equivalent {α : Type} {f g : α → SignedSite × SignedSite} : ∀ {l : List α},
    (∀ x ∈ l, g x = f x ∨ g x = ((f x).2, (f x).1)) →
      (ofPairs (l.map f)).PresentationEquivalent (ofPairs (l.map g))
  | [], _ => ⟨RawConstellation.PresentationEquiv.refl _⟩
  | x :: l, h => by
      obtain ⟨t⟩ := ofPairs_map_equivalent (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
      obtain ⟨e⟩ : (ofPairs [f x]).PresentationEquivalent (ofPairs [g x]) := by
        rcases h x List.mem_cons_self with e | e
        · rw [e]
          exact ⟨RawConstellation.PresentationEquiv.refl _⟩
        · rw [e]
          exact ofPairs_swap_head (f x) []
      exact ⟨(ofPairsAppend [f x] (l.map f)).trans
        ((e.disjointUnion t).trans (ofPairsAppend [g x] (l.map g)).symm)⟩

/-- **The wires of a formula, along its leaf routes.** -/
theorem wires_eq_map : ∀ (C : Formula) (v v' : SequentVertex),
    wires C v v' = C.leafRoutes.map fun π => if litNeg C π then
      ((v'.1, v'.2 ++ π), (v.1, v.2 ++ π)) else ((v.1, v.2 ++ π), (v'.1, v'.2 ++ π))
  | .atom _, v, v' => by simp [wires, Formula.leafRoutes, litNeg]
  | .negAtom _, v, v' => by simp [wires, Formula.leafRoutes, litNeg]
  | .tensor a b, v, v' => by
      simp only [wires, Formula.leafRoutes, List.map_append, List.map_map]
      rw [wires_eq_map a, wires_eq_map b]
      congr 1
      · refine List.map_congr_left fun π _ => ?_
        simp only [Function.comp, child, List.append_assoc, List.cons_append, List.nil_append]
        rfl
      · refine List.map_congr_left fun π _ => ?_
        simp only [Function.comp, child, List.append_assoc, List.cons_append, List.nil_append]
        rfl
  | .par a b, v, v' => by
      simp only [wires, Formula.leafRoutes, List.map_append, List.map_map]
      rw [wires_eq_map a, wires_eq_map b]
      congr 1
      · refine List.map_congr_left fun π _ => ?_
        simp only [Function.comp, child, List.append_assoc, List.cons_append, List.nil_append]
        rfl
      · refine List.map_congr_left fun π _ => ?_
        simp only [Function.comp, child, List.append_assoc, List.cons_append, List.nil_append]
        rfl

/-- **The wires of `⊢ C, C^⊥`** at `v` and `v'` are the wiring of `C` from `v'` to `v`. -/
theorem etaWires_equivalent_wiring (C : Formula) (v v' : SequentVertex) :
    (etaWires C v v').PresentationEquivalent (wiring C v' v) := by
  rw [etaWires_eq_ofPairs, wires_eq_map, List.map_map]
  show (ofPairs _).PresentationEquivalent (ofPairs (LocalisedStellar.CutWiring.cutWirePairs C v' v))
  rw [← cutWirePairs_eq_map]
  refine ofPairs_map_equivalent fun π _ => ?_
  simp only [Function.comp, oneLinkPair, wirePairAt]
  cases litNeg C π
  · exact .inr rfl
  · exact .inl rfl

/-- **The wiring of the dual** is the wiring, read from the other end. -/
theorem wiring_dual_equivalent (A : Formula) (w w' : SequentVertex) :
    (wiring A.dual w' w).PresentationEquivalent (wiring A w w') := by
  show (ofPairs (LocalisedStellar.CutWiring.cutWirePairs A.dual w' w)).PresentationEquivalent
    (ofPairs (LocalisedStellar.CutWiring.cutWirePairs A w w'))
  rw [← cutWirePairs_eq_map, ← cutWirePairs_eq_map, Formula.leafRoutes_dual]
  refine ofPairs_map_equivalent fun π hπ => .inr ?_
  unfold wirePairAt
  rw [litNeg_dual A hπ]
  cases litNeg A π <;> rfl

/-- **The canonical identity of `B`** at `b'` and `c` is the wiring of `B` from `b'` to `c`. -/
theorem canonicalIdentity_equivalent_wiring (B : Formula) (b' c : SequentVertex) :
    (etaWires B.dual b' c).PresentationEquivalent (wiring B b' c) := by
  obtain ⟨e⟩ := etaWires_equivalent_wiring B.dual b' c
  obtain ⟨e'⟩ := wiring_dual_equivalent B b' c
  exact ⟨e.trans e'⟩

end Swap

/-! ## The identity laws on admissible morphisms -/

section Laws

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {a a₀ a₁ b b' c : SequentVertex} {f : RawConstellation signature}
  {ρ : SiteRelocation}

/-- **The left law**: the composite of a morphism that is admissible at its output with the
canonical identity is the morphism, with its output relocated, as a presentation. -/
theorem wiredCut_canonicalIdentity_left
    (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)]) (hf : IsMorphism A B a b f)
    (hB : AdmissibleAt B b f) (hρ : Moves ρ [(A.dual, a), (B, b)] [(A.dual, a), (B, c)]) :
    (wiredCut hMGU B b b' f (etaWires B.dual b' c)).PresentationEquivalent (ρ.relocate f) := by
  have hf' : placed ((B, b) :: [(A.dual, a)]) f := placed_perm (List.Perm.swap _ _ _) hf.mem
  -- the addresses of the two cuts
  have hap₁ : PlacedApart ((B, b) :: (B, b') :: [(A.dual, a)]) := placedApart_of_snd_perm
    (hap.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
    ((List.Perm.swap b a [b']).trans ((List.Perm.swap b' a []).cons b))
  have hap₂ : PlacedApart ((B, b') :: (B, c) :: [(A.dual, a)]) := placedApart_of_snd_perm
    (hap.sublist (.cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))))
    ((List.Perm.swap b' a [c]).trans ((List.Perm.swap c a []).cons b'))
  -- the two relocations
  obtain ⟨ρ₁, h₁⟩ := exists_moves_head (C := B) (w := b) (w' := b') (Γ := [(A.dual, a)])
    (hap₁.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))) hap₁.tail
  obtain ⟨ρ₂, h₂⟩ := exists_moves_head (C := B) (w := b') (w' := c) (Γ := [(A.dual, a)])
    (hap₂.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))) hap₂.tail
  have hρ' : Moves ρ [(B, b), (A.dual, a)] [(B, c), (A.dual, a)] :=
    .cons B (movesBelow_of_moves_pair hρ).2 (.cons _ (movesBelow_of_moves_pair hρ).1 .nil)
  -- the first cut, and the second
  have hf₁ : placed ((B, b') :: [(A.dual, a)]) (ρ₁.relocate f) := h₁.placed_iff.mpr hf'
  have hB₁ : AdmissibleAt B b' (ρ₁.relocate f) :=
    (admissibleAt_relocate hf.mem.1.2 (movesBelow_of_moves_pair h₁).1).mpr hB
  obtain ⟨e₁⟩ := frozenCut_wiring_equivalent hMGU hap₁ hf' hB h₁
  obtain ⟨e₂⟩ := frozenCut_wiring_equivalent hMGU hap₂ hf₁ hB₁ h₂
  obtain ⟨e⟩ := frozenCut_congr hMGU (L := formulaSites B b') ⟨e₁⟩
    (canonicalIdentity_equivalent_wiring B b' c)
  have hrel : ρ₂.relocate (ρ₁.relocate f) = ρ.relocate f := by
    rw [SiteRelocation.relocate_comp]
    exact relocate_congr_located hf'.1.2 (h₁.map_eq h₂ hρ')
  rw [hrel] at e₂
  exact ⟨e.trans e₂⟩

/-- **The right law**: the composite of the canonical identity with a morphism that is admissible at
its input is the morphism, with its input relocated, as a presentation. -/
theorem wiredCut_canonicalIdentity_right
    (hap : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)]) (hf : IsMorphism A B a b f)
    (hA : AdmissibleAt A.dual a f) (hρ : Moves ρ [(A.dual, a), (B, b)] [(A.dual, a₀), (B, b)]) :
    (wiredCut hMGU A a₁ a (etaWires A.dual a₀ a₁) f).PresentationEquivalent (ρ.relocate f) := by
  have hid : IsAdmissible A A a₀ a₁ (etaWires A.dual a₀ a₁) :=
    canonicalIdentity_isAdmissible A (hap.head (A, a₁) List.mem_cons_self)
  have hid' : placed ((A, a₁) :: [(A.dual, a₀)]) (etaWires A.dual a₀ a₁) :=
    placed_perm (List.Perm.swap _ _ _) hid.morphism.mem
  -- the addresses of the two cuts
  have hap₁ : PlacedApart ((A, a₁) :: (A, a) :: [(A.dual, a₀)]) := placedApart_of_snd_perm
    (hap.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))))
    ((List.Perm.swap a₁ a₀ [a]).trans ((List.Perm.swap a a₀ []).cons a₁))
  have hap₂ : PlacedApart ((A.dual, a) :: (A.dual, a₀) :: [(B, b)]) := placedApart_of_snd_perm
    (hap.sublist (.cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))))
    (List.Perm.swap a a₀ [b])
  -- the first cut relocates the identity
  obtain ⟨σ, hσ⟩ := exists_moves_head (C := A) (w := a₁) (w' := a) (Γ := [(A.dual, a₀)])
    (hap₁.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))) hap₁.tail
  obtain ⟨e₁⟩ := frozenCut_wiring_equivalent hMGU hap₁ hid' hid.output hσ
  rw [relocate_etaWires A.dual (movesBelow_of_moves_pair hσ).2
    (movesBelow_of_moves_pair hσ).1] at e₁
  -- the second cut, commuted, relocates the morphism
  obtain ⟨e₂⟩ := frozenCut_congr hMGU (L := formulaSites A a) ⟨e₁⟩
    ⟨RawConstellation.PresentationEquiv.refl f⟩
  obtain ⟨e₃⟩ := frozenContraction_equivalent hMGU (L := formulaSites A a)
    ⟨RawConstellation.disjointUnion_comm (etaWires A.dual a₀ a) f⟩
  obtain ⟨e₄⟩ := frozenCut_congr hMGU (L := formulaSites A a)
    ⟨RawConstellation.PresentationEquiv.refl f⟩ (etaWires_equivalent_wiring A.dual a₀ a)
  obtain ⟨e₅⟩ := frozenCut_wiring_equivalent hMGU hap₂ hf.mem hA hρ
  rw [formulaSites_dual] at e₅
  exact ⟨((e₂.trans e₃).trans e₄).trans e₅⟩

end Laws

/-! ## The characterisations (I3) -/

section Characterisation

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {a a₀ a₁ b b' c : SequentVertex} {f : RawConstellation signature}

/-- **I3, the left law characterised**: a morphism is left-invariant under the canonical identity
exactly when it is admissible at its output. The equation of the left side is up to
`PlainSiteEquivalent`; by the left law it then holds up to presentation. -/
theorem leftInvariant_iff (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)])
    (hf : IsMorphism A B a b f) : IsLeftInvariant hMGU A B a b b' c f ↔ AdmissibleAt B b f := by
  refine ⟨fixed_point_admissible_left hMGU hap hf, fun hB => ?_⟩
  obtain ⟨ρ, h⟩ := exists_moves_head (C := B) (w := b) (w' := c) (Γ := [(A.dual, a)])
    (placedApart_of_snd_perm hf.apart (List.Perm.swap b a []))
    (placedApart_of_snd_perm
      (hap.sublist (.cons_cons _ (.cons _ (.cons _ (.cons_cons _ .slnil)))))
      (List.Perm.swap c a []))
  have hρ : Moves ρ [(A.dual, a), (B, b)] [(A.dual, a), (B, c)] :=
    .cons _ (movesBelow_of_moves_pair h).2 (.cons B (movesBelow_of_moves_pair h).1 .nil)
  exact ⟨ρ, hρ,
    PlainSiteEquivalent.of_equivalent (wiredCut_canonicalIdentity_left hMGU hap hf hB hρ)⟩

/-- **I3, the right law characterised**: a morphism is right-invariant under the canonical identity
exactly when it is admissible at its input. -/
theorem rightInvariant_iff (hap : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)])
    (hf : IsMorphism A B a b f) :
    IsRightInvariant hMGU A B a₀ a₁ a b f ↔ AdmissibleAt A.dual a f := by
  refine ⟨fixed_point_admissible_right hMGU hap hf, fun hA => ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_moves_head (C := A.dual) (w := a) (w' := a₀) (Γ := [(B, b)]) hf.apart
    (hap.sublist (.cons_cons _ (.cons _ (.cons _ (.cons_cons _ .slnil)))))
  exact ⟨ρ, hρ,
    PlainSiteEquivalent.of_equivalent (wiredCut_canonicalIdentity_right hMGU hap hf hA hρ)⟩

/-- **I3, on both sides**: a morphism is admissible exactly when it is left-invariant and
right-invariant. -/
theorem isAdmissible_iff_invariant
    (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (B, c)])
    (hap' : PlacedApart [(A.dual, a₀), (A, a₁), (A.dual, a), (B, b)]) (hf : IsMorphism A B a b f) :
    IsAdmissible A B a b f ↔
      IsLeftInvariant hMGU A B a b b' c f ∧ IsRightInvariant hMGU A B a₀ a₁ a b f :=
  ⟨fun h => ⟨(leftInvariant_iff hMGU hap hf).mpr h.output,
      (rightInvariant_iff hMGU hap' hf).mpr h.input⟩,
    fun h => fixed_point_admissible hMGU hap hap' hf h.1 h.2⟩

/-- **The canonical identity is a left identity at `B`** exactly when every morphism into `B` is
admissible at its output. -/
theorem canonicalIdentity_isLeftIdentity_iff (hbc : MLL.Apart (Below b') (Below c)) :
    IsLeftIdentity hMGU B b' c (etaWires B.dual b' c) ↔
      ∀ {A : Formula} {a b : SequentVertex} {f : RawConstellation signature},
        IsMorphism A B a b f → AdmissibleAt B b f :=
  ⟨fun hu _ _ _ _ hf => hu.admissibleAt hMGU hf,
    fun h => ⟨canonicalIdentity_isMorphism B hbc,
      fun hap hf => (leftInvariant_iff hMGU hap hf).mpr (h hf)⟩⟩

/-- **The canonical identity is a right identity at `A`** exactly when every morphism out of `A` is
admissible at its input. -/
theorem canonicalIdentity_isRightIdentity_iff (hab : MLL.Apart (Below a) (Below b)) :
    IsRightIdentity hMGU A a b (etaWires A.dual a b) ↔
      ∀ {C : Formula} {b' c : SequentVertex} {g : RawConstellation signature},
        IsMorphism A C b' c g → AdmissibleAt A.dual b' g :=
  ⟨fun hu _ _ _ _ hg => hu.admissibleAt hMGU hg,
    fun h => ⟨canonicalIdentity_isMorphism A hab,
      fun hap hg => (rightInvariant_iff hMGU hap hg).mpr (h hg)⟩⟩

/-- **There is a left identity at `B`**, at some addresses, exactly when every morphism into `B` is
admissible at its output; and then the canonical identity is one, at any apart addresses. -/
theorem exists_isLeftIdentity_iff :
    (∃ (b' c : SequentVertex) (u : RawConstellation signature), IsLeftIdentity hMGU B b' c u) ↔
      ∀ {b' c : SequentVertex}, MLL.Apart (Below b') (Below c) →
        IsLeftIdentity hMGU B b' c (etaWires B.dual b' c) :=
  ⟨fun ⟨_, _, _, hu⟩ _ _ hbc => (canonicalIdentity_isLeftIdentity_iff hMGU hbc).mpr
      fun hf => hu.admissibleAt hMGU hf,
    fun h => ⟨(0, []), (1, []), _, h (apart_of_index (by decide))⟩⟩

/-- **There is a right identity at `A`**, at some addresses, exactly when the canonical identity is
one, at any apart addresses. -/
theorem exists_isRightIdentity_iff :
    (∃ (a b : SequentVertex) (u : RawConstellation signature), IsRightIdentity hMGU A a b u) ↔
      ∀ {a b : SequentVertex}, MLL.Apart (Below a) (Below b) →
        IsRightIdentity hMGU A a b (etaWires A.dual a b) :=
  ⟨fun ⟨_, _, _, hu⟩ _ _ hab => (canonicalIdentity_isRightIdentity_iff hMGU hab).mpr
      fun hg => hu.admissibleAt hMGU hg,
    fun h => ⟨(0, []), (1, []), _, h (apart_of_index (by decide))⟩⟩

end Characterisation

end TranscendentalSyntax.MLL.ProbeFrozenCut
