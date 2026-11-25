import Experiments.LocalisedStellar.CutDerivationExamples
import Experiments.LocalisedStellar.BalancedCompleteness

/-!
# The localised stellar model: which members are interpretations of derivations

A member `Φ` of `⊢ Γ` is *definable* when it is the interpretation of a derivation with cut
(`LocalisedStellar.CutDerivations`), at the root placement, up to the sites of plain rays
(`PlainSiteEquivalent`). In the localised stellar model ((V0) in #58, C3) this module characterises
the definable members, under the library's assumption on unification (`hMGU`) where an execution
appears. Like the rest of the model, this is an experimental alternative in the blueprint's sense
(role X), not ES2022 as printed; (c) stays the established reconstruction in the main library.

**Four forms of what is definable.** For a member `Φ` of `⊢ Γ`:
- for a balanced `⊢ Γ`, exactly when `Φ` presents the vehicle of a linking of `⊢ Γ`, with no
  condition on types or correctness (`interp_image_iff_of_balanced`);
- for every `⊢ Γ`, when it presents the vehicle of a linking that joins dual atoms
  (`interp_image_iff_of_joinsDual`);
- for every `⊢ Γ`, when `Φ` is admissible at every entry and presents the vehicle of a linking
  (`definable_iff`);
- for every `⊢ Γ`, when it is admissible at every entry and *wire-shaped* (`WireShaped`): each of
  its stars has exactly two rays, both site rays of opposite signs, with one variable for payload
  (`definable_iff_wireShaped`; no `hMGU` is used in the equivalence of `wireShaped_iff`).

`⊢ Γ` may be empty in all of them. In all four, being an interpretation is up to the sites of plain
rays and presenting a vehicle is up to presentation; a constellation equal to a vehicle up to the
sites of plain rays presents it (`plainSiteEquivalent_vehicle_iff`).

**What each direction asks for.** From a derivation (`linking_of_interp`): nothing. To one
(`interp_of_linking`): balance and membership, by the model's completeness for linking vehicles on
balanced sequents; and a member that is the vehicle of a linking, admissible at every entry, orients
the linking (`polarityOriented_of_admissible`), by the rays of admissibility and the absence of
negative rays at atoms (`no_negativeRay_at_atom`). One of balance, typed linkings and admissibility
is needed: the unbalanced `⊢ X₀^⊥ ⊗ X₀^⊥` has a member that presents the vehicle of a linking and no
derivation (`interp_image_needs_balance`), and that member is not admissible
(`negLeavesLinking_not_admissible`). A same-sign pair is admissible but has no derivation, so the
opposite signs of wire-shape cannot be dropped (`sameSign_not_definable`). A constellation that
presents the vehicle of a linking is wire-shaped (`wireShaped_of_vehicle`); conversely, a
wire-shaped one located at the sequent's sites, of bounded support, presents the vehicle of some
list of links (`exists_vehicle_of_wireShaped`).

**What it does not say.** It characterises the image of the interpretation by a syntactic shape, not
that members come from derivations: at every nonempty sequent there are admissible members that are
the interpretation of none (`exists_admissible_not_interp`,
`LocalisedStellar.CutDerivationExamples`). Which derivation is not determined beyond its linking.
The cut is interpreted by the wired cut, whose cuts freeze what the saturated classes leave;
freezing is the model's operation, not ES2022's. The closest precedent is Girard's explicit forms
(Transcendental syntax I, revised 2016, §2.4), which replace residual colours by uncoloured
duplicates: there for the residues of all correct diagrams, with one duplicate for each colour, here
only for what the saturated classes leave, with the site kept and the sign dropped. With them Girard
states the Church–Rosser property for several cuts and anticipates the compositionality of cut
(§4.2). The model realises that programme locally: it is neither the explicit-form construction nor
ES2022's semantics, and it is not a proof of the result that Eng and Seiller state and omit (a
∗-autonomous category of conducts and vehicles, ES2020, p. 17).

**The proof** (#58). Membership and admissibility of the interpretation (`interp_sound`), the
vehicles of cut-free forms (`CutDerivation.exists_interp_vehicle`), and the model's completeness for
linking vehicles on balanced sequents (`completeness_balanced`,
`LocalisedStellar.BalancedCompleteness`). A wire-shaped member presents the vehicle of a linking of
the sequent, each leaf at one end by admissibility and membership.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.CutDerivationExamples` and `LocalisedStellar.BalancedCompleteness`, through their
theorems.

**Changes from the research proofs.** The statements of the probe `Probe/CutDerivationImage.lean`,
of branch `research/c3-v0-formula-associativity`, unchanged but for library forms
(`RawConstellation.rayRef_mapRays`, `placed_memberSign_unique`, `placed_singleton`). Not ported, as
nothing here uses them: the form with membership in the condition (`interp_iff_of_balanced`), and
the form for derivable sequents (`interp_image_iff_of_derivable`).

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar ProofLikeStructure

/-! ## Equality up to the sites of plain rays, with a vehicle -/

section Plain

variable {Φ Ψ : RawConstellation signature}

/-- **A constellation equal, up to the sites of plain rays, to one without plain rays has none.** -/
theorem not_plain_of_plainSiteEquivalent (h : PlainSiteEquivalent Φ Ψ)
    (hΨ : ∀ (k p : Nat) (x : Term signature), Ψ.rayRef k p = some x → ¬ PlainTerm x)
    (k p : Nat) (x : Term signature) (hx : Φ.rayRef k p = some x) : ¬ PlainTerm x := fun hp => by
  have h₁ : (Φ.mapRays forgetSite).rayRef k p = some (forgetSite x) := by
    rw [RawConstellation.rayRef_mapRays, hx]
    rfl
  obtain ⟨k', p', π, h₂⟩ := exists_ray_of_equivalent h h₁
  rw [RawConstellation.rayRef_mapRays] at h₂
  obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp h₂
  exact hΨ k' p' y hy (plainTerm_forgetSite_iff.mp
    (he ▸ (plainTerm_forgetSite_iff.mpr hp).rename π))

/-- **A constellation equal to a vehicle, up to the sites of plain rays, presents it.** -/
theorem plainSiteEquivalent_vehicle_iff (Φ : RawConstellation signature) (L : Links) :
    PlainSiteEquivalent Φ (oneLinkingVehicle L) ↔ Φ.PresentationEquivalent (oneLinkingVehicle L) :=
  ⟨fun h => (plainSiteEquivalent_iff_of_not_plain
      (not_plain_of_plainSiteEquivalent h (vehicle_not_plain L)) (vehicle_not_plain L)).mp h,
    PlainSiteEquivalent.of_equivalent⟩

end Plain

/-! ## The image of the interpretation  -/

section Image

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Γ : List Formula} {Φ : RawConstellation signature}

/-- **A constellation equal to the interpretation of a derivation, up to the sites of plain rays,
presents the vehicle of a linking** of the sequent, which joins dual atoms and whose structure is
`CorrectMLL`. No balance, no nonemptiness, and no membership is asked. -/
theorem linking_of_interp (d : CutDerivation Γ)
    (h : PlainSiteEquivalent Φ (d.interp hMGU (rootPlacement Γ 0))) :
    ∃ L, IsLinking Γ L ∧ JoinsDual Γ L ∧ (structureOf Γ L).CorrectMLL = true ∧
      Φ.PresentationEquivalent (oneLinkingVehicle L) := by
  obtain ⟨d₀, -, hm, hv⟩ := d.exists_interp_vehicle hMGU
  have hv' : (d.interp hMGU (rootPlacement Γ 0)).PresentationEquivalent
      (oneLinkingVehicle d₀.linking) := hv _ (map_fst_rootPlacement Γ 0) (rootPlacement_apart Γ 0)
  exact ⟨d₀.linking, d₀.isLinking, d₀.joinsDual,
    d₀.correctMLL_of_linkEquiv hm d₀.isLinking d₀.joinsDual (LinkEquiv.refl _),
    (plainSiteEquivalent_vehicle_iff Φ _).mp (h.trans (.of_equivalent hv'))⟩

/-- **Conversely: a member of a balanced sequent that presents the vehicle of a linking is the
interpretation of a derivation** without cut, up to presentation. By the model's completeness for
linking vehicles on balanced sequents (`completeness_balanced`), which asks for balance and
membership, and not for nonemptiness. -/
theorem interp_of_linking (hb : Balanced Γ) (h : sequent Γ Φ) {L : Links} (hL : IsLinking Γ L)
    (hΦ : Φ.PresentationEquivalent (oneLinkingVehicle L)) :
    ∃ d : CutDerivation Γ, d.CutFree ∧
      Φ.PresentationEquivalent (d.interp hMGU (rootPlacement Γ 0)) := by
  obtain ⟨-, -, -, d₀, hm, -, ⟨e⟩⟩ := completeness_balanced hL hb hΦ h
  obtain ⟨b⟩ := CutDerivation.interp_of_cutFree hMGU (CutDerivation.ofDerivation d₀ hm)
    (CutDerivation.ofDerivation_cutFree d₀ hm) (rootPlacement Γ 0)
  rw [CutDerivation.toDerivation_ofDerivation] at b
  exact ⟨_, CutDerivation.ofDerivation_cutFree d₀ hm, ⟨e.trans b.symm⟩⟩

/-- **The image of the interpretation, on a balanced sequent.** For a member `Φ` of a balanced
`⊢ Γ`: `Φ` is the interpretation of a derivation with cut, up to the sites of plain rays, exactly
when it presents the vehicle of a linking of `⊢ Γ`. -/
theorem interp_image_iff_of_balanced (hb : Balanced Γ) (h : sequent Γ Φ) :
    (∃ d : CutDerivation Γ, PlainSiteEquivalent Φ (d.interp hMGU (rootPlacement Γ 0))) ↔
      ∃ L, IsLinking Γ L ∧ Φ.PresentationEquivalent (oneLinkingVehicle L) := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨L, hL, -, -, hΦ⟩ := linking_of_interp hMGU d hd
    exact ⟨L, hL, hΦ⟩
  · rintro ⟨L, hL, hΦ⟩
    obtain ⟨d, -, hd⟩ := interp_of_linking hMGU hb h hL hΦ
    exact ⟨d, PlainSiteEquivalent.of_equivalent hd⟩

/-- **The interpretation of a derivation at the root placement is a member** of the sequent. -/
theorem sequent_of_interp (d : CutDerivation Γ)
    (h : PlainSiteEquivalent Φ (d.interp hMGU (rootPlacement Γ 0))) : sequent Γ Φ :=
  h.placed_iff.mpr (d.interp_sound hMGU _ (map_fst_rootPlacement Γ 0) (rootPlacement_apart Γ 0)).1

/-- **On every sequent, with typed linkings**, without asking for balance: for a member `Φ` of
`⊢ Γ`, `Φ` is the interpretation of a derivation with cut, up to the sites of plain rays, exactly
when it presents the vehicle of a linking of `⊢ Γ` that joins dual atoms. -/
theorem interp_image_iff_of_joinsDual (h : sequent Γ Φ) :
    (∃ d : CutDerivation Γ, PlainSiteEquivalent Φ (d.interp hMGU (rootPlacement Γ 0))) ↔
      ∃ L, IsLinking Γ L ∧ JoinsDual Γ L ∧ Φ.PresentationEquivalent (oneLinkingVehicle L) := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨L, hL, hj, -, hΦ⟩ := linking_of_interp hMGU d hd
    exact ⟨L, hL, hj, hΦ⟩
  · rintro ⟨L, hL, hj, hΦ⟩
    obtain ⟨d, -, hd⟩ := interp_of_linking hMGU (balanced_of_joinsDual hL hj) h hL hΦ
    exact ⟨d, PlainSiteEquivalent.of_equivalent hd⟩

end Image

/-! ## Balance is needed -/

section Unbalanced

/-- **The unbalanced `⊢ X₀^⊥ ⊗ X₀^⊥` has no derivation**, with cut or without. -/
theorem no_cutDerivation_negAtomTensor (d : CutDerivation [negAtomTensor]) : False := by
  have h : (-1 + -1 : Int) + 0 = 0 := d.sequentBalance_eq_zero
  omega

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **`⇐` needs balance**: the unbalanced `⊢ X₀^⊥ ⊗ X₀^⊥` has a member that presents the vehicle of
a linking of it (the model's `negLeavesLinking_mem_sequent`), and no derivation. -/
theorem interp_image_needs_balance :
    ∃ Φ, sequent [negAtomTensor] Φ ∧
      (∃ L, IsLinking [negAtomTensor] L ∧ Φ.PresentationEquivalent (oneLinkingVehicle L)) ∧
        ¬ ∃ d : CutDerivation [negAtomTensor],
          PlainSiteEquivalent Φ (d.interp hMGU (rootPlacement [negAtomTensor] 0)) :=
  ⟨_, negLeavesLinking_mem_sequent, ⟨_, isLinking_negLeavesLinking,
    ⟨RawConstellation.PresentationEquiv.refl _⟩⟩, fun ⟨d, _⟩ => no_cutDerivation_negAtomTensor d⟩

end Unbalanced

/-! ## Definability, with admissibility in place of balance -/

section Definable

variable {Γ : List Formula} {Φ : RawConstellation signature}

/-- **A member that is the vehicle of a linking, and admissible, orients the linking**: each pair
has a leaf of some `Xᵢ` first, and a leaf of some `Xⱼ^⊥` second. Membership puts the negative end of
each wire at a negative leaf (the model's `no_negativeRay_at_atom`), and admissibility puts the
positive end at a positive one. -/
theorem polarityOriented_of_admissible {L : Links} (hL : IsLinking Γ L)
    (h : sequent Γ (oneLinkingVehicle L))
    (ha : ∀ c ∈ rootPlacement Γ 0, AdmissibleAt c.1 c.2 (oneLinkingVehicle L)) :
    PolarityOriented Γ L := by
  have leaf : ∀ {x}, x ∈ (L.flatMap fun e => [e.1, e.2]) → IsLeaf Γ x := fun hx =>
    mem_leafVertices_iff.mp (hL.mem_iff.mp hx)
  intro e he
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
  constructor
  · rcases isLeaf_atom_or_negAtom
        (leaf (List.mem_flatMap.mpr ⟨_, he, by simp⟩) : IsLeaf Γ L[n].1) with
      ⟨-, H⟩ | ⟨-, j, hj⟩
    · exact H
    · exfalso
      have hr := rayRef_oneLinkingVehicle_zero L hn
      obtain ⟨c, hc, hcℓ⟩ := (h.1.2.rayRef_siteRay hr).2
      have hs := (admissibleAt_iff_leafSign.mp (ha c hc) _ hcℓ true).mp ⟨_, _, _, hr⟩
      have hp := placedSign_of_isVertex_negAtom hj
      rw [placedSign_eq_leafSign (rootPlacement_apart Γ 0) hc hcℓ, ← hs] at hp
      exact Bool.noConfusion hp
  · rcases isLeaf_atom_or_negAtom
        (leaf (List.mem_flatMap.mpr ⟨_, he, by simp⟩) : IsLeaf Γ L[n].2) with
      ⟨-, i, hi⟩ | ⟨-, H⟩
    · exact (no_negativeRay_at_atom hL h hi (rayRef_oneLinkingVehicle_one L hn)).elim
    · exact H

/-- **The member of the unbalanced `⊢ X₀^⊥ ⊗ X₀^⊥` that presents the vehicle of a linking is not
admissible**: its positive ray is at a negative leaf. -/
theorem negLeavesLinking_not_admissible :
    ¬ ∀ c ∈ rootPlacement [negAtomTensor] 0,
      AdmissibleAt c.1 c.2 (oneLinkingVehicle negLeavesLinking) := fun ha => by
  obtain ⟨⟨i, B, hB, hat⟩, -⟩ := polarityOriented_of_admissible isLinking_negLeavesLinking
    negLeavesLinking_mem_sequent ha _ List.mem_cons_self
  obtain rfl : negAtomTensor = B := Option.some.inj hB
  exact nomatch hat

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **With admissibility**: a member `Φ` of `⊢ Γ` is the interpretation of a derivation with cut, up
to the sites of plain rays, exactly when it is admissible at every entry and presents the vehicle of
a linking of `⊢ Γ`. No balance, and no nonemptiness. -/
theorem definable_iff (h : sequent Γ Φ) :
    (∃ d : CutDerivation Γ, PlainSiteEquivalent Φ (d.interp hMGU (rootPlacement Γ 0))) ↔
      (∀ c ∈ rootPlacement Γ 0, AdmissibleAt c.1 c.2 Φ) ∧
        ∃ L, IsLinking Γ L ∧ Φ.PresentationEquivalent (oneLinkingVehicle L) := by
  constructor
  · rintro ⟨d, e⟩
    obtain ⟨L, hL, -, -, hΦ⟩ := linking_of_interp hMGU d e
    have hs := (d.interp_sound hMGU (rootPlacement Γ 0) (map_fst_rootPlacement Γ 0)
      (rootPlacement_apart Γ 0)).2
    exact ⟨fun c hc => (admissibleAt_plainSite e).mpr (hs c hc), L, hL, hΦ⟩
  · rintro ⟨ha, L, hL, hΦ⟩
    have e := PlainSiteEquivalent.of_equivalent hΦ
    have hp := polarityOriented_of_admissible hL (e.placed_iff.mp h) fun c hc =>
      (admissibleAt_plainSite e).mp (ha c hc)
    obtain ⟨-, -, d₀, hm, -, ⟨e'⟩⟩ := completeness hL hp hΦ h
    obtain ⟨b⟩ := CutDerivation.interp_of_cutFree hMGU (CutDerivation.ofDerivation d₀ hm)
      (CutDerivation.ofDerivation_cutFree d₀ hm) (rootPlacement Γ 0)
    rw [CutDerivation.toDerivation_ofDerivation] at b
    exact ⟨_, PlainSiteEquivalent.of_equivalent ⟨e'.trans b.symm⟩⟩

end Definable

/-! ## The intrinsic form: wire-shaped constellations -/

section Wires

variable {Γ : List Formula} {Φ : RawConstellation signature}

/-- **A wire-shaped constellation**: each of its stars has exactly two rays, both site rays, of
opposite signs, with one variable for payload. -/
def WireShaped (Φ : RawConstellation signature) : Prop :=
  ∀ (k : Nat) (s : RawStar signature), Φ k = some s →
    ∃ (b : Bool) (ℓ ℓ' : StableSite) (x : Nat),
      s = binaryStar (siteRay b ℓ (.var x)) (siteRay (!b) ℓ' (.var x))

/-- **A constellation that presents a vehicle is wire-shaped.** -/
theorem wireShaped_of_vehicle {L : Links} (h : Φ.PresentationEquivalent (oneLinkingVehicle L)) :
    WireShaped Φ := by
  obtain ⟨e⟩ := h
  intro k s hs
  let o : Φ.Occurrence := ⟨k, by rw [hs]; rfl⟩
  have ho : Φ.starAt o = s := Option.some.inj ((Option.some_get o.property).trans hs)
  have m := e.star o
  generalize e.occurrence.forward o = o' at m
  obtain ⟨j, hj⟩ := o'
  have hj' : j < L.length := by
    rw [oneLinkingVehicle_apply] at hj
    rcases Nat.lt_or_ge j L.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hj
  have hs' : (oneLinkingVehicle L).starAt ⟨j, hj⟩ = oneLinkStar L[j].1 L[j].2 := by
    simp [RawConstellation.starAt, oneLinkingVehicle_apply, hj']
  rw [hs', ho] at m
  have m' := m.symm
  obtain ⟨c, f⟩ := s
  obtain rfl : c = 2 := (IndexBijection.eq_of_fin m'.rays).symm
  -- the two rays of the vehicle's star, renamed
  have h₀ : f (m'.rays.forward ⟨0, Nat.zero_lt_succ 1⟩) =
      siteRay true (.address L[j].1) (.var (m'.permutation.forward 0)) :=
    (m'.maps ⟨0, Nat.zero_lt_succ 1⟩).symm
  have h₁ : f (m'.rays.forward ⟨1, Nat.lt_succ_self 1⟩) =
      siteRay false (.address L[j].2) (.var (m'.permutation.forward 0)) :=
    (m'.maps ⟨1, Nat.lt_succ_self 1⟩).symm
  have hne : m'.rays.forward ⟨0, Nat.zero_lt_succ 1⟩ ≠
      m'.rays.forward ⟨1, Nat.lt_succ_self 1⟩ := fun h => by
    have := congrArg m'.rays.backward h
    rw [m'.rays.leftInv, m'.rays.leftInv] at this
    exact absurd (congrArg Fin.val this) (Nat.zero_ne_one)
  generalize m'.rays.forward ⟨0, Nat.zero_lt_succ 1⟩ = p₀ at h₀ hne
  generalize m'.rays.forward ⟨1, Nat.lt_succ_self 1⟩ = p₁ at h₁ hne
  have hf : ∀ a b : Term signature, f ⟨0, Nat.zero_lt_succ 1⟩ = a → f ⟨1, Nat.lt_succ_self 1⟩ = b →
      (⟨2, f⟩ : RawStar signature) = binaryStar a b := by
    rintro _ _ rfl rfl
    show (⟨2, f⟩ : RawStar signature) = ⟨2, _⟩
    congr 1
    funext q
    match q with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  match p₀, p₁, h₀, h₁, hne with
  | ⟨0, _⟩, ⟨1, _⟩, h₀, h₁, _ => exact ⟨true, _, _, _, hf _ _ h₀ h₁⟩
  | ⟨1, _⟩, ⟨0, _⟩, h₀, h₁, _ => exact ⟨false, _, _, _, hf _ _ h₁ h₀⟩
  | ⟨0, _⟩, ⟨0, _⟩, _, _, hne => exact absurd rfl hne
  | ⟨1, _⟩, ⟨1, _⟩, _, _, hne => exact absurd rfl hne

/-- **A wire-shaped constellation with finitely many stars, located at the leaves of `⊢ Γ`, presents
the vehicle of a list of links.** -/
theorem exists_vehicle_of_wireShaped (hw : WireShaped Φ) {N : Nat} (hN : Φ.SupportBelow N)
    (hloc : Located (placedSites (rootPlacement Γ 0)) Φ) :
    ∃ L : Links, Φ.PresentationEquivalent (oneLinkingVehicle L) := by
  -- the two leaves of each star
  have hsite : ∀ {b : Bool} {ℓ : StableSite} {x : Term signature} {k p : Nat},
      Φ.rayRef k p = some (siteRay b ℓ x) → ∃ u, ℓ = .address u := by
    intro b ℓ x k p h
    have h' := (hloc.rayRef_siteRay h).2
    rw [placedSites_rootPlacement] at h'
    obtain ⟨u, -, hu⟩ := h'
    exact ⟨u, hu⟩
  have hstar : ∀ k, ∃ e : SequentVertex × SequentVertex, ∀ s, Φ k = some s →
      Nonempty (s.VariantMap (oneLinkStar e.1 e.2)) := by
    intro k
    cases hk : Φ k with
    | none => exact ⟨((0, []), (0, [])), fun s h => by cases h⟩
    | some s =>
        obtain ⟨b, ℓ, ℓ', x, rfl⟩ := hw k s hk
        obtain ⟨u, rfl⟩ := hsite (k := k) (p := 0) (b := b) (ℓ := ℓ) (x := .var x) (by
          simp only [RawConstellation.rayRef, hk]
          rfl)
        obtain ⟨v, rfl⟩ := hsite (k := k) (p := 1) (b := !b) (ℓ := ℓ') (x := .var x) (by
          simp only [RawConstellation.rayRef, hk]
          rfl)
        obtain ⟨ρ, hρ⟩ := VariablePermutation.exists_extending [(x, 0)] (by simp)
        have hx : ρ.forward x = 0 := hρ (x, 0) List.mem_cons_self
        have hm : ∀ (c : Bool) (a a' : SequentVertex),
            Nonempty ((binaryStar (siteRay c (.address a) (.var x))
              (siteRay (!c) (.address a') (.var x))).VariantMap
              (binaryStar (siteRay c (.address a) X) (siteRay (!c) (.address a') X))) := by
          intro c a a'
          refine ⟨⟨IndexBijection.identity _, ρ, fun i => ?_⟩⟩
          match i with
          | ⟨0, _⟩ =>
              show siteRay c (.address a) (.var (ρ.forward x)) = siteRay c (.address a) X
              rw [hx]
              rfl
          | ⟨1, _⟩ =>
              show siteRay (!c) (.address a') (.var (ρ.forward x)) = siteRay (!c) (.address a') X
              rw [hx]
              rfl
        cases b with
        | true =>
            refine ⟨(u, v), fun s h => ?_⟩
            cases h
            exact hm true u v
        | false =>
            refine ⟨(v, u), fun s h => ?_⟩
            cases h
            obtain ⟨a⟩ := hm false u v
            exact ⟨a.trans (binaryStar_swap _ _)⟩
  obtain ⟨pair, hpair⟩ := Classical.axiomOfChoice hstar
  -- the indices of the stars, in order
  let enum : List Nat := (List.range N).filter fun k => (Φ k).isSome
  have hmem : ∀ k, k ∈ enum ↔ (Φ k).isSome := fun k => by
    simp only [enum, List.mem_filter, List.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hN k h, h⟩⟩
  have hnd : enum.Nodup := List.nodup_range.filter _
  have happ : ∀ j, oneLinkingVehicle (enum.map pair) j =
      (enum[j]?).map fun k => oneLinkStar (pair k).1 (pair k).2 := fun j => by
    rw [oneLinkingVehicle_apply, List.getElem?_map, Option.map_map]
    rfl
  have hlt : ∀ j, (oneLinkingVehicle (enum.map pair) j).isSome → j < enum.length := fun j h => by
    rw [happ] at h
    rcases Nat.lt_or_ge j enum.length with h' | h'
    · exact h'
    · simp [List.getElem?_eq_none h'] at h
  have hsome : ∀ j, j < enum.length → (oneLinkingVehicle (enum.map pair) j).isSome := fun j h => by
    rw [happ, List.getElem?_eq_getElem h]
    rfl
  have hidx : ∀ k, (Φ k).isSome → enum.idxOf k < enum.length := fun k h =>
    List.idxOf_lt_length_of_mem ((hmem k).mpr h)
  refine ⟨enum.map pair, ⟨{
    occurrence :=
      { forward := fun o => ⟨enum.idxOf o.val, hsome _ (hidx o.val o.property)⟩
        backward := fun o => ⟨enum[o.val]'(hlt _ o.property),
          (hmem _).mp (List.getElem_mem _)⟩
        leftInv := fun o => Subtype.ext (List.getElem_idxOf (hidx o.val o.property))
        rightInv := fun o => Subtype.ext (hnd.idxOf_getElem _ (hlt _ o.property)) }
    star := fun o => Classical.choice ?_ }⟩⟩
  obtain ⟨k, hk⟩ := o
  have h₁ : Φ k = some (Φ.starAt ⟨k, hk⟩) := (Option.some_get hk).symm
  have h₂ : (oneLinkingVehicle (enum.map pair)).starAt
      ⟨enum.idxOf k, hsome _ (hidx k hk)⟩ = oneLinkStar (pair k).1 (pair k).2 := by
    have := happ (enum.idxOf k)
    rw [List.getElem?_eq_getElem (hidx k hk), List.getElem_idxOf (hidx k hk)] at this
    simp [RawConstellation.starAt, this]
  show Nonempty ((Φ.starAt ⟨k, hk⟩).VariantMap ((oneLinkingVehicle (enum.map pair)).starAt
    ⟨enum.idxOf k, hsome _ (hidx k hk)⟩))
  rw [h₂]
  exact hpair k _ h₁

/-- **The links of an admissible member that is a vehicle of links are a linking**: each leaf has
exactly one end. Admissibility gives each leaf a ray of the members' sign, and no ray of the other
sign; membership gives at most one of the members' sign. -/
theorem isLinking_of_admissible {L : Links} (h : sequent Γ (oneLinkingVehicle L))
    (ha : ∀ c ∈ rootPlacement Γ 0, AdmissibleAt c.1 c.2 (oneLinkingVehicle L)) : IsLinking Γ L := by
  have hap := rootPlacement_apart Γ 0
  -- at each site there is one ray, of the members' sign
  have hsign : ∀ {b : Bool} {ℓ : StableSite} {t : Term signature} {k p : Nat},
      (oneLinkingVehicle L).rayRef k p = some (siteRay b ℓ t) →
        b = placedSign (rootPlacement Γ 0) ℓ := by
    intro b ℓ t k p hr
    obtain ⟨c, hc, hcℓ⟩ := (h.1.2.rayRef_siteRay hr).2
    rw [placedSign_eq_leafSign hap hc hcℓ]
    exact (admissibleAt_iff_leafSign.mp (ha c hc) _ hcℓ b).mp ⟨_, _, _, hr⟩
  have huniq : ∀ {b b' : Bool} {ℓ : StableSite} {t t' : Term signature} {k p k' p' : Nat},
      (oneLinkingVehicle L).rayRef k p = some (siteRay b ℓ t) →
        (oneLinkingVehicle L).rayRef k' p' = some (siteRay b' ℓ t') → (k, p) = (k', p') := by
    intro b b' ℓ t t' k p k' p' hr hr'
    obtain rfl := hsign hr
    obtain rfl := hsign hr'
    exact placed_memberSign_unique hap h hr hr'
  refine (List.perm_ext_iff_of_nodup ?_ (leafVertices_nodup Γ 0)).mpr fun x => ?_
  · -- the ends are distinct
    refine List.pairwise_flatMap.mpr ⟨fun e he => ?_, List.pairwise_iff_getElem.mpr
      fun i j hi hj hij x hx y hy hxy => ?_⟩
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
      refine List.pairwise_cons.mpr ⟨fun y hy hxy => ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton.mp hy] at hxy
      have h₀ := rayRef_oneLinkingVehicle_zero L hn
      rw [hxy] at h₀
      have := huniq h₀ (rayRef_oneLinkingVehicle_one L hn)
      exact absurd (congrArg Prod.snd this) Nat.zero_ne_one
    · subst hxy
      have key : ∀ {n : Nat} (hn : n < L.length) {z : SequentVertex}, z ∈ [L[n].1, L[n].2] →
          ∃ p b, (oneLinkingVehicle L).rayRef n p = some (siteRay b (.address z) X) := by
        intro n hn z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨0, true, rayRef_oneLinkingVehicle_zero L hn⟩
        · rw [List.mem_singleton.mp hz]
          exact ⟨1, false, rayRef_oneLinkingVehicle_one L hn⟩
      obtain ⟨p, b, hr⟩ := key hi hx
      obtain ⟨q, b', hr'⟩ := key hj hy
      have := congrArg Prod.fst (huniq hr hr')
      simp only at this
      omega
  · -- they are the leaves
    rw [mem_leafVertices_iff]
    constructor
    · intro hx
      obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
      have hr : ∃ p b, (oneLinkingVehicle L).rayRef n p = some (siteRay b (.address x) X) := by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨0, true, rayRef_oneLinkingVehicle_zero L hn⟩
        · rw [List.mem_singleton.mp hx]
          exact ⟨1, false, rayRef_oneLinkingVehicle_one L hn⟩
      obtain ⟨p, b, hr⟩ := hr
      have hs := (h.1.2.rayRef_siteRay hr).2
      rw [placedSites_rootPlacement] at hs
      obtain ⟨y, hy, e⟩ := hs
      rw [StableSite.address.inj e]
      exact hy
    · intro hx
      have hs : placedSites (rootPlacement Γ 0) (.address x) := by
        rw [placedSites_rootPlacement]
        exact ⟨x, hx, rfl⟩
      obtain ⟨c, hc, hcℓ⟩ := hs
      obtain ⟨k, p, t, hr⟩ := (admissibleAt_iff_leafSign.mp (ha c hc) _ hcℓ _).mpr rfl
      obtain ⟨hk, hr'⟩ := oneLinkingVehicle_rayRef hr
      refine List.mem_flatMap.mpr ⟨L[k], List.getElem_mem hk, ?_⟩
      rcases hr' with ⟨-, e⟩ | ⟨-, e⟩
      · rw [StableSite.address.inj (siteRay_inj e).2.1]
        exact List.mem_cons_self
      · rw [StableSite.address.inj (siteRay_inj e).2.1]
        exact List.mem_cons_of_mem _ List.mem_cons_self

/-- **The intrinsic form**: a member of `⊢ Γ` that is admissible at every entry is wire-shaped
exactly when it presents the vehicle of a linking of `⊢ Γ`. -/
theorem wireShaped_iff (h : sequent Γ Φ)
    (ha : ∀ c ∈ rootPlacement Γ 0, AdmissibleAt c.1 c.2 Φ) :
    WireShaped Φ ↔ ∃ L, IsLinking Γ L ∧ Φ.PresentationEquivalent (oneLinkingVehicle L) := by
  constructor
  · intro hw
    obtain ⟨N, hN⟩ := h.1.1.1
    obtain ⟨L, hL⟩ := exists_vehicle_of_wireShaped hw hN h.1.2
    have e := PlainSiteEquivalent.of_equivalent hL
    exact ⟨L, isLinking_of_admissible (e.placed_iff.mp h) fun c hc =>
      (admissibleAt_plainSite e).mp (ha c hc), hL⟩
  · rintro ⟨L, -, hL⟩
    exact wireShaped_of_vehicle hL

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The intrinsic form**: a constellation is the interpretation of a derivation of `⊢ Γ` with cut,
up to the sites of plain rays, exactly when it is a member of `⊢ Γ`, admissible at every entry and
wire-shaped. -/
theorem definable_iff_wireShaped (Φ : RawConstellation signature) :
    (∃ d : CutDerivation Γ, PlainSiteEquivalent Φ (d.interp hMGU (rootPlacement Γ 0))) ↔
      sequent Γ Φ ∧ (∀ c ∈ rootPlacement Γ 0, AdmissibleAt c.1 c.2 Φ) ∧ WireShaped Φ := by
  constructor
  · rintro ⟨d, e⟩
    have h := sequent_of_interp hMGU d e
    obtain ⟨ha, hL⟩ := (definable_iff hMGU h).mp ⟨d, e⟩
    exact ⟨h, ha, (wireShaped_iff h ha).mpr hL⟩
  · rintro ⟨h, ha, hw⟩
    exact (definable_iff hMGU h).mpr ⟨ha, (wireShaped_iff h ha).mp hw⟩

end Wires

/-! ## Opposite signs are needed -/

section SameSign

/-- `⊢ X₀^⊥ ⅋ X₀^⊥`, unbalanced. -/
abbrev negAtomPar : Formula := .par (.negAtom 0) (.negAtom 0)

/-- **One star with two negative rays and one variable**, `[−u(X), −v(X)]`, at the two leaves of
`X₀^⊥ ⅋ X₀^⊥`. -/
noncomputable abbrev negativePair : RawConstellation signature :=
  ofPairs [((false, .address (0, [.left])), (false, .address (0, [.right])))]

theorem negativePair_rayRef {k p : Nat} {x : Term signature}
    (h : negativePair.rayRef k p = some x) :
    k = 0 ∧ ((p = 0 ∧ x = siteRay false (.address (0, [.left])) X) ∨
      (p = 1 ∧ x = siteRay false (.address (0, [.right])) X)) := by
  obtain ⟨hp, y, hy, rfl⟩ := rayRef_ofPairs_lt h
  have hk : 2 * k + p < 2 := by
    have := (List.getElem?_eq_some_iff.mp hy).1
    simpa [pairEnds] using this
  obtain rfl : k = 0 := by omega
  refine ⟨rfl, ?_⟩
  rcases Nat.lt_or_ge p 1 with h' | h'
  · obtain rfl : p = 0 := by omega
    refine .inl ⟨rfl, ?_⟩
    have hy' : y = (false, StableSite.address (0, [.left])) := by simpa [pairEnds] using hy.symm
    rw [hy']
    rfl
  · obtain rfl : p = 1 := by omega
    refine .inr ⟨rfl, ?_⟩
    have hy' : y = (false, StableSite.address (0, [.right])) := by simpa [pairEnds] using hy.symm
    rw [hy']
    rfl

/-- **It is a member of `⊢ X₀^⊥ ⅋ X₀^⊥`.** Its generic twin `[−u(X), −v(Y)]` is, and against a test
the two payloads can be given one value, `0·c`, at both leaves (the model's `tests_free`). -/
theorem negativePair_mem : sequent [negAtomPar] negativePair := by
  show placed [(negAtomPar, (0, []))] negativePair
  rw [placed_singleton, ← neg_neg_interp]
  -- the generic twin
  have hX : ∀ u : SequentVertex, interp (.negAtom 0) u (oneRay false (.address u) X) := fun u =>
    oneRay_test plainTerm_X (unifiable_var 0 _)
  have hw : FormulaWitness negAtomPar (0, [])
      (joinedUnion (oneRay false (.address (0, [.left])) X) 0
        (oneRay false (.address (0, [.right])) X) 0)
      (joinedUnion (oneRay false (.address (0, [.left])) X) 0
        (oneRay false (.address (0, [.right])) X) 0) :=
    ⟨_, _, _, _, 0, 0, ⟨rfl, X, plainTerm_X, hX (0, [.left]), rfl⟩,
      ⟨rfl, X, plainTerm_X, hX (0, [.right]), rfl⟩, rfl, rfl, rfl, rfl⟩
  have I := interface_interp negAtomPar (0, [])
  obtain ⟨mG, gG⟩ := I.generic hw
  have hσ : ∀ ℓ, formulaSites negAtomPar (0, []) ℓ → leafSign negAtomPar (0, []) ℓ = false := by
    rintro ℓ (h | h)
    · have h' : ℓ = .address (0, [.left]) := h
      subst h'
      decide
    · have h' : ℓ = .address (0, [.right]) := h
      subst h'
      decide
  have hl : formulaSites negAtomPar (0, []) (.address (0, [.left])) := .inl rfl
  have hr : formulaSites negAtomPar (0, []) (.address (0, [.right])) := .inr rfl
  have hV : VehicleSide negativePair (formulaSites negAtomPar (0, []))
      (leafSign negAtomPar (0, [])) := by
    refine ⟨fun {k p x} h => ?_, fun {ℓ k p k' p' w w'} h h' => ?_⟩
    · obtain ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := negativePair_rayRef h
      · exact ⟨_, X, hl, plainTerm_X, by rw [hσ _ hl]⟩
      · exact ⟨_, X, hr, plainTerm_X, by rw [hσ _ hr]⟩
    · obtain ⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ := negativePair_rayRef h
      · obtain ⟨rfl, ⟨rfl, -⟩ | ⟨rfl, e'⟩⟩ := negativePair_rayRef h'
        · rfl
        · have := (siteRay_inj e).2.1.symm.trans (siteRay_inj e').2.1
          exact absurd (StableSite.address.inj this) (by decide)
      · obtain ⟨rfl, ⟨rfl, e'⟩ | ⟨rfl, -⟩⟩ := negativePair_rayRef h'
        · have := (siteRay_inj e).2.1.symm.trans (siteRay_inj e').2.1
          exact absurd (StableSite.address.inj this) (by decide)
        · rfl
  have hN : negativePair.SupportBelow 1 := fun n hn => by
    have := RawConstellation.ofList_isSome_iff.mp hn
    simpa using this
  have hocc : ∀ k, (negativePair k).isSome ↔ k = 0 := fun k => by
    unfold negativePair ofPairs
    rw [RawConstellation.ofList_isSome_iff]
    simp
  have tw : Twin negativePair (joinedUnion (oneRay false (.address (0, [.left])) X) 0
      (oneRay false (.address (0, [.right])) X) 0) := by
    refine ⟨fun k => ?_, fun {k p b ℓ w} h => ?_, fun {k p b ℓ w} h => ?_⟩
    · rw [hocc, isSome_joinedUnion_iff]
      have h₁ : ∀ (u : SequentVertex) (n : Nat), ((oneRay false (.address u) X) n).isSome ↔
          n = 0 := fun u n => by
        unfold oneRay
        rw [RawConstellation.ofList_isSome_iff]
        simp
      rw [h₁, h₁, h₁, h₁]
      omega
    · obtain ⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ := negativePair_rayRef h
      · obtain ⟨rfl, rfl, -⟩ := siteRay_inj e
        exact ⟨.var 0, rfl⟩
      · obtain ⟨rfl, rfl, -⟩ := siteRay_inj e
        exact ⟨.var 1, rfl⟩
    · rcases rayRef_joinedUnion h with ⟨k', x₀, h₀, rfl, e⟩ | ⟨k', q, y₀, h₀, H⟩
      · obtain ⟨rfl, rfl, rfl⟩ := oneRay_rayRef h₀
        obtain ⟨rfl, rfl, -⟩ := siteRay_inj (show siteRay b ℓ w =
          siteRay false (.address (0, [.left])) (.var 0) from e)
        exact ⟨X, rfl⟩
      · obtain ⟨rfl, rfl, rfl⟩ := oneRay_rayRef h₀
        rcases H with ⟨-, rfl, rfl, e⟩ | ⟨hk, -, -, -⟩
        · obtain ⟨rfl, rfl, -⟩ := siteRay_inj (show siteRay b ℓ w =
            siteRay false (.address (0, [.right])) (.var 1) from e)
          exact ⟨X, rfl⟩
        · exact absurd rfl hk
  refine ⟨hV.universe hN, fun T hT => ?_⟩
  have hfacts := I.test_facts hT
  have hO := (orthogonal_iff_jointlySolvable hV gG tw hfacts.1 (hT.2 _ mG)
    (fun {ℓ k p k' p' w t} h _ => by
      obtain ⟨-, ⟨-, e⟩ | ⟨-, e⟩⟩ := negativePair_rayRef h
      · obtain ⟨-, -, rfl⟩ := siteRay_inj e
        exact unifiable_var 0 _
      · obtain ⟨-, -, rfl⟩ := siteRay_inj e
        exact unifiable_var 0 _)).mpr ?_
  · exact hO.symm
  · obtain ⟨κ, hκ⟩ := tests_free (g := fun _ => indexTerm 0) negAtomPar (0, []) hT
      (fun _ => ground_indexTerm 0) (fun _ => plainTerm_indexTerm 0)
    refine ⟨fun n => if n % 2 = 0 then fun _ => dot (indexTerm 0) (indexTerm 0) else κ (n / 2),
      fun ℓ k p k' p' w t h ht => ?_⟩
    have hw' : w = X := by
      obtain ⟨-, ⟨-, e⟩ | ⟨-, e⟩⟩ := negativePair_rayRef h
      · exact (siteRay_inj e).2.2
      · exact (siteRay_inj e).2.2
    subst hw'
    obtain ⟨L, v, hlit, hval⟩ := hκ ht
    have hL : L = .negAtom 0 := by
      rcases hlit with hlit | hlit
      · exact hlit.1
      · exact hlit.1
    subst hL
    have hval' : Term.subst (κ k') t = dot (indexTerm 0) (indexTerm 0) := hval
    simp only [show 2 * k % 2 = 0 by omega, show (2 * k' + 1) % 2 ≠ 0 by omega,
      show (2 * k' + 1) / 2 = k' by omega, ↓reduceIte, hval']
    rfl

/-- **It is admissible** at its entry: one negative ray at each leaf, and no positive one. -/
theorem negativePair_admissible :
    ∀ c ∈ rootPlacement [negAtomPar] 0, AdmissibleAt c.1 c.2 negativePair := by
  intro c hc
  obtain rfl : c = (negAtomPar, (0, [])) := List.mem_singleton.mp hc
  refine admissibleAt_iff_leafSign.mpr fun ℓ hℓ s => ?_
  have hs : leafSign negAtomPar (0, []) ℓ = false := by
    rcases hℓ with h | h
    · have h' : ℓ = .address (0, [.left]) := h
      subst h'
      decide
    · have h' : ℓ = .address (0, [.right]) := h
      subst h'
      decide
  rw [hs]
  constructor
  · rintro ⟨k, p, t, h⟩
    obtain ⟨-, ⟨-, e⟩ | ⟨-, e⟩⟩ := negativePair_rayRef h
    · exact (siteRay_inj e).1
    · exact (siteRay_inj e).1
  · rintro rfl
    rcases hℓ with h | h
    · have h' : ℓ = .address (0, [.left]) := h
      subst h'
      exact ⟨0, 0, X, rfl⟩
    · have h' : ℓ = .address (0, [.right]) := h
      subst h'
      exact ⟨0, 1, X, rfl⟩

/-- **The opposite signs cannot be left out of the shape**: `⊢ X₀^⊥ ⅋ X₀^⊥` has a member, admissible
at its entry, each star of which has exactly two rays, both site rays, with one variable, and no
derivation. -/
theorem sameSign_not_definable :
    sequent [negAtomPar] negativePair ∧
      (∀ c ∈ rootPlacement [negAtomPar] 0, AdmissibleAt c.1 c.2 negativePair) ∧
      (∀ (k : Nat) (s : RawStar signature), negativePair k = some s →
        ∃ (b b' : Bool) (ℓ ℓ' : StableSite) (x : Nat),
          s = binaryStar (siteRay b ℓ (.var x)) (siteRay b' ℓ' (.var x))) ∧
      ∀ _ : CutDerivation [negAtomPar], False := by
  refine ⟨negativePair_mem, negativePair_admissible, fun k s hs => ?_, fun d => ?_⟩
  · have hk : k = 0 := by
      have h : (negativePair k).isSome := by rw [hs]; rfl
      have := RawConstellation.ofList_isSome_iff.mp h
      simpa using this
    subst hk
    exact ⟨false, false, _, _, 0, (Option.some.inj hs).symm⟩
  · have h : (-1 + -1 : Int) + 0 = 0 := d.sequentBalance_eq_zero
    omega

end SameSign

end TranscendentalSyntax.MLL.LocalisedStellar
