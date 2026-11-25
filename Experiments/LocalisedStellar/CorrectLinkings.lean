import Experiments.LocalisedStellar.DefinableArrows
import TranscendentalSyntax.CutPlacementTransport

/-!
# The localised stellar model: the definable arrows and the correct linkings

For a sequent at its root placement, the definable arrows of `LocalisedStellar.DefinableArrows` are,
up to presentation, the vehicles of the *correct linkings* of `⊢ Γ` (`IsCorrectLinking`: a linking
that joins dual atoms and whose structure is `CorrectMLL`; its sequent is then not empty,
`IsCorrectLinking.ne_nil`): `vehicle_isDefinableArrow` and `exists_correctLinking`, under `hMGU`. In
the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an experimental
alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established
reconstruction in the main library.

- *The vehicle of a correct linking is a definable arrow* (`vehicle_isDefinableArrow`). A correct
  linking of `⊢ Γ` is the linking of a derivation of `⊢ Γ` without MIX, up to the order and
  orientation of its pairs (`IsCorrectLinking.exists_derivation`), and conversely a linking of `⊢ Γ`
  that is so is correct (`isCorrectLinking_of_derivation`). The vehicles of two correct linkings are
  the same, up to the sites of plain rays, exactly when the linkings are, up to the order and
  orientation of their pairs (`vehicle_plainSiteEquivalent_iff`, with no `hMGU`).
- *Composed linkings* (`IsComposedLinking`): the linking of the conclusion `⊢ Γ, Δ` of a cut, whose
  cut wires contract the composite links of the premises (`LocatedCutElimination`'s
  `ComposesThrough`). It exists (`exists_composedLinking`), is correct
  (`IsComposedLinking.isCorrectLinking`) and unique up to the order and orientation of its pairs
  (`IsComposedLinking.unique`), under `hMGU`. The wired cut of two constellations that present the
  vehicles of two correct linkings, relocated onto the cut addresses, presents the vehicle of their
  composed linking (`wiredCut_presents_composed`).
- *The empty placement has no definable arrow* (`not_isDefinableArrow_nil`).

**What it does not say.** A bijection at each sequent, and not an isomorphism of categories or
polycategories; the composed linking is by contracting paths, not by cut elimination steps. The
bijection, up to the equality, is in `LocalisedStellar.DefinableArrowClasses`. The cut is
interpreted by the wired cut, whose cuts freeze what the saturated classes leave; freezing is the
model's operation, not ES2022's. The closest precedent is Girard's explicit forms (Transcendental
syntax I, revised 2016, §2.4), which replace residual colours by uncoloured duplicates: there for
the residues of all correct diagrams, with one duplicate for each colour, here only for what the
saturated classes leave, with the site kept and the sign dropped. With them Girard states the
Church–Rosser property for several cuts and anticipates the compositionality of cut (§4.2). The
model realises that programme locally: it is neither the explicit-form construction nor ES2022's
semantics, and it is not a proof of the result that Eng and Seiller state and omit (a ∗-autonomous
category of conducts and vehicles, ES2020, p. 17).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.DefinableArrows`, through its theorems, with the library's `LinkEquiv` and
`ComposesThrough`.

**Changes from the research proofs.** The statements of the probe `Probe/PolycategoryNets.lean`, of
branch `research/c3-v0-multiplicative` (unchanged at b24fe55), unchanged but for library forms:
`relocate_presentationEquivalent` for `mapRays_equiv`, and the main library's `moveLeft`,
`moveRight`, `links_cutLeft` and `links_cutRight` (`CutPlacementTransport`) for the probe's
`cutLinksLeft`, `cutLinksRight` and their lemmas.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar ProofLikeStructure


/-! ## The definable arrows over a list of formulas, and the correct linkings -/

section Nets

variable {Γ : List Formula} {L L' : Links} {Φ : RawConstellation signature}

/-- **A correct linking of `⊢ Γ`**: a linking of its leaves that joins dual atoms and whose
structure is `CorrectMLL`. -/
structure IsCorrectLinking (Γ : List Formula) (L : Links) : Prop where
  linking : IsLinking Γ L
  dual : JoinsDual Γ L
  correct : (structureOf Γ L).CorrectMLL = true

/-- **The empty sequent has no correct linking.** -/
theorem IsCorrectLinking.ne_nil (h : IsCorrectLinking Γ L) : Γ ≠ [] := by
  rintro rfl
  have hL : L = [] := by
    cases L with
    | nil => rfl
    | cons e L =>
        have := h.linking.length_eq
        simp [leafVertices] at this
  subst hL
  exact absurd h.correct (by decide)

/-- **A correct linking is that of a derivation without MIX**, up to the orientation and order of
its pairs. The library's sequentialisation. -/
theorem IsCorrectLinking.exists_derivation (h : IsCorrectLinking Γ L) :
    ∃ d : Derivation Γ, d.MixFree ∧ LinkEquiv d.linking L :=
  exists_mixFree_derivation_of_correctMLL h.ne_nil h.linking h.dual h.correct

theorem isCorrectLinking_of_derivation (d : Derivation Γ) (hm : d.MixFree) (hL : IsLinking Γ L)
    (hd : LinkEquiv d.linking L) : IsCorrectLinking Γ L :=
  ⟨hL, joinsDual_of_linkEquiv hd d.joinsDual,
    d.correctMLL_of_linkEquiv hm hL (joinsDual_of_linkEquiv hd d.joinsDual) hd⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **The vehicle of a derivation without MIX is a definable arrow.** -/
theorem oneVehicle_isDefinableArrow (d : Derivation Γ) (hm : d.MixFree) :
    IsDefinableArrow (rootPlacement Γ 0) d.oneVehicle := by
  have h := CutDerivation.interp_of_cutFree hMGU (CutDerivation.ofDerivation d hm)
    (CutDerivation.ofDerivation_cutFree d hm) (rootPlacement Γ 0)
  rw [CutDerivation.toDerivation_ofDerivation] at h
  exact (IsDefinableArrow.congr (PlainSiteEquivalent.of_equivalent h)).mp
    (interp_isDefinableArrow hMGU _ (map_fst_rootPlacement Γ 0) (rootPlacement_apart Γ 0))

include hMGU in
/-- **The vehicle of a correct linking is a definable arrow**, over the root placement. -/
theorem vehicle_isDefinableArrow (h : IsCorrectLinking Γ L) :
    IsDefinableArrow (rootPlacement Γ 0) (vehicle Γ L) := by
  obtain ⟨d, hm, hd⟩ := h.exists_derivation
  exact (IsDefinableArrow.congr (PlainSiteEquivalent.of_equivalent (oneVehicle_vehicle d hd))).mp
    (oneVehicle_isDefinableArrow hMGU d hm)

include hMGU in
/-- **Every definable arrow over the root placement presents the vehicle of a correct linking.** -/
theorem exists_correctLinking (h : IsDefinableArrow (rootPlacement Γ 0) Φ) :
    ∃ L, IsCorrectLinking Γ L ∧ Φ.PresentationEquivalent (vehicle Γ L) := by
  obtain ⟨d, e⟩ := (definable_iff_wireShaped hMGU Φ).mpr
    ⟨h.admissible.arrow.mem, h.admissible.admissible, h.wires⟩
  obtain ⟨d₀, -, hm, hv⟩ := d.exists_interp_vehicle hMGU
  have hv' := hv _ (map_fst_rootPlacement Γ 0) (rootPlacement_apart Γ 0)
  refine ⟨d₀.linking, isCorrectLinking_of_derivation d₀ hm d₀.isLinking (LinkEquiv.refl _), ?_⟩
  rw [vehicle_linking]
  exact (plainSiteEquivalent_vehicle_iff Φ _).mp (e.trans (PlainSiteEquivalent.of_equivalent hv'))

include hMGU in
/-- **There is no definable arrow over the empty placement.** -/
theorem not_isDefinableArrow_nil : ¬ IsDefinableArrow [] Φ := fun h => by
  obtain ⟨L, hL, -⟩ := exists_correctLinking (Γ := []) hMGU h
  exact hL.ne_nil rfl

/-- **The vehicles of two correct linkings are equal arrows exactly when the linkings are the
same**, up to the orientation and order of their pairs. For vehicles the equality up to the sites of
plain rays is the equivalence of presentations. -/
theorem vehicle_plainSiteEquivalent_iff (h : IsCorrectLinking Γ L) (h' : IsCorrectLinking Γ L') :
    PlainSiteEquivalent (vehicle Γ L) (vehicle Γ L') ↔ LinkEquiv L L' :=
  (vehicles_plainSiteEquivalent_iff _ _).trans
    (orient_presentationEquivalent_iff h.linking h'.linking h.dual)

/-- **The canonical identity at the roots is the vehicle of the linking of the η-expanded
derivation**, on the nose. -/
theorem etaWires_eq_vehicle (C : Formula) :
    etaWires C (0, []) (1, []) = vehicle [C, C.dual] (Derivation.etaExpansion C).linking := by
  rw [vehicle_linking, oneVehicle_etaExpansion]

end Nets

/-! ## The composition, and the composed linking -/

section Composition

variable {Γ Δ : List Formula} {A : Formula} {L L' L₁ L₂ : Links}

/-- **A composed linking** of a linking of `⊢ A, Γ` and one of `⊢ A^⊥, Δ`: a linking of `⊢ Γ, Δ` to
which the composite of the two, moved, and of the cut's wires contracts. The library's
`ComposesThrough`. -/
structure IsComposedLinking (Γ Δ : List Formula) (A : Formula) (L₁ L₂ L : Links) : Prop where
  composes : ComposesThrough (moveLeft Γ Δ L₁) A (Γ.length + Δ.length)
    (Γ.length + Δ.length + 1) (moveRight Γ Δ L₂) L
  linking : IsLinking (Γ ++ Δ) L

theorem linkEquiv_map (f : SequentVertex → SequentVertex) (h : LinkEquiv L L') :
    LinkEquiv (L.map fun e => (f e.1, f e.2)) (L'.map fun e => (f e.1, f e.2)) := by
  obtain ⟨L₀, hr, hp⟩ := h
  exact ⟨_, reorient_map f hr, hp.map _⟩

theorem isLinking_of_linkEquiv {Θ : List Formula} (h : LinkEquiv L L') (hL : IsLinking Θ L) :
    IsLinking Θ L' := by
  obtain ⟨C, hC, hp⟩ := UnorientedPerm.of_linkEquiv h
  exact (hC.ends_perm.trans (hp.flatMap_right _)).symm.trans hL

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **Two correct linkings have a composed linking.** -/
theorem exists_composedLinking (h₁ : IsCorrectLinking (A :: Γ) L₁)
    (h₂ : IsCorrectLinking (A.dual :: Δ) L₂) : ∃ L, IsComposedLinking Γ Δ A L₁ L₂ L := by
  obtain ⟨L, hL, hl, -⟩ := exists_correct_composition
    (placedCorrect_left_of_correctMIX (Δ := Δ) h₁.linking h₁.dual
      (ProofStructure.correctMIX_of_correctMLL h₁.correct))
    (placedCorrect_right_of_correctMIX (Γ := Γ) h₂.linking h₂.dual
      (ProofStructure.correctMIX_of_correctMLL h₂.correct)) hMGU
  exact ⟨L, hL, hl⟩

include hMGU in
/-- **A composed linking is that of a derivation without MIX whose linking composes the linkings of
two derivations**, up to the orientation and order of the pairs: the derivations of the two
linkings. -/
theorem IsComposedLinking.exists_derivations (h₁ : IsCorrectLinking (A :: Γ) L₁)
    (h₂ : IsCorrectLinking (A.dual :: Δ) L₂) (h : IsComposedLinking Γ Δ A L₁ L₂ L) :
    ∃ (f₀ : Derivation (A :: Γ)) (g₀ : Derivation (A.dual :: Δ)) (L₀ : Links)
      (d₀ : Derivation (Γ ++ Δ)), f₀.MixFree ∧ g₀.MixFree ∧ d₀.MixFree ∧
        LinkEquiv f₀.linking L₁ ∧ LinkEquiv g₀.linking L₂ ∧
        ComposesThrough (f₀.links (cutLeft Γ Δ A)) A (Γ.length + Δ.length)
          (Γ.length + Δ.length + 1) (g₀.links (cutRight Γ Δ A)) L₀ ∧
        LinkEquiv d₀.linking L₀ ∧ LinkEquiv d₀.linking L := by
  obtain ⟨f₀, hf, hf₁⟩ := h₁.exists_derivation
  obtain ⟨g₀, hg, hg₂⟩ := h₂.exists_derivation
  obtain ⟨L₀, d₀, hL₀, hd₀⟩ := exists_composition hMGU f₀ g₀
  refine ⟨f₀, g₀, L₀, d₀, hf, hg, mixFree_of_composes hf hg hd₀, hf₁, hg₂, hL₀, hd₀,
    hd₀.trans ?_⟩
  -- the two composites have equivalent executions, whose vehicles are those of `L₀` and of `L`
  have p₁ := f₀.placedCorrect_left (Δ := Δ)
  have p₂ := g₀.placedCorrect_right (Γ := Γ)
  have q₁ : PlacedCorrect (cutLeft Γ Δ A) (moveLeft Γ Δ L₁) :=
    placedCorrect_left_of_correctMIX h₁.linking h₁.dual
      (ProofStructure.correctMIX_of_correctMLL h₁.correct)
  have q₂ : PlacedCorrect (cutRight Γ Δ A) (moveRight Γ Δ L₂) :=
    placedCorrect_right_of_correctMIX h₂.linking h₂.dual
      (ProofStructure.correctMIX_of_correctMLL h₂.correct)
  obtain ⟨e₁⟩ := ComposesThrough.execution (PlacedCorrect.ends_left p₁)
    (PlacedCorrect.ends_right p₂) cut_leaves_nodup hMGU hL₀ (finiteClasses_cut p₁ p₂)
  obtain ⟨e₂⟩ := ComposesThrough.execution (PlacedCorrect.ends_left q₁)
    (PlacedCorrect.ends_right q₂) cut_leaves_nodup hMGU h.composes (finiteClasses_cut q₁ q₂)
  obtain ⟨a⟩ := linkingVehicle_presentationEquivalent
    (show LinkEquiv (f₀.links (cutLeft Γ Δ A)) (moveLeft Γ Δ L₁) by
      rw [links_cutLeft]
      exact linkEquiv_map _ hf₁)
  obtain ⟨b⟩ := linkingVehicle_presentationEquivalent
    (show LinkEquiv (g₀.links (cutRight Γ Δ A)) (moveRight Γ Δ L₂) by
      rw [links_cutRight]
      exact linkEquiv_map _ hg₂)
  obtain ⟨c⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable)
    ((a.disjointUnion (RawConstellation.PresentationEquiv.refl
      (cutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)))).disjointUnion b)
  exact (linkingVehicle_presentationEquivalent_iff (isLinking_of_linkEquiv hd₀ d₀.isLinking)
    h.linking).mp ⟨(e₁.symm.trans c).trans e₂⟩

include hMGU in
/-- **A composed linking of two correct linkings is correct.** -/
theorem IsComposedLinking.isCorrectLinking (h₁ : IsCorrectLinking (A :: Γ) L₁)
    (h₂ : IsCorrectLinking (A.dual :: Δ) L₂) (h : IsComposedLinking Γ Δ A L₁ L₂ L) :
    IsCorrectLinking (Γ ++ Δ) L := by
  obtain ⟨-, -, -, d₀, -, -, hm, -, -, -, -, hd⟩ := h.exists_derivations hMGU h₁ h₂
  exact isCorrectLinking_of_derivation d₀ hm h.linking hd

include hMGU in
/-- **It is unique**, up to the orientation and order of its pairs. -/
theorem IsComposedLinking.unique (h₁ : IsCorrectLinking (A :: Γ) L₁)
    (h₂ : IsCorrectLinking (A.dual :: Δ) L₂) (h : IsComposedLinking Γ Δ A L₁ L₂ L)
    (h' : IsComposedLinking Γ Δ A L₁ L₂ L') : LinkEquiv L L' := by
  have q₁ : PlacedCorrect (cutLeft Γ Δ A) (moveLeft Γ Δ L₁) :=
    placedCorrect_left_of_correctMIX h₁.linking h₁.dual
      (ProofStructure.correctMIX_of_correctMLL h₁.correct)
  have q₂ : PlacedCorrect (cutRight Γ Δ A) (moveRight Γ Δ L₂) :=
    placedCorrect_right_of_correctMIX h₂.linking h₂.dual
      (ProofStructure.correctMIX_of_correctMLL h₂.correct)
  obtain ⟨e₁⟩ := ComposesThrough.execution (PlacedCorrect.ends_left q₁)
    (PlacedCorrect.ends_right q₂) cut_leaves_nodup hMGU h.composes (finiteClasses_cut q₁ q₂)
  obtain ⟨e₂⟩ := ComposesThrough.execution (PlacedCorrect.ends_left q₁)
    (PlacedCorrect.ends_right q₂) cut_leaves_nodup hMGU h'.composes (finiteClasses_cut q₁ q₂)
  exact (linkingVehicle_presentationEquivalent_iff h.linking h'.linking).mp ⟨e₁.symm.trans e₂⟩

/-- **The composition of the definable arrows is that of the linkings**: for correct linkings `L₁`
of `⊢ A, Γ` and `L₂` of `⊢ A^⊥, Δ`, and arrows `f` and `g` that present their vehicles at the root
placements, the wired cut of `f` and `g`, relocated to the placements of the cut, presents the
vehicle of any composed linking. -/
theorem wiredCut_presents_composed (h₁ : IsCorrectLinking (A :: Γ) L₁)
    (h₂ : IsCorrectLinking (A.dual :: Δ) L₂) (h : IsComposedLinking Γ Δ A L₁ L₂ L)
    {f g : RawConstellation signature} (hf : f.PresentationEquivalent (vehicle (A :: Γ) L₁))
    (hg : g.PresentationEquivalent (vehicle (A.dual :: Δ) L₂)) {ρ₁ ρ₂ : SiteRelocation}
    (m₁ : MovesPlacement ρ₁ (rootPlacement (A :: Γ) 0) (cutLeft Γ Δ A))
    (m₂ : MovesPlacement ρ₂ (rootPlacement (A.dual :: Δ) 0) (cutRight Γ Δ A)) :
    (wiredCut hMGU A (Γ.length + Δ.length, []) (Γ.length + Δ.length + 1, []) (ρ₁.relocate f)
      (ρ₂.relocate g)).PresentationEquivalent (vehicle (Γ ++ Δ) L) := by
  obtain ⟨f₀, g₀, L₀, d₀, hf₀, hg₀, -, hf₁, hg₂, hL₀, hd₀, hd⟩ := h.exists_derivations hMGU h₁ h₂
  obtain ⟨ef⟩ := hf
  obtain ⟨eg⟩ := hg
  obtain ⟨ef₀⟩ := oneVehicle_vehicle f₀ hf₁
  obtain ⟨eg₀⟩ := oneVehicle_vehicle g₀ hg₂
  -- the operands are the vehicles of the two derivations, at the placements of the cut
  obtain ⟨a⟩ := relocate_presentationEquivalent (ρ := ρ₁) ⟨ef.trans ef₀.symm⟩
  obtain ⟨b⟩ := relocate_presentationEquivalent (ρ := ρ₂) ⟨eg.trans eg₀.symm⟩
  have ka : ρ₁.relocate f₀.oneVehicle = oneLinkingVehicle (f₀.links (cutLeft Γ Δ A)) :=
    relocate_links f₀ (map_fst_rootPlacement _ _) m₁
  have kb : ρ₂.relocate g₀.oneVehicle = oneLinkingVehicle (g₀.links (cutRight Γ Δ A)) :=
    relocate_links g₀ (map_fst_rootPlacement _ _) m₂
  rw [ka] at a
  rw [kb] at b
  obtain ⟨e₁⟩ := wiredCut_congr_equivalent hMGU (B := A) (b := (Γ.length + Δ.length, []))
    (b' := (Γ.length + Δ.length + 1, [])) (f := ρ₁.relocate f) (g := ρ₂.relocate g) ⟨a⟩ ⟨b⟩
  have e₂ := wiredCut_vehicles hMGU hf₀ hg₀ hL₀ hd₀ (Θ := rootPlacement (Γ ++ Δ) 0)
    (map_fst_rootPlacement _ _) (cutAll_apart Γ Δ A)
  rw [take_rootPlacement, drop_rootPlacement] at e₂
  obtain ⟨e₂⟩ := e₂
  obtain ⟨e₃⟩ := oneVehicle_vehicle d₀ hd
  exact ⟨(e₁.trans e₂).trans e₃⟩

end Composition

end TranscendentalSyntax.MLL.LocalisedStellar
