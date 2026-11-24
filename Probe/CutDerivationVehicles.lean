import Probe.CutDerivations

/-!
# Probe (research only, #58 C3): the interpretations of derivations with cut are vehicles (E2–E4)

For the interpretation of `Probe/CutDerivations.lean`.

**Without cut** (E2, `CutDerivation.interp_of_cutFree`). The derivations without cut
(`CutDerivation.CutFree`) are the library's derivations without MIX (`toDerivation`, `ofDerivation`,
inverse to each other). The interpretation of one, at any placement, is the polarised vehicle of the
links of the library's derivation there, up to presentation: the unions of the tensor rule are the
appended lists of links.

**Cut-free forms** (`CutDerivation.CutFreeForm`). A cut-free form of a derivation with cut is a
derivation of the library. It keeps the axiom, par, tensor and exchange rules. At a cut it is any
derivation whose linking is the composed linking of the cut-free forms of the two premises, up to
the orientation and order of its pairs (`LinkEquiv`). Composed is the library's `ComposesThrough`:
the list of the links of the two premises at the library's cut placements (`cutLeft`, `cutRight`)
and of the cut wires contracts (`PairReduces`) to the links of the composed linking. Every
derivation has a cut-free form (`exists_cutFreeForm`, with `hMGU`), it has no MIX
(`CutFreeForm.mixFree`), and the only cut-free form of a derivation without cut is itself
(`cutFreeForm_iff`).

**With cut** (E3, `CutDerivation.interp_of_cutFreeForm`). The interpretation of a derivation with
cut, at every apart placement of its sequent, is the polarised vehicle of the links there of any
cut-free form, up to presentation (`PresentationEquivalent`: the equality obtained is finer than
`PlainSiteEquivalent`). By induction on the derivation. At a cut (`wiredCut_vehicles`):
- a relocation moves the library's cut placement onto the two fresh addresses and the placement
  (`exists_moves`), the vehicles of the premises at the one are those at the other, relocated
  (`relocate_links`), and so are the cut wires;
- the wired cut is its executed form (`exWiredCut_equivalent`), and execution commutes with
  relocation (`execution_relocate`);
- the execution of the library's cut composite is the vehicle of the cut-free form
  (`execution_of_composes`: the proof of the library's `cut_execution`, with the derivation of a
  given composed linking in place of some derivation);
- the freezing changes nothing, since this vehicle has no ray at the cut's sites
  (`freeze_eq_self`).

So a derivation with cut has the interpretation of its cut-free forms, read as derivations without
cut (`interp_equivalent_ofDerivation`), and E1's two equalities hold up to presentation
(`interp_moves_equivalent`, `interp_cut_equivalent`).

**What is known of the links of a cut-free form.** At a cut its linking is the composed linking `L`
of the premises' cut-free forms, up to `LinkEquiv`; a derivation's links have their leaf of `Xᵢ`
first, so it is `L` oriented, up to order (the library's `perm_orient`). No cut elimination on
derivations is defined here, and a cut-free form is not stated to be a normal form of one. What is
missing for that, on the library's side: a proof structure with cuts for a derivation with cut, and
the statement that the normal form of its cut elimination (`CutStep`) has the composed linking as
its axioms, which the library lists as not proved (`LocatedCutElimination`).

**When two interpretations are equal** (E4, `CutDerivation.interp_same_iff`). Let `d` and `d'` be
derivations with cut of one sequent, with cut-free forms `d₀` and `d₀'`. At every apart placement,
the interpretations of `d` and `d'` are `PlainSiteEquivalent` exactly when the linkings of `d₀` and
`d₀'` are `SignedLinkEquiv`, the same pairs up to order. For the linkings of derivations this is the
library's `LinkEquiv`, the same up to order and orientation (`signedLinkEquiv_linking_iff`). It is
proved from the library's `oneLinkingVehicle_presentationEquivalent_iff`. Vehicles have no plain
ray, so for them `PlainSiteEquivalent` is the equivalence of presentations
(`vehicles_plainSiteEquivalent_iff`), and so it is for the interpretations of derivations
(`interp_plainSiteEquivalent_iff`, `interp_equivalent_iff`). With `d = d'`: the linking of a
cut-free form is unique up to order (`cutFreeForm_unique`, through the interpretation, so with
`hMGU`). In this sense the interpretation identifies exactly the derivations whose cut-free forms
have the same linking.

**Not claimed.** That every member, or every admissible member, of a sequent is the interpretation
of a derivation of it: every nonempty sequent has an admissible member that is not, and `⊢ Xᵢ` has
an admissible member and no derivation (`Probe/CutDerivationExamples.lean`). That the derivations up
to this equality are a free category, or that this is a semantics of proof nets with cuts: the
statements above are about derivations and the linkings of their cut-free forms.

`hMGU` is an argument of the interpretation. Scope: the localised stellar model of
`Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeDerivations

open SourceStellar LocalisedStellar ProofLikeStructure
open LocalisedStellar.CutWiring (etaWires oneCutWiring_eq_ofPairs)
open LocalisedStellar.TreeExecution (freeze rayRef_mapRays)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves relocate_cutWires
  relocate_compose execution_relocate mapRays_equiv rename_ray forgetSite forgetSite_of_not_plain
  located_compose located_ofPairs)
open LocalisedStellar.BlockFacts (freshIndex)
open LocalisedStellar.FrozenCutStages (siteOr)
open ProbeFrozenCut

/-! ## Cut-free derivations (E2) -/

namespace CutDerivation

/-- **A derivation without cut.** -/
def CutFree : {Γ : List Formula} → CutDerivation Γ → Prop
  | _, .ax _ => True
  | _, .par d => CutFree d
  | _, .tensor d e => CutFree d ∧ CutFree e
  | _, .exch _ d => CutFree d
  | _, .cut _ _ => False

/-- **The library's derivation** of a derivation without cut. -/
def toDerivation : {Γ : List Formula} → (d : CutDerivation Γ) → CutFree d → Derivation Γ
  | _, .ax i, _ => .ax i
  | _, .par d, h => .par (toDerivation d h)
  | _, .tensor d e, h => .tensor (toDerivation d h.1) (toDerivation e h.2)
  | _, .exch Γ d, h => .exch Γ (toDerivation d h)
  | _, .cut _ _, h => h.elim

/-- **It has no MIX.** -/
theorem toDerivation_mixFree : ∀ {Γ : List Formula} (d : CutDerivation Γ) (h : CutFree d),
    (toDerivation d h).MixFree
  | _, .ax _, _ => trivial
  | _, .par d, h => toDerivation_mixFree d h
  | _, .tensor d e, h => ⟨toDerivation_mixFree d h.1, toDerivation_mixFree e h.2⟩
  | _, .exch _ d, h => toDerivation_mixFree d h
  | _, .cut _ _, h => h.elim

/-- **The derivation without cut of a library's derivation without MIX.** -/
def ofDerivation : {Γ : List Formula} → (d : Derivation Γ) → d.MixFree → CutDerivation Γ
  | _, .ax i, _ => .ax i
  | _, .par d, h => .par (ofDerivation d h)
  | _, .tensor d e, h => .tensor (ofDerivation d h.1) (ofDerivation e h.2)
  | _, .mix _ _, h => h.elim
  | _, .exch Γ d, h => .exch Γ (ofDerivation d h)

theorem ofDerivation_cutFree : ∀ {Γ : List Formula} (d : Derivation Γ) (h : d.MixFree),
    CutFree (ofDerivation d h)
  | _, .ax _, _ => trivial
  | _, .par d, h => ofDerivation_cutFree d h
  | _, .tensor d e, h => ⟨ofDerivation_cutFree d h.1, ofDerivation_cutFree e h.2⟩
  | _, .mix _ _, h => h.elim
  | _, .exch _ d, h => ofDerivation_cutFree d h

/-- **The two are inverse**: the derivations without cut are the library's derivations without
MIX. -/
theorem toDerivation_ofDerivation : ∀ {Γ : List Formula} (d : Derivation Γ) (h : d.MixFree),
    toDerivation (ofDerivation d h) (ofDerivation_cutFree d h) = d
  | _, .ax _, _ => rfl
  | _, .par d, h => congrArg Derivation.par (toDerivation_ofDerivation d h)
  | _, .tensor d e, h => by
      show Derivation.tensor _ _ = _
      rw [toDerivation_ofDerivation d h.1, toDerivation_ofDerivation e h.2]
  | _, .mix _ _, h => h.elim
  | _, .exch Γ d, h => congrArg (Derivation.exch Γ) (toDerivation_ofDerivation d h)

theorem ofDerivation_toDerivation : ∀ {Γ : List Formula} (d : CutDerivation Γ) (h : CutFree d),
    ofDerivation (toDerivation d h) (toDerivation_mixFree d h) = d
  | _, .ax _, _ => rfl
  | _, .par d, h => congrArg CutDerivation.par (ofDerivation_toDerivation d h)
  | _, .tensor d e, h => by
      show CutDerivation.tensor _ _ = _
      rw [ofDerivation_toDerivation d h.1, ofDerivation_toDerivation e h.2]
  | _, .exch Γ d, h => congrArg (CutDerivation.exch Γ) (ofDerivation_toDerivation d h)
  | _, .cut _ _, h => h.elim

end CutDerivation

/-- **The polarised vehicle of no link is the empty constellation.** -/
theorem oneLinkingVehicle_nil : oneLinkingVehicle [] = emptyConstellation signature := by
  funext i
  simp [oneLinkingVehicle, RawConstellation.ofList, emptyConstellation]

section CutFree

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **E2: the interpretation of a derivation without cut** is the polarised vehicle of the links of
the library's derivation, at every placement, as a presentation. -/
theorem CutDerivation.interp_of_cutFree : ∀ {Γ : List Formula} (d : CutDerivation Γ)
    (h : d.CutFree) (Θ : Placement),
    (d.interp hMGU Θ).PresentationEquivalent (oneLinkingVehicle ((d.toDerivation h).links Θ))
  | _, .ax _, _, [] => by
      show (emptyConstellation signature).PresentationEquivalent (oneLinkingVehicle [])
      rw [oneLinkingVehicle_nil]
      exact ⟨RawConstellation.PresentationEquiv.refl _⟩
  | _, .ax _, _, [_] => by
      show (emptyConstellation signature).PresentationEquivalent (oneLinkingVehicle [])
      rw [oneLinkingVehicle_nil]
      exact ⟨RawConstellation.PresentationEquiv.refl _⟩
  | _, .ax _, _, [(_, _), (_, _)] => ⟨RawConstellation.PresentationEquiv.refl _⟩
  | _, .ax _, _, _ :: _ :: _ :: _ => by
      show (emptyConstellation signature).PresentationEquivalent (oneLinkingVehicle [])
      rw [oneLinkingVehicle_nil]
      exact ⟨RawConstellation.PresentationEquiv.refl _⟩
  | _, .par d, h, (_, w) :: Θ => interp_of_cutFree d h (_ :: _ :: Θ)
  | _, .par _, _, [] => by
      show (emptyConstellation signature).PresentationEquivalent (oneLinkingVehicle [])
      rw [oneLinkingVehicle_nil]
      exact ⟨RawConstellation.PresentationEquiv.refl _⟩
  | _, .tensor (Γ := Γ) d e, h, (_, w) :: Θ => by
      obtain ⟨e₁⟩ := interp_of_cutFree d h.1 ((_, child w .left) :: Θ.take Γ.length)
      obtain ⟨e₂⟩ := interp_of_cutFree e h.2 ((_, child w .right) :: Θ.drop Γ.length)
      exact ⟨(e₁.disjointUnion e₂).trans (oneLinkingVehicle_append _ _).symm⟩
  | _, .tensor _ _, _, [] => by
      show (emptyConstellation signature).PresentationEquivalent (oneLinkingVehicle [])
      rw [oneLinkingVehicle_nil]
      exact ⟨RawConstellation.PresentationEquiv.refl _⟩
  | _, .exch Γ d, h, Θ => interp_of_cutFree d h (swapAt Γ.length Θ)
  | _, .cut _ _, h, _ => h.elim

end CutFree

/-! ## The links of a derivation at a moved placement -/

section Links

variable {ρ : SiteRelocation}

/-- **The links of a derivation at a moved placement** are its links, moved. -/
theorem links_moves : ∀ {Γ : List Formula} (d : Derivation Γ) {Θ Θ' : Placement}
    {ρ : SiteRelocation}, Θ.map Prod.fst = Γ → Moves ρ Θ Θ' →
      (d.links Θ).map (fun e => (ρ.map (.address e.1), ρ.map (.address e.2))) =
        (d.links Θ').map (fun e => (StableSite.address e.1, StableSite.address e.2))
  | _, .ax i, Θ, Θ', ρ, hΘ, hρ => by
      match Θ, Θ', hΘ, hρ with
      | [(C, u), (D, v)], _, hΘ, .cons _ hu (.cons _ hv .nil) =>
        show [(ρ.map _, ρ.map _)] = [(StableSite.address _, StableSite.address _)]
        rw [hu.root, hv.root]
  | _, .par (A := A) (B := B) d, Θ, Θ', ρ, hΘ, hρ => by
      match Θ, Θ', hΘ, hρ with
      | (C, w) :: Θ, (_, w') :: Θ', hΘ, .cons _ hw t =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        exact links_moves d (by simp [hΘ])
          (.cons A (hw.child .left) (.cons B (hw.child .right) t))
  | _, .tensor (A := A) (B := B) (Γ := Γ) d e, Θ, Θ', ρ, hΘ, hρ => by
      match Θ, Θ', hΘ, hρ with
      | (C, w) :: Θ, (_, w') :: Θ', hΘ, .cons _ hw t =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        have e₁ := links_moves d (by simp only [List.map_cons, map_fst_take hΘ])
          (.cons A (hw.child .left) (moves_take t Γ.length))
        have e₂ := links_moves e (by simp only [List.map_cons, map_fst_drop hΘ])
          (.cons B (hw.child .right) (moves_drop t Γ.length))
        simp only [Derivation.links, List.map_append]
        rw [e₁, e₂]
  | _, .mix (Γ := Γ) d e, Θ, Θ', ρ, hΘ, hρ => by
      have e₁ := links_moves d (map_fst_take hΘ) (moves_take hρ Γ.length)
      have e₂ := links_moves e (map_fst_drop hΘ) (moves_drop hρ Γ.length)
      simp only [Derivation.links, List.map_append]
      rw [e₁, e₂]
  | _, .exch Γ (A := A) (B := B) (Δ := Δ) d, Θ, Θ', ρ, hΘ, hρ => by
      have hfst : (swapAt Γ.length Θ).map Prod.fst = Γ ++ A :: B :: Δ := by
        rw [map_swapAt, hΘ, swapAt_append]
      exact links_moves d hfst (moves_swapAt hρ Γ.length)

/-- **The vehicle of a derivation at a moved placement** is its vehicle, relocated. -/
theorem relocate_links {Γ : List Formula} (d : Derivation Γ) {Θ Θ' : Placement}
    (hΘ : Θ.map Prod.fst = Γ) (hρ : Moves ρ Θ Θ') :
    ρ.relocate (oneLinkingVehicle (d.links Θ)) = oneLinkingVehicle (d.links Θ') := by
  rw [oneLinkingVehicle_eq_ofPairs, oneLinkingVehicle_eq_ofPairs, relocate_ofPairs, List.map_map]
  have hw := congrArg (List.map fun s : StableSite × StableSite => ((true, s.1), (false, s.2)))
    (links_moves d hΘ hρ)
  rw [List.map_map, List.map_map] at hw
  exact congrArg ofPairs hw

/-- **The rays of a vehicle are site rays**, at some site. -/
theorem located_vehicle (L : Links) : Located (fun _ => True) (oneLinkingVehicle L) := by
  rw [oneLinkingVehicle_eq_ofPairs]
  exact located_ofPairs _

/-- **The vehicle of a derivation without MIX is a member**, at every apart placement: the cut-free
soundness at the root placement (`oneVehicle_mem_sequent`), relocated. -/
theorem placed_links_vehicle {Γ : List Formula} (d : Derivation Γ) (hm : d.MixFree) {Θ : Placement}
    (hΘ : Θ.map Prod.fst = Γ) (hap : PlacedApart Θ) : placed Θ (oneLinkingVehicle (d.links Θ)) := by
  obtain ⟨σ, hσ⟩ := exists_moves (Θ := rootPlacement Γ 0) (Θ' := Θ)
    (by rw [map_fst_rootPlacement, hΘ]) (rootPlacement_apart Γ 0) hap
  rw [← relocate_links d (map_fst_rootPlacement Γ 0) hσ]
  exact hσ.placed_iff.mpr (oneVehicle_mem_sequent d hm)

end Links

/-! ## The composed linking of a cut -/

section Composition

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Γ Δ : List Formula} {A : Formula}

/-- **The executed cut of two derivations is the vehicle of any derivation whose linking is the
composed linking**, up to the orientation and order of its pairs. The library's `cut_execution` says
that some derivation without MIX has this vehicle; its proof gives this one, for derivations with or
without MIX, and any linking `L` to which the cut composite contracts (`ComposesThrough`). -/
theorem execution_of_composes (d' : Derivation (A :: Γ)) (d : Derivation (A.dual :: Δ)) {L : Links}
    (hL : ComposesThrough (d'.links (cutLeft Γ Δ A)) A (Γ.length + Δ.length)
      (Γ.length + Δ.length + 1) (d.links (cutRight Γ Δ A)) L)
    (d₀ : Derivation (Γ ++ Δ)) (hd₀ : LinkEquiv d₀.linking L) :
    (rayInjectiveExecutionRaw hMGU (compose (oneLinkingVehicle (d'.links (cutLeft Γ Δ A)))
      (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
      (oneLinkingVehicle (d.links (cutRight Γ Δ A)))) selectStable).PresentationEquivalent
      d₀.oneVehicle := by
  have h₁ := d'.placedCorrect_left (Δ := Δ)
  have h₂ := d.placedCorrect_right (Γ := Γ)
  have hnd := cutCompositePairs_nodup (PlacedCorrect.ends_left h₁) (PlacedCorrect.ends_right h₂)
    cut_leaves_nodup
  have hpr := pairReduces_flipPairAt (N := cutAllNegSites Γ Δ A) hL
  rw [← oneCompositePairs_eq d' d] at hpr
  have hnd' : (pairEnds (oneCompositePairs (d'.links (cutLeft Γ Δ A)) A (Γ.length + Δ.length)
      (Γ.length + Δ.length + 1) (d.links (cutRight Γ Δ A)))).Nodup := by
    rw [oneCompositePairs_eq]
    exact pairEnds_map_flipPairAt_nodup hnd
  have hf : (ofPairs (oneCompositePairs (d'.links (cutLeft Γ Δ A)) A (Γ.length + Δ.length)
      (Γ.length + Δ.length + 1) (d.links (cutRight Γ Δ A)))).FiniteClasses selectStable := by
    refine finiteClasses_of_multiForest hnd' ?_
    rw [oneCompositePairs_eq, vertexEdges_map_flipPairAt]
    exact (multiForest_cutComposite h₁ h₂ fun _ => false).of_append_left
  obtain ⟨⟨ex⟩, -⟩ :=
    PairReduces.execution hMGU hpr (linkless_flipPairAt (linkless_linkPairs L)) hnd' hf
  obtain ⟨a⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable)
    (oneCompose_presentationEquiv (d'.links (cutLeft Γ Δ A)) A (Γ.length + Δ.length)
      (Γ.length + Δ.length + 1) (d.links (cutRight Γ Δ A)))
  obtain ⟨b⟩ := flipped_vehicle (A := A) d₀ hd₀
  exact ⟨a.trans (ex.trans b)⟩

include hMGU in
/-- **Two derivations compose**: the cut composite of their links contracts to a linking, and some
derivation of the conclusion has that linking, up to the orientation and order of its pairs. -/
theorem exists_composition (d' : Derivation (A :: Γ)) (d : Derivation (A.dual :: Δ)) :
    ∃ (L : Links) (d₀ : Derivation (Γ ++ Δ)),
      ComposesThrough (d'.links (cutLeft Γ Δ A)) A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)
        (d.links (cutRight Γ Δ A)) L ∧ LinkEquiv d₀.linking L := by
  obtain ⟨L, hL, hlink, hd, hc, -⟩ := exists_correct_composition (d'.placedCorrect_left (Δ := Δ))
    (d.placedCorrect_right (Γ := Γ)) hMGU
  -- `⊢ Γ, Δ` is not empty: the composite has a star and contracts to `L`'s
  have hne : Γ ++ Δ ≠ [] := by
    intro h0
    have hL0 : L = [] := by
      have := hlink.length_eq
      rw [h0] at this
      simp only [leafVertices, List.length_nil] at this
      rw [show (L.flatMap fun e => [e.1, e.2]) = linkEnds L from rfl, length_linkEnds] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    have h00 := pairReduces_nil hL (by rw [hL0]; rfl)
    unfold cutCompositePairs at h00
    have := d'.links_ne_nil (cutLeft Γ Δ A) (by simp [map_fst_rootPlacement])
    simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at h00
    exact this h00.1.1
  obtain ⟨d₀, hd₀⟩ := MLL.exists_derivation_of_correctMIX hne hlink hd hc
  exact ⟨L, d₀, hL, hd₀⟩

/-- **The derivation of the composed linking has no MIX** when the two have none. -/
theorem mixFree_of_composes {d' : Derivation (A :: Γ)} (hm' : d'.MixFree)
    {d : Derivation (A.dual :: Δ)} (hm : d.MixFree) {L : Links} {d₀ : Derivation (Γ ++ Δ)}
    (hd₀ : LinkEquiv d₀.linking L) : d₀.MixFree := by
  refine mixFree_of_cut d' hm' d hm (L := L) ?_ d₀ hd₀
  obtain ⟨C, hC, hp⟩ := UnorientedPerm.of_linkEquiv hd₀
  exact (hC.ends_perm.trans (hp.flatMap_right _)).symm.trans d₀.isLinking

end Composition

/-! ## The cut-free forms of a derivation with cut (E3) -/

namespace CutDerivation

/-- **A cut-free form of a derivation with cut.** The rules other than the cut are kept. At a cut,
it is any derivation whose linking is the composed linking of the cut-free forms of the premises, up
to the orientation and order of its pairs: the linking to which the cut composite of their links, at
the library's cut placements, contracts (`ComposesThrough`). -/
def CutFreeForm : {Γ : List Formula} → CutDerivation Γ → Derivation Γ → Prop
  | _, .ax i, d₀ => d₀ = .ax i
  | _, .par d, d₀ => ∃ e₀, CutFreeForm d e₀ ∧ d₀ = .par e₀
  | _, .tensor d e, d₀ => ∃ f₀ g₀, CutFreeForm d f₀ ∧ CutFreeForm e g₀ ∧ d₀ = .tensor f₀ g₀
  | _, .exch Γ d, d₀ => ∃ e₀, CutFreeForm d e₀ ∧ d₀ = .exch Γ e₀
  | _, .cut (A := A) (Γ := Γ) (Δ := Δ) d e, d₀ =>
      ∃ (f₀ : Derivation (A :: Γ)) (g₀ : Derivation (A.dual :: Δ)) (L : Links),
        CutFreeForm d f₀ ∧ CutFreeForm e g₀ ∧
          ComposesThrough (f₀.links (cutLeft Γ Δ A)) A (Γ.length + Δ.length)
            (Γ.length + Δ.length + 1) (g₀.links (cutRight Γ Δ A)) L ∧ LinkEquiv d₀.linking L

/-- **A cut-free form has no MIX.** -/
theorem CutFreeForm.mixFree : ∀ {Γ : List Formula} (d : CutDerivation Γ) {d₀ : Derivation Γ},
    d.CutFreeForm d₀ → d₀.MixFree
  | _, .ax _, _, h => by
      subst h
      exact trivial
  | _, .par d, _, h => by
      obtain ⟨_, h, rfl⟩ := h
      exact CutFreeForm.mixFree d h
  | _, .tensor d e, _, h => by
      obtain ⟨_, _, h, h', rfl⟩ := h
      exact ⟨CutFreeForm.mixFree d h, CutFreeForm.mixFree e h'⟩
  | _, .exch _ d, _, h => by
      obtain ⟨_, h, rfl⟩ := h
      exact CutFreeForm.mixFree d h
  | _, .cut d e, _, h => by
      obtain ⟨_, _, _, h, h', _, hd⟩ := h
      exact mixFree_of_composes (CutFreeForm.mixFree d h) (CutFreeForm.mixFree e h') hd

/-- **The cut-free forms of a derivation without cut**: the library's derivation, and nothing
else. -/
theorem cutFreeForm_iff : ∀ {Γ : List Formula} (d : CutDerivation Γ) (h : d.CutFree)
    {d₀ : Derivation Γ}, d.CutFreeForm d₀ ↔ d₀ = d.toDerivation h
  | _, .ax _, _, _ => Iff.rfl
  | _, .par d, h, _ => by
      constructor
      · rintro ⟨e₀, he, rfl⟩
        exact congrArg Derivation.par ((cutFreeForm_iff d h).mp he)
      · rintro rfl
        exact ⟨_, (cutFreeForm_iff d h).mpr rfl, rfl⟩
  | _, .tensor d e, h, _ => by
      constructor
      · rintro ⟨f₀, g₀, hf, hg, rfl⟩
        rw [(cutFreeForm_iff d h.1).mp hf, (cutFreeForm_iff e h.2).mp hg]
        rfl
      · rintro rfl
        exact ⟨_, _, (cutFreeForm_iff d h.1).mpr rfl, (cutFreeForm_iff e h.2).mpr rfl, rfl⟩
  | _, .exch Γ d, h, _ => by
      constructor
      · rintro ⟨e₀, he, rfl⟩
        exact congrArg (Derivation.exch Γ) ((cutFreeForm_iff d h).mp he)
      · rintro rfl
        exact ⟨_, (cutFreeForm_iff d h).mpr rfl, rfl⟩
  | _, .cut _ _, h, _ => h.elim

end CutDerivation

section Forms

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **Every derivation with cut has a cut-free form.** -/
theorem CutDerivation.exists_cutFreeForm : ∀ {Γ : List Formula} (d : CutDerivation Γ),
    ∃ d₀ : Derivation Γ, d.CutFreeForm d₀
  | _, .ax i => ⟨.ax i, rfl⟩
  | _, .par d =>
      let ⟨e₀, h⟩ := exists_cutFreeForm d
      ⟨.par e₀, e₀, h, rfl⟩
  | _, .tensor d e =>
      let ⟨f₀, h⟩ := exists_cutFreeForm d
      let ⟨g₀, h'⟩ := exists_cutFreeForm e
      ⟨.tensor f₀ g₀, f₀, g₀, h, h', rfl⟩
  | _, .exch Γ d =>
      let ⟨e₀, h⟩ := exists_cutFreeForm d
      ⟨.exch Γ e₀, e₀, h, rfl⟩
  | _, .cut d e =>
      let ⟨f₀, h⟩ := exists_cutFreeForm d
      let ⟨g₀, h'⟩ := exists_cutFreeForm e
      let ⟨L, d₀, hL, hd⟩ := exists_composition hMGU f₀ g₀
      ⟨d₀, f₀, g₀, L, h, h', hL, hd⟩

theorem take_rootPlacement (Γ Δ : List Formula) :
    (rootPlacement (Γ ++ Δ) 0).take Γ.length = rootPlacement Γ 0 := by
  have hl : (rootPlacement Γ 0).length = Γ.length := by
    rw [← List.length_map (f := Prod.fst), map_fst_rootPlacement]
  rw [rootPlacement_append, List.take_left' hl]

theorem drop_rootPlacement (Γ Δ : List Formula) :
    (rootPlacement (Γ ++ Δ) 0).drop Γ.length = rootPlacement Δ Γ.length := by
  have hl : (rootPlacement Γ 0).length = Γ.length := by
    rw [← List.length_map (f := Prod.fst), map_fst_rootPlacement]
  rw [rootPlacement_append, List.drop_left' hl, Nat.zero_add]

/-- **E3 at a cut**: the wired cut, at two fresh addresses, of the vehicles of two derivations
without MIX is the vehicle of any derivation whose linking is their composed linking, up to
presentation. -/
theorem wiredCut_vehicles {A : Formula} {Γ Δ : List Formula} {f₀ : Derivation (A :: Γ)}
    {g₀ : Derivation (A.dual :: Δ)} (hf : f₀.MixFree) (hg : g₀.MixFree) {L : Links}
    (hL : ComposesThrough (f₀.links (cutLeft Γ Δ A)) A (Γ.length + Δ.length)
      (Γ.length + Δ.length + 1) (g₀.links (cutRight Γ Δ A)) L)
    {d₀ : Derivation (Γ ++ Δ)} (hd : LinkEquiv d₀.linking L) {Θ : Placement}
    (hΘ : Θ.map Prod.fst = Γ ++ Δ) {w w' : SequentVertex}
    (hap : PlacedApart ((A, w) :: (A.dual, w') :: Θ)) :
    (wiredCut hMGU A w w' (oneLinkingVehicle (f₀.links ((A, w) :: Θ.take Γ.length)))
      (oneLinkingVehicle (g₀.links ((A.dual, w') :: Θ.drop Γ.length)))).PresentationEquivalent
      (oneLinkingVehicle (d₀.links Θ)) := by
  have hne : Γ.length + Δ.length ≠ Γ.length + Δ.length + 1 := by omega
  -- a relocation that moves the library's cut placement onto this one
  obtain ⟨σ, hσ⟩ := exists_moves (Θ := cutAll Γ Δ A) (Θ' := (A, w) :: (A.dual, w') :: Θ)
    (by simp only [cutAll, List.map_cons, map_fst_rootPlacement, hΘ]) (cutAll_apart Γ Δ A) hap
  match hσ with
  | .cons _ hw (.cons _ hw' t) =>
    have tl : Moves σ (rootPlacement Γ 0) (Θ.take Γ.length) := by
      have := moves_take t Γ.length
      rwa [take_rootPlacement] at this
    have tr : Moves σ (rootPlacement Δ Γ.length) (Θ.drop Γ.length) := by
      have := moves_drop t Γ.length
      rwa [drop_rootPlacement] at this
    have mL : Moves σ (cutLeft Γ Δ A) ((A, w) :: Θ.take Γ.length) := .cons A hw tl
    have mR : Moves σ (cutRight Γ Δ A) ((A.dual, w') :: Θ.drop Γ.length) := .cons A.dual hw' tr
    have eL := relocate_links f₀ (by simp only [cutLeft, List.map_cons, map_fst_rootPlacement]) mL
    have eR := relocate_links g₀ (by simp only [cutRight, List.map_cons, map_fst_rootPlacement]) mR
    have e₀ := relocate_links d₀ (map_fst_rootPlacement (Γ ++ Δ) 0) t
    -- the executed form of the cut
    have hP := placed_links_vehicle f₀ hf (Θ := (A, w) :: Θ.take Γ.length)
      (by simp only [List.map_cons, map_fst_take hΘ])
      (hap.sublist (.cons_cons _ (.cons _ (List.take_sublist _ _))))
    have hQ := placed_links_vehicle g₀ hg (Θ := (A.dual, w') :: Θ.drop Γ.length)
      (by simp only [List.map_cons, map_fst_drop hΘ])
      (hap.sublist (.cons _ (.cons_cons _ (List.drop_sublist _ _))))
    have hs : PlacedApart ((A, w) :: (A, w') :: (Θ.take Γ.length ++ Θ.drop Γ.length)) := by
      rw [List.take_append_drop]
      exact placedApart_of_snd_sublist (by simp only [List.map_cons]; exact List.Sublist.refl _) hap
    obtain ⟨a⟩ := exWiredCut_equivalent hMGU hs hP hQ
    -- the executed cut is the relocated one
    have hK : oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1) =
        ofPairs (CutWiring.cutWirePairs A (Γ.length + Δ.length, [])
          (Γ.length + Δ.length + 1, [])) := oneCutWiring_eq_ofPairs A hne
    have hc : compose (oneLinkingVehicle (f₀.links ((A, w) :: Θ.take Γ.length))) (wiring A w w')
        (oneLinkingVehicle (g₀.links ((A.dual, w') :: Θ.drop Γ.length))) =
        σ.relocate (compose (oneLinkingVehicle (f₀.links (cutLeft Γ Δ A)))
          (oneCutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
          (oneLinkingVehicle (g₀.links (cutRight Γ Δ A)))) := by
      rw [relocate_compose, hK, relocate_cutWires A hw hw', eL, eR]
    have hloc := located_compose (located_vehicle (f₀.links (cutLeft Γ Δ A)))
      (located_ofPairs (CutWiring.cutWirePairs A
        (Γ.length + Δ.length, []) (Γ.length + Δ.length + 1, [])))
      (located_vehicle (g₀.links (cutRight Γ Δ A)))
    rw [← hK] at hloc
    obtain ⟨b⟩ := execution_relocate hMGU (ρ := σ) hloc
    obtain ⟨c⟩ := execution_of_composes hMGU f₀ g₀ hL d₀ hd
    have c' := mapRays_equiv (g := σ.ray) (fun π t => rename_ray π.forward t) c
    have e₁ : (rayInjectiveExecutionRaw hMGU (compose
        (oneLinkingVehicle (f₀.links ((A, w) :: Θ.take Γ.length))) (wiring A w w')
        (oneLinkingVehicle (g₀.links ((A.dual, w') :: Θ.drop Γ.length))))
        selectStable).PresentationEquivalent (oneLinkingVehicle (d₀.links Θ)) := by
      rw [hc, ← e₀]
      exact ⟨b.trans c'⟩
    -- and freezing changes nothing
    have hm := (placed_links_vehicle d₀ (mixFree_of_composes hf hg hd) hΘ hap.tail.tail).1.2
    have hI : Apart (siteOr (formulaSites A w) (formulaSites A w')) (placedSites Θ) := by
      rintro ℓ (h | h) ⟨c, hc, h'⟩
      · exact hap.head c (List.mem_cons_of_mem _ hc) ℓ (formulaSites_below _ _ h)
          (formulaSites_below _ _ h')
      · exact hap.tail.head c hc ℓ (formulaSites_below _ _ h) (formulaSites_below _ _ h')
    obtain ⟨e⟩ := e₁
    have f := FrozenCutChecks.freeze_equiv (siteOr (formulaSites A w) (formulaSites A w')) e
    rw [FrozenCutChecks.freeze_eq_self hI hm] at f
    exact ⟨a.symm.trans f⟩

/-- **E3: the interpretation of a derivation with cut is the vehicle of any cut-free form**, at
every apart placement, up to presentation. -/
theorem CutDerivation.interp_of_cutFreeForm : ∀ {Γ : List Formula} (d : CutDerivation Γ)
    {d₀ : Derivation Γ}, d.CutFreeForm d₀ → ∀ (Θ : Placement), Θ.map Prod.fst = Γ →
      PlacedApart Θ → (d.interp hMGU Θ).PresentationEquivalent (oneLinkingVehicle (d₀.links Θ))
  | _, .ax i, _, h, Θ, hΘ, _ => by
      subst h
      match Θ, hΘ with
      | [(_, _), (_, _)], _ => exact ⟨RawConstellation.PresentationEquiv.refl _⟩
  | _, .par d, _, h, Θ, hΘ, hap => by
      obtain ⟨_, h, rfl⟩ := h
      match Θ, hΘ, hap with
      | (C, w) :: Θ, hΘ, hap =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        exact interp_of_cutFreeForm d h _ (by simp [hΘ]) hap.children
  | _, .tensor (A := A) (B := B) (Γ := Γ) d e, _, h, Θ, hΘ, hap => by
      obtain ⟨_, _, h, h', rfl⟩ := h
      match Θ, hΘ, hap with
      | (C, w) :: Θ, hΘ, hap =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        have h₁ : PlacedApart ((A, child w .left) :: Θ.take Γ.length) :=
          hap.child .left A (fun _ => List.mem_of_mem_take) (hap.tail.take _)
        have h₂ : PlacedApart ((B, child w .right) :: Θ.drop Γ.length) :=
          hap.child .right B (fun _ => List.mem_of_mem_drop) (hap.tail.drop _)
        obtain ⟨e₁⟩ := interp_of_cutFreeForm d h _
          (by simp only [List.map_cons, map_fst_take hΘ]) h₁
        obtain ⟨e₂⟩ := interp_of_cutFreeForm e h' _
          (by simp only [List.map_cons, map_fst_drop hΘ]) h₂
        exact ⟨(e₁.disjointUnion e₂).trans (oneLinkingVehicle_append _ _).symm⟩
  | _, .exch Γ (A := A) (B := B) (Δ := Δ) d, _, h, Θ, hΘ, hap => by
      obtain ⟨_, h, rfl⟩ := h
      have hfst : (swapAt Γ.length Θ).map Prod.fst = Γ ++ A :: B :: Δ := by
        rw [map_swapAt, hΘ, swapAt_append]
      exact interp_of_cutFreeForm d h _ hfst (hap.perm (swapAt_perm _ _))
  | _, .cut (A := A) (Γ := Γ) (Δ := Δ) d e, _, h, Θ, hΘ, hap => by
      obtain ⟨f₀, g₀, L, h, h', hL, hd⟩ := h
      have hf := placedApart_fresh A A.dual hap
      have h₁ : PlacedApart ((A, (freshIndex Θ, [])) :: Θ.take Γ.length) :=
        (hf.sublist (.cons_cons _ (.cons _ (List.take_sublist _ _))))
      have h₂ : PlacedApart ((A.dual, (freshIndex Θ + 1, [])) :: Θ.drop Γ.length) :=
        (hf.sublist (.cons _ (.cons_cons _ (List.drop_sublist _ _))))
      have e₁ := interp_of_cutFreeForm d h _ (by simp only [List.map_cons, map_fst_take hΘ]) h₁
      have e₂ := interp_of_cutFreeForm e h' _ (by simp only [List.map_cons, map_fst_drop hΘ]) h₂
      obtain ⟨a⟩ := wiredCut_congr_equivalent hMGU (B := A) (b := (freshIndex Θ, []))
        (b' := (freshIndex Θ + 1, [])) e₁ e₂
      obtain ⟨b⟩ := wiredCut_vehicles hMGU (CutDerivation.CutFreeForm.mixFree d h)
        (CutDerivation.CutFreeForm.mixFree e h') hL hd hΘ hf
      exact ⟨a.trans b⟩

/-- **E3: the interpretation of a derivation with cut is the vehicle of a derivation without cut or
MIX** of the same sequent, one of its cut-free forms, at every apart placement and up to
presentation. -/
theorem CutDerivation.exists_interp_vehicle {Γ : List Formula} (d : CutDerivation Γ) :
    ∃ d₀ : Derivation Γ, d.CutFreeForm d₀ ∧ d₀.MixFree ∧
      ∀ Θ : Placement, Θ.map Prod.fst = Γ → PlacedApart Θ →
        (d.interp hMGU Θ).PresentationEquivalent (oneLinkingVehicle (d₀.links Θ)) := by
  obtain ⟨d₀, h⟩ := d.exists_cutFreeForm hMGU
  exact ⟨d₀, h, CutDerivation.CutFreeForm.mixFree d h, d.interp_of_cutFreeForm hMGU h⟩

/-- **A derivation with cut has the interpretation of any cut-free form**, read as a derivation
without cut, at every apart placement and up to presentation. -/
theorem CutDerivation.interp_equivalent_ofDerivation {Γ : List Formula} (d : CutDerivation Γ)
    {d₀ : Derivation Γ} (h : d.CutFreeForm d₀) {Θ : Placement} (hΘ : Θ.map Prod.fst = Γ)
    (hap : PlacedApart Θ) :
    (d.interp hMGU Θ).PresentationEquivalent
      ((CutDerivation.ofDerivation d₀ (CutDerivation.CutFreeForm.mixFree d h)).interp hMGU Θ) := by
  obtain ⟨a⟩ := d.interp_of_cutFreeForm hMGU h Θ hΘ hap
  obtain ⟨b⟩ := CutDerivation.interp_of_cutFree hMGU
    (CutDerivation.ofDerivation d₀ (CutDerivation.CutFreeForm.mixFree d h))
    (CutDerivation.ofDerivation_cutFree _ _) Θ
  rw [CutDerivation.toDerivation_ofDerivation] at b
  exact ⟨a.trans b.symm⟩

/-- **E1's naturality, up to presentation**: the interpretation at a moved placement is the
relocated interpretation, up to presentation (E1 gives it up to the sites of plain rays). -/
theorem CutDerivation.interp_moves_equivalent {Γ : List Formula} (d : CutDerivation Γ)
    {Θ Θ' : Placement} {ρ : SiteRelocation} (hΘ : Θ.map Prod.fst = Γ) (hap : PlacedApart Θ)
    (hρ : Moves ρ Θ Θ') :
    (d.interp hMGU Θ').PresentationEquivalent (ρ.relocate (d.interp hMGU Θ)) := by
  obtain ⟨d₀, h⟩ := d.exists_cutFreeForm hMGU
  obtain ⟨a⟩ := d.interp_of_cutFreeForm hMGU h Θ hΘ hap
  obtain ⟨b⟩ := d.interp_of_cutFreeForm hMGU h Θ' (by rw [moves_map_fst hρ, hΘ])
    (hρ.placedApart hap)
  rw [← relocate_links d₀ hΘ hρ] at b
  exact ⟨b.trans (mapRays_equiv (g := ρ.ray) (fun π t => rename_ray π.forward t) a).symm⟩

/-- **E1's independence, up to presentation**: the interpretation of a cut does not depend on the
two fresh addresses, up to presentation (E1 gives it up to the sites of plain rays). -/
theorem CutDerivation.interp_cut_equivalent {A : Formula} {Γ Δ : List Formula}
    (d : CutDerivation (A :: Γ)) (e : CutDerivation (A.dual :: Δ)) {Θ : Placement}
    {w w' : SequentVertex} (hΘ : Θ.map Prod.fst = Γ ++ Δ)
    (hap : PlacedApart ((A, w) :: (A.dual, w') :: Θ)) :
    (wiredCut hMGU A w w' (d.interp hMGU ((A, w) :: Θ.take Γ.length))
      (e.interp hMGU ((A.dual, w') :: Θ.drop Γ.length))).PresentationEquivalent
      ((CutDerivation.cut d e).interp hMGU Θ) := by
  obtain ⟨f₀, h⟩ := d.exists_cutFreeForm hMGU
  obtain ⟨g₀, h'⟩ := e.exists_cutFreeForm hMGU
  obtain ⟨L, d₀, hL, hd⟩ := exists_composition hMGU f₀ g₀
  have hc : (CutDerivation.cut d e).CutFreeForm d₀ := ⟨f₀, g₀, L, h, h', hL, hd⟩
  have e₁ := d.interp_of_cutFreeForm hMGU h ((A, w) :: Θ.take Γ.length)
    (by simp only [List.map_cons, map_fst_take hΘ])
    (hap.sublist (.cons_cons _ (.cons _ (List.take_sublist _ _))))
  have e₂ := e.interp_of_cutFreeForm hMGU h' ((A.dual, w') :: Θ.drop Γ.length)
    (by simp only [List.map_cons, map_fst_drop hΘ])
    (hap.sublist (.cons _ (.cons_cons _ (List.drop_sublist _ _))))
  obtain ⟨a⟩ := wiredCut_congr_equivalent hMGU (B := A) (b := w) (b' := w') e₁ e₂
  obtain ⟨b⟩ := wiredCut_vehicles hMGU (CutDerivation.CutFreeForm.mixFree d h)
    (CutDerivation.CutFreeForm.mixFree e h') hL hd hΘ hap
  obtain ⟨c⟩ := (CutDerivation.cut d e).interp_of_cutFreeForm hMGU hc Θ hΘ hap.tail.tail
  exact ⟨(a.trans b).trans c.symm⟩

end Forms

/-! ## When two interpretations are equal (E4) -/

section Equality

/-- **Constellations without plain rays** are equivalent up to the sites of plain rays exactly when
they are equivalent presentations. -/
theorem plainSiteEquivalent_iff_of_not_plain {Φ Φ' : RawConstellation signature}
    (h : ∀ (k p : Nat) (x : Term signature), Φ.rayRef k p = some x → ¬ PlainTerm x)
    (h' : ∀ (k p : Nat) (x : Term signature), Φ'.rayRef k p = some x → ¬ PlainTerm x) :
    PlainSiteEquivalent Φ Φ' ↔ Φ.PresentationEquivalent Φ' := by
  have e : Φ.mapRays forgetSite = Φ :=
    TreeExecution.mapRays_eq_self fun k p x hx => forgetSite_of_not_plain (h k p x hx)
  have e' : Φ'.mapRays forgetSite = Φ' :=
    TreeExecution.mapRays_eq_self fun k p x hx => forgetSite_of_not_plain (h' k p x hx)
  unfold PlainSiteEquivalent
  rw [e, e']

/-- **The rays of a vehicle are not plain.** -/
theorem vehicle_not_plain (L : Links) (k p : Nat) (x : Term signature)
    (hx : (oneLinkingVehicle L).rayRef k p = some x) : ¬ PlainTerm x := by
  rw [oneLinkingVehicle_eq_ofPairs] at hx
  obtain ⟨-, y, -, rfl⟩ := rayRef_ofPairs_lt hx
  exact siteRay_not_plain

/-- **Two vehicles** are equivalent up to the sites of plain rays exactly when they are equivalent
presentations. -/
theorem vehicles_plainSiteEquivalent_iff (L L' : Links) :
    PlainSiteEquivalent (oneLinkingVehicle L) (oneLinkingVehicle L') ↔
      (oneLinkingVehicle L).PresentationEquivalent (oneLinkingVehicle L') :=
  plainSiteEquivalent_iff_of_not_plain (vehicle_not_plain L) (vehicle_not_plain L')

variable {Γ : List Formula}

/-- **The vehicles of two derivations at an apart placement** are equivalent presentations exactly
when the derivations' linkings are the same, up to the order of the pairs: at the root placement
this is the library's `oneLinkingVehicle_presentationEquivalent_iff`, and the two placements are
moved onto each other. -/
theorem vehicles_equivalent_iff (d₀ d₀' : Derivation Γ) {Θ : Placement} (hΘ : Θ.map Prod.fst = Γ)
    (hap : PlacedApart Θ) :
    (oneLinkingVehicle (d₀.links Θ)).PresentationEquivalent (oneLinkingVehicle (d₀'.links Θ)) ↔
      SignedLinkEquiv d₀.linking d₀'.linking := by
  have hr : (rootPlacement Γ 0).map Prod.fst = Γ := map_fst_rootPlacement Γ 0
  obtain ⟨σ, hσ⟩ := exists_moves (Θ := rootPlacement Γ 0) (Θ' := Θ) (by rw [hr, hΘ])
    (rootPlacement_apart Γ 0) hap
  obtain ⟨τ, hτ⟩ := exists_moves (Θ := Θ) (Θ' := rootPlacement Γ 0) (by rw [hr, hΘ]) hap
    (rootPlacement_apart Γ 0)
  rw [← oneLinkingVehicle_presentationEquivalent_iff d₀.isLinking d₀'.isLinking]
  constructor
  · rintro ⟨e⟩
    have e' := mapRays_equiv (g := τ.ray) (fun π t => rename_ray π.forward t) e
    have h₁ : (oneLinkingVehicle (d₀.links Θ)).mapRays τ.ray = oneLinkingVehicle d₀.linking :=
      relocate_links d₀ hΘ hτ
    have h₂ : (oneLinkingVehicle (d₀'.links Θ)).mapRays τ.ray = oneLinkingVehicle d₀'.linking :=
      relocate_links d₀' hΘ hτ
    rw [h₁, h₂] at e'
    exact ⟨e'⟩
  · rintro ⟨e⟩
    have e' := mapRays_equiv (g := σ.ray) (fun π t => rename_ray π.forward t) e
    have h₁ : (oneLinkingVehicle d₀.linking).mapRays σ.ray = oneLinkingVehicle (d₀.links Θ) :=
      relocate_links d₀ hr hσ
    have h₂ : (oneLinkingVehicle d₀'.linking).mapRays σ.ray = oneLinkingVehicle (d₀'.links Θ) :=
      relocate_links d₀' hr hσ
    rw [h₁, h₂] at e'
    exact ⟨e'⟩

/-- **For the linkings of two derivations**, the same up to the order of the pairs is the same up to
their order and orientation: a derivation's links have their leaf of `Xᵢ` first. -/
theorem signedLinkEquiv_linking_iff (d₀ d₀' : Derivation Γ) :
    SignedLinkEquiv d₀.linking d₀'.linking ↔ LinkEquiv d₀.linking d₀'.linking := by
  refine ⟨SignedLinkEquiv.linkEquiv, fun h => ?_⟩
  have := perm_orient d₀ h
  rwa [d₀'.orient_linking] at this

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **E4: two derivations with cut have the same interpretation exactly when their cut-free forms
have the same linking**, at every apart placement. The same interpretation is
`PlainSiteEquivalent`; the same linking is `SignedLinkEquiv`, the same pairs up to order. -/
theorem CutDerivation.interp_same_iff (d d' : CutDerivation Γ) {d₀ d₀' : Derivation Γ}
    (h : d.CutFreeForm d₀) (h' : d'.CutFreeForm d₀') {Θ : Placement} (hΘ : Θ.map Prod.fst = Γ)
    (hap : PlacedApart Θ) :
    PlainSiteEquivalent (d.interp hMGU Θ) (d'.interp hMGU Θ) ↔
      SignedLinkEquiv d₀.linking d₀'.linking := by
  have e := PlainSiteEquivalent.of_equivalent (d.interp_of_cutFreeForm hMGU h Θ hΘ hap)
  have e' := PlainSiteEquivalent.of_equivalent (d'.interp_of_cutFreeForm hMGU h' Θ hΘ hap)
  rw [← vehicles_equivalent_iff d₀ d₀' hΘ hap, ← vehicles_plainSiteEquivalent_iff]
  exact ⟨fun k => (e.symm.trans k).trans e', fun k => (e.trans k).trans e'.symm⟩

/-- **E4, up to presentation**: the same with equivalent presentations in place of
`PlainSiteEquivalent`. -/
theorem CutDerivation.interp_equivalent_iff (d d' : CutDerivation Γ) {d₀ d₀' : Derivation Γ}
    (h : d.CutFreeForm d₀) (h' : d'.CutFreeForm d₀') {Θ : Placement} (hΘ : Θ.map Prod.fst = Γ)
    (hap : PlacedApart Θ) :
    (d.interp hMGU Θ).PresentationEquivalent (d'.interp hMGU Θ) ↔
      SignedLinkEquiv d₀.linking d₀'.linking := by
  obtain ⟨e⟩ := d.interp_of_cutFreeForm hMGU h Θ hΘ hap
  obtain ⟨e'⟩ := d'.interp_of_cutFreeForm hMGU h' Θ hΘ hap
  rw [← vehicles_equivalent_iff d₀ d₀' hΘ hap]
  exact ⟨fun ⟨k⟩ => ⟨(e.symm.trans k).trans e'⟩, fun ⟨k⟩ => ⟨(e.trans k).trans e'.symm⟩⟩

/-- **So on the interpretations of derivations the two equalities are one.** -/
theorem CutDerivation.interp_plainSiteEquivalent_iff (d d' : CutDerivation Γ) {Θ : Placement}
    (hΘ : Θ.map Prod.fst = Γ) (hap : PlacedApart Θ) :
    PlainSiteEquivalent (d.interp hMGU Θ) (d'.interp hMGU Θ) ↔
      (d.interp hMGU Θ).PresentationEquivalent (d'.interp hMGU Θ) := by
  obtain ⟨d₀, h⟩ := d.exists_cutFreeForm hMGU
  obtain ⟨d₀', h'⟩ := d'.exists_cutFreeForm hMGU
  rw [d.interp_same_iff hMGU d' h h' hΘ hap, d.interp_equivalent_iff hMGU d' h h' hΘ hap]

include hMGU in
/-- **The linking of a cut-free form is unique**, up to the order of its pairs. -/
theorem CutDerivation.cutFreeForm_unique {d : CutDerivation Γ} {d₀ d₀' : Derivation Γ}
    (h : d.CutFreeForm d₀) (h' : d.CutFreeForm d₀') : SignedLinkEquiv d₀.linking d₀'.linking :=
  (d.interp_same_iff hMGU d h h' (map_fst_rootPlacement Γ 0) (rootPlacement_apart Γ 0)).mp
    (PlainSiteEquivalent.refl _)

/-- **E4 for derivations without cut**: two derivations of the library without MIX have the same
interpretation exactly when they have the same linking, up to the order and orientation of its
pairs. -/
theorem CutDerivation.interp_ofDerivation_same_iff {d₀ d₀' : Derivation Γ} (hm : d₀.MixFree)
    (hm' : d₀'.MixFree) {Θ : Placement} (hΘ : Θ.map Prod.fst = Γ) (hap : PlacedApart Θ) :
    PlainSiteEquivalent ((CutDerivation.ofDerivation d₀ hm).interp hMGU Θ)
        ((CutDerivation.ofDerivation d₀' hm').interp hMGU Θ) ↔
      LinkEquiv d₀.linking d₀'.linking := by
  rw [← signedLinkEquiv_linking_iff]
  refine CutDerivation.interp_same_iff hMGU _ _ ?_ ?_ hΘ hap
  · exact (CutDerivation.cutFreeForm_iff _ (CutDerivation.ofDerivation_cutFree d₀ hm)).mpr
      (CutDerivation.toDerivation_ofDerivation d₀ hm).symm
  · exact (CutDerivation.cutFreeForm_iff _ (CutDerivation.ofDerivation_cutFree d₀' hm')).mpr
      (CutDerivation.toDerivation_ofDerivation d₀' hm').symm

end Equality

end TranscendentalSyntax.MLL.ProbeDerivations
