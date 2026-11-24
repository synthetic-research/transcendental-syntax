import Probe.RawCut
import Probe.ResidualStarDeletion

/-!
# Probe (research only, #58 C3): the raw cut and the wired cut, limits and an example

The limits of (R), `wiredCut_same_frozenCut` in `Probe/RawCut.lean`.
- **It fails up to presentation** (`raw_wired_not_equivalent`). For `f = ∅`, a member of `⊢ Xᵢ^⊥` at
  `w`, and `g = [+x(X)]`, one of `⊢ Xᵢ` at `x`, the wired cut is the plain star `[w(X)]` and the raw
  cut at `x` the plain star `[x(X)]`: the ray that `f` does not answer is left over at the near end
  of the wire in the one, at the entry in the other.
- **It asks for two members** (`raw_wired_not_same_empty`). For `∅`, a member of `⊢ Xᵢ^⊥` at `w`,
  and `∅`, not a member of `⊢ Xᵢ`, the wired cut has one star, the wire of the leaf that neither
  holds, and the raw cut has none: they differ up to the sites of plain rays too. This is where
  collective coverage (`coverage_cut`) is used.
- **An example of concurrent games, read here** (`posPair_raw_wired`). In concurrent games the
  strategy `b⁺ ⇾ a⁺` against the empty strategy has different raw and wired composites. The member
  `[+u(X), +v(Y)]` of `⊢ Xᵢ, Xⱼ` against the member `∅` of `⊢ Xᵢ^⊥` has one cut, as (R) says. The
  comparison is of shapes; nothing about games is claimed here.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units;
`hMGU` is an argument of the cuts.
-/

namespace TranscendentalSyntax.MLL.ProbeRawCut

open SourceStellar LocalisedStellar ProbeFrozenCut ProbeResidual
open LocalisedStellar.TreeExecution (siteColours siteColours_le freeze freezeRay
  hasSelectedColour_siteRay rayRef_mapRays isSome_mapRays)
open LocalisedStellar.FrozenCutCoherence (frozenContraction frozenCut frozenContraction_equivalent)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves frozenContraction_of_unlinked
  freeze_oneRay oneRay_unlinked exists_ray_of_equivalent rayRef_singleton unaryApp_inj
  wire_eq_ofPairs frozenCut_wire freeze_wire)

section Examples

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ## `[+w(X)]` against `∅` -/

/-- **The raw cut of `∅` and `[±ℓ(X)]`** at sites with `ℓ`: the plain ray `[ℓ(X)]`. -/
theorem frozenCut_empty_oneRay {L : StableSite → Prop} {b : Bool} {ℓ : StableSite} (h : L ℓ) :
    (frozenCut hMGU L (emptyConstellation signature) (oneRay b ℓ X)).PresentationEquivalent
      (RawConstellation.ofList [unaryStar (unaryApp ℓ.colour X)]) := by
  obtain ⟨e₁⟩ := frozenContraction_equivalent hMGU (L := L)
    ⟨RawConstellation.disjointUnion_empty_left (oneRay b ℓ X)⟩
  obtain ⟨e₂⟩ := frozenContraction_of_unlinked hMGU (L := L)
    (oneRay_unlinked (b := b) (ℓ := ℓ) (siteColours_le L))
  rw [freeze_oneRay h] at e₂
  exact ⟨e₁.trans e₂⟩

/-- **Two plain rays at distinct sites are not one presentation.** -/
theorem not_equivalent_plain_oneRay {ℓ ℓ' : StableSite} (h : ℓ ≠ ℓ') :
    ¬ (RawConstellation.ofList [unaryStar (unaryApp ℓ.colour X)]).PresentationEquivalent
      (RawConstellation.ofList [unaryStar (unaryApp ℓ'.colour X)]) := by
  intro e
  obtain ⟨k', p', π, hr⟩ := exists_ray_of_equivalent e (k := 0) (p := 0)
    (x := unaryApp ℓ.colour X) rfl
  obtain ⟨q, hq⟩ := rayRef_singleton hr
  have hq' : unaryApp ℓ.colour (Term.rename π X) = unaryApp ℓ'.colour X := hq
  exact h (unaryApp_inj hq').1

variable {i : Nat} {w x : SequentVertex} {ρ : SiteRelocation}

/-- **(R) fails up to presentation.** For `f = ∅`, a member of `⊢ Xᵢ^⊥` at `w`, and `g = [+x(X)]`,
a member of `⊢ Xᵢ` at `x`, the wired cut is `[w(X)]`, the residue at `w`, and the raw cut at `x` of
`f`, relocated (it is `∅` again), with `g` is `[x(X)]`. Up to the sites of plain rays they are the
same. -/
theorem raw_wired_not_equivalent (hap : PlacedApart [(.negAtom i, w), (.negAtom i, x)])
    (hρ : Moves ρ [(Formula.negAtom i, w)] [(Formula.negAtom i, x)]) :
    placed [(.negAtom i, w)] (emptyConstellation signature) ∧
      placed [((Formula.negAtom i).dual, x)] (oneRay true (.address x) X) ∧
      PlainSiteEquivalent
        (wiredCut hMGU (.negAtom i) w x (emptyConstellation signature) (oneRay true (.address x) X))
        (frozenCut hMGU (formulaSites (.negAtom i) x) (ρ.relocate (emptyConstellation signature))
          (oneRay true (.address x) X)) ∧
      ¬ (wiredCut hMGU (.negAtom i) w x (emptyConstellation signature)
          (oneRay true (.address x) X)).PresentationEquivalent
        (frozenCut hMGU (formulaSites (.negAtom i) x) (ρ.relocate (emptyConstellation signature))
          (oneRay true (.address x) X)) := by
  have hf : placed [(.negAtom i, w)] (emptyConstellation signature) := empty_placed_negAtom i w
  have hg := ProbeDerivations.oneRay_admissible_atom i x
  have hwx : w ≠ x := ne_of_placedApart hap
  have hempty : ρ.relocate (emptyConstellation signature) = emptyConstellation signature := rfl
  refine ⟨hf, hg.1, wiredCut_same_frozenCut hMGU (Γ := []) (Δ := []) hap hf hg.1 hρ, ?_⟩
  -- the wired cut is the raw cut at `w`, as `g` is admissible
  have hgap : PlacedApart [((Formula.negAtom i).dual, x)] := List.pairwise_singleton _ _
  have hgap' : PlacedApart [((Formula.negAtom i).dual, w)] := List.pairwise_singleton _ _
  obtain ⟨σ, hσ⟩ := exists_moves (Θ := [((Formula.negAtom i).dual, x)])
    (Θ' := [((Formula.negAtom i).dual, w)]) rfl hgap hgap'
  have hmove : σ.map (.address x) = .address w := by
    cases hσ with
    | cons _ h _ => exact h.root
  have e₁ := wiredCut_of_admissible_right hMGU (Γ := []) (Δ := []) hap hf hg.1 hg.2 hσ
  rw [relocate_oneRay, hmove] at e₁
  have e₂ := frozenCut_empty_oneRay hMGU (L := formulaSites (.negAtom i) w) (b := true)
    (ℓ := .address w) rfl
  have e₃ := frozenCut_empty_oneRay hMGU (L := formulaSites (.negAtom i) x) (b := true)
    (ℓ := .address x) rfl
  intro h
  rw [hempty] at h
  obtain ⟨a₁⟩ := e₁
  obtain ⟨a₂⟩ := e₂
  obtain ⟨a₃⟩ := e₃
  obtain ⟨a⟩ := h
  exact not_equivalent_plain_oneRay (fun e => hwx (StableSite.address.inj e))
    ⟨(a₂.symm.trans a₁.symm).trans (a.trans a₃)⟩

/-! ## `∅` against `∅` -/

/-- **(R) asks for two members.** `∅` is a member of `⊢ Xᵢ^⊥` at `w`, and not of `⊢ Xᵢ` at `x`. The
wired cut of `∅` with `∅` has a star, the wire of the leaf that neither holds, both of its rays
frozen; the raw cut at `x` has none. So they differ even up to the sites of plain rays. -/
theorem raw_wired_not_same_empty (hap : PlacedApart [(.negAtom i, w), (.negAtom i, x)]) :
    placed [(.negAtom i, w)] (emptyConstellation signature) ∧
      ¬ placed [((Formula.negAtom i).dual, x)] (emptyConstellation signature) ∧
      ¬ PlainSiteEquivalent
        (wiredCut hMGU (.negAtom i) w x (emptyConstellation signature)
          (emptyConstellation signature))
        (frozenCut hMGU (formulaSites (.negAtom i) x) (emptyConstellation signature)
          (emptyConstellation signature)) := by
  have hwx : w ≠ x := ne_of_placedApart hap
  refine ⟨empty_placed_negAtom i w, not_empty_placed_atom i x, fun h => ?_⟩
  -- the first stage: one star, its ray at `w` frozen
  obtain ⟨e₁⟩ := frozenCut_wire hMGU i hwx
  rw [wire_eq_ofPairs, freeze_wire (L := formulaSites (.negAtom i) w) (a := .address w)
    (b := .address x) rfl (fun e => hwx (StableSite.address.inj e).symm)] at e₁
  -- the second: the same star, its ray at `x` frozen
  let Y := RawConstellation.ofList [binaryStar (unaryApp (StableSite.address w).colour X)
    (siteRay false (.address x) X)]
  have hY : DependencyEdge Y (siteColours (formulaSites (.negAtom i) x)) → False := fun d => by
    have key : ∀ {k : Nat} (r : IndexedRay Y k),
        HasSelectedColour (siteColours (formulaSites (.negAtom i) x)) r.value →
          r.value = siteRay false (.address x) X := by
      intro k r hr
      obtain ⟨q, hq⟩ := rayRef_singleton r.rayRef_eq
      have hcases : ∀ q : Fin (binaryStar (unaryApp (StableSite.address w).colour X)
          (siteRay false (.address x) X)).1,
          (binaryStar (unaryApp (StableSite.address w).colour X)
            (siteRay false (.address x) X)).2 q = unaryApp (StableSite.address w).colour X ∨
          (binaryStar (unaryApp (StableSite.address w).colour X)
            (siteRay false (.address x) X)).2 q = siteRay false (.address x) X := by
        intro q
        show (if q.val = 0 then _ else _) = _ ∨ (if q.val = 0 then _ else _) = _
        split
        · exact .inl rfl
        · exact .inr rfl
      rcases hcases q with h | h
      · rw [hq.trans h] at hr
        exact absurd hr (PlainTerm.not_hasSelectedColour
          (FrozenCutRelocation.plainTerm_unaryApp plainTerm_X))
      · exact hq.trans h
    have hl := key d.left d.dual.1
    have hr := key d.right d.dual.2.1
    have hd := Dual.mono (siteColours_le _) d.dual
    rw [hl, hr] at hd
    simpa using ((dual_siteRay_iff plainTerm_X plainTerm_X).mp hd).1
  obtain ⟨e₂⟩ := frozenContraction_equivalent hMGU (L := formulaSites (.negAtom i) x)
    ⟨(e₁.disjointUnion (RawConstellation.PresentationEquiv.refl
      (emptyConstellation signature))).trans (RawConstellation.disjointUnion_empty_right Y)⟩
  obtain ⟨e₃⟩ := frozenContraction_of_unlinked hMGU hY
  -- the raw cut has no star
  obtain ⟨e₄⟩ := frozenContraction_equivalent hMGU (L := formulaSites (.negAtom i) x)
    ⟨RawConstellation.disjointUnion_empty_left (emptyConstellation signature)⟩
  obtain ⟨e₅⟩ := frozenContraction_of_unlinked hMGU
    (L := formulaSites (.negAtom i) x) (Y := emptyConstellation signature) fun d => by
      have := d.left.found
      simp [emptyConstellation] at this
  -- so a star of the wired cut has no counterpart
  have hl := (PlainSiteEquivalent.of_equivalent ⟨e₂.trans e₃⟩).symm.trans
    (h.trans (PlainSiteEquivalent.of_equivalent ⟨e₄.trans e₅⟩))
  obtain ⟨e⟩ := hl
  have ho : (((freeze (formulaSites (.negAtom i) x) Y).mapRays
      FrozenCutRelocation.forgetSite) 0).isSome := by
    rw [isSome_mapRays]
    show ((Y.mapRays (freezeRay _)) 0).isSome
    rw [isSome_mapRays]
    rfl
  have := (e.occurrence.forward ⟨0, ho⟩).property
  rw [isSome_mapRays] at this
  simp [freeze, RawConstellation.mapRays, emptyConstellation] at this

/-! ## The example of concurrent games, read here -/

/-- **`[+u(X), +v(Y)]` against `∅`**: the member `posPair` of `⊢ Xᵢ, Xⱼ`, cut along `Xᵢ` with the
member `∅` of `⊢ Xᵢ^⊥`. This is the shape of the example of concurrent games, `b⁺ ⇾ a⁺` against the
empty strategy, for which the raw and the wired composites differ. Here they agree, as for all
members. -/
theorem posPair_raw_wired {j : Nat} {u u' v : SequentVertex}
    (hap : PlacedApart [(.atom i, u), (.atom i, u'), (.atom j, v)])
    (hρ : Moves ρ [(Formula.atom i, u), (.atom j, v)] [(Formula.atom i, u'), (.atom j, v)]) :
    PlainSiteEquivalent
      (wiredCut hMGU (.atom i) u u' (posPair u v) (emptyConstellation signature))
      (frozenCut hMGU (formulaSites (.atom i) u') (ρ.relocate (posPair u v))
        (emptyConstellation signature)) :=
  wiredCut_same_frozenCut hMGU (Γ := [(.atom j, v)]) (Δ := []) hap
    (posPair_mem (hap.sublist (.cons_cons _ (.cons _ (List.Sublist.refl _)))))
    (empty_placed_negAtom i u') hρ

end Examples

end TranscendentalSyntax.MLL.ProbeRawCut
