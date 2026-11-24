import Probe.FrozenCutSelection
import Probe.FrozenCutStages

/-!
# Probe (#58, C3), task C7: coherence of frozen cuts

Research probe, never merged. Under `hMGU`. The **frozen contraction** of `X` at the sites of `L`
(`frozenContraction`) is `freeze L (contracted hMGU X (siteColours L))`, and the **frozen cut** of
`X` and `Y` at `L` (`frozenCut`) is the frozen contraction of `X ⊎ Y`. Every equivalence here is of
presentations: a bijection of the stars and, for each star, a bijection of its rays and one renaming
of its variables.

**C7a, locality.** With no link across `X` and `Y` for the selection
(`RawConstellation.NoLinkAcross`),
- `contracted (X ⊎ Y) ≅ contracted X ⊎ contracted Y` (`contracted_disjointUnion`, the library's
  `rayInjectiveExecutionRaw_disjointUnion` through C1's `execution_presentationEquivalent`), and
- the same for the frozen contraction (`frozenContraction_disjointUnion`), as freezing distributes
  over the union, by an equality.

There is no hypothesis on locations, support, acyclicity or solvability. A constellation with no ray
with a colour of `L` is the special case that the contraction keeps as it is
(`frozenContraction_disjointUnion_right`, `_left`). The absence of links across is not enough to
keep `Y` as it is: `Y` is its own frozen contraction at `L` exactly when it has no ray with a colour
of `L` (`frozenContraction_equivalent_self_iff`).

**C7b, two cuts.** Let `R = (Φ ⊎ Ψ) ⊎ Ω`, located, with no ray of `Φ` at `L_B` and no ray of `Ω` at
`L_A`. If `R` is a solvable forest for the colours of `L_A ∪ L_B`, then (`two_cuts_of_forest`)

  `frozenCut L_B (frozenCut L_A Φ Ψ) Ω ≅ frozenContraction (L_A ∪ L_B) R
    ≅ frozenCut L_A Φ (frozenCut L_B Ψ Ω)`.

- On one-class trees `R ⊎ u` the forest is available (`two_cuts_of_tree`); `R` itself need not be
  connected. Of `u`, neither a location nor being free of the interfaces' colours is needed, and the
  interfaces need not be apart.
- Each half needs only the hypothesis on the constellation that its first cut leaves out
  (`frozenCut_left`, `frozenCut_right`). With only no link across at the first interface, they hold
  with that constellation frozen there too (`frozenCut_left_of_noLinkAcross`,
  `frozenCut_right_of_noLinkAcross`), and not with it as it is (`left_needs_noSelectedRay`).
- Through wirings, for the model's configurations `compose P K Q`: `two_wired_cuts_of_forest`,
  `two_wired_cuts_of_tree`. For the model's execution of them, with every stable site selected
  (`frozenExecution`), when the links are at the interfaces' sites, as in C5:
  `two_executed_cuts_of_forest`, `two_executed_cuts_of_tree`.

**The proof.** By C7a, the first cut, beside the constellation it leaves out, is the frozen
contraction of `R` at the first interface. By C6, contracting it at the second interface is
contracting `R` at both, and freezing twice is freezing at both (`freeze_freeze`,
`frozenContraction_stages`). C6's forest hypothesis on the first contraction is derived from the
joined forest (`exists_second_forest`): the library's `Contraction` carries acyclicity from the
links of `R` for `L₁ ∪ L₂` to the links for `L₂` of its free-ray contraction (`stage_contraction`,
`stage_lifts`, `stage_connected`), and a solution of the joined links factors through the principal
solutions of the first stage, with factors that solve the second stage's links (`stage_solvable`).

**What is preserved.** The presentation, with the frozen rays: the stars of the three sides
correspond, as do their rays, frozen ones included, up to one renaming of variables per star. A
frozen ray of the first cut is not preserved as a term: it is plain, so the second cut neither links
nor freezes it, and carries it along in the star of its class, under the principal substitution of
its star (`plain_ray_carried`), which can instantiate it. `ex_frozen_ray` and `ex_instantiated`
exhibit this for `Φ = [+ℓ₀(X)]`, `Ψ = [−ℓ₀(X), +ℓ(X), +ℓ'(X)]`, `Ω = [−ℓ'(l)]`, `L_A = {ℓ₀, ℓ}`,
`L_B = {ℓ'}`, an instance of `two_cuts_of_forest` (`ex_two_cuts`): the first cut has the frozen ray
`ℓ(z)`, with a variable `z`, and the second cut the closed ray `ℓ(l)`, and no other ray.

**Any number of cuts** (beyond C7b, from the same lemmas). A `CutTree` cuts constellations two at a
time, each cut at an interface; it is `Admissible` when, at each cut, neither side has a ray at an
interface cut on the other side. If its constellations, side by side, are located and a solvable
forest for the colours of its interfaces together, its frozen cuts, in its order, are equivalent to
the simultaneous frozen contraction (`CutTree.eval_equivalent`, `CutTree.eval_equivalent_of_tree`).
So any two admissible orders of cuts at the same sites on the same constellations are equivalent
(`CutTree.coherence`).

**What is not claimed.** Membership in a behaviour; that the contextual trees exist: the tree on
`R ⊎ u`, or the forest on `R`, is a hypothesis. Solvability cannot be dropped (by hand, not in
Lean): for `Φ = [+a(l)] ⊎ [+a'(r)]`, `Ψ = [−a(X), −a'(X), +b(X)]`, `Ω = [−b(X), +d(X)]`,
`L_A = {a, a'}` and `L_B = {b}`, the cut at `A` is unsolvable and has no star, so `A` first and then
`B` leaves the star of `Ω`, and `B` first and then `A` no star.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutCoherence

open SourceStellar
open TreeExecution
open FrozenCutStages

/-! ## C7a: locality of the contraction -/

section Locality

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {B : Bool → Nat → Prop}

/-- **Contracting respects presentations.** -/
theorem contracted_equivalent {R R' : RawConstellation σ} (h : R.PresentationEquivalent R') :
    (contracted hMGU R B).PresentationEquivalent (contracted hMGU R' B) := by
  obtain ⟨e⟩ := h
  obtain ⟨a⟩ := execution_presentationEquivalent hMGU (R := R) (B := B)
  obtain ⟨b⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := B) e
  obtain ⟨c⟩ := execution_presentationEquivalent hMGU (R := R') (B := B)
  exact ⟨(a.symm.trans b).trans c⟩

/-- **Contracting a constellation with no link changes nothing**, up to the choice of
presentation. -/
theorem contracted_of_unlinked {Y : RawConstellation σ} (h : DependencyEdge Y B → False) :
    (contracted hMGU Y B).PresentationEquivalent Y := by
  obtain ⟨a⟩ := execution_presentationEquivalent hMGU (R := Y) (B := B)
  exact ⟨a.symm.trans (rayInjectiveExecutionRaw_unlinked hMGU h)⟩

/-- **C7a, locality.** With no link across `X` and `Y`, contracting their union contracts each, up
to the choice of presentation. Nothing else is assumed. -/
theorem contracted_disjointUnion {X Y : RawConstellation σ} (h : X.NoLinkAcross Y B) :
    (contracted hMGU (X.disjointUnion Y) B).PresentationEquivalent
      ((contracted hMGU X B).disjointUnion (contracted hMGU Y B)) := by
  obtain ⟨a⟩ := execution_presentationEquivalent hMGU (R := X.disjointUnion Y) (B := B)
  obtain ⟨x⟩ := execution_presentationEquivalent hMGU (R := X) (B := B)
  obtain ⟨y⟩ := execution_presentationEquivalent hMGU (R := Y) (B := B)
  exact ⟨(a.symm.trans (rayInjectiveExecutionRaw_disjointUnion hMGU h)).trans (x.disjointUnion y)⟩

/-- **C7a, with a constellation that has no link**, across or of its own: it stays as it is. -/
theorem contracted_disjointUnion_of_unlinked {X Y : RawConstellation σ} (h : X.NoLinkAcross Y B)
    (hY : DependencyEdge Y B → False) :
    (contracted hMGU (X.disjointUnion Y) B).PresentationEquivalent
      ((contracted hMGU X B).disjointUnion Y) := by
  obtain ⟨e⟩ := contracted_disjointUnion hMGU h
  obtain ⟨y⟩ := contracted_of_unlinked hMGU hY
  exact ⟨e.trans ((RawConstellation.PresentationEquiv.refl _).disjointUnion y)⟩

end Locality

/-! ## Freezing -/

section Freezing

variable {L₁ L₂ : StableSite → Prop}

/-- **A colour of `L₁ ∪ L₂` is a colour of `L₁` or of `L₂`.** -/
theorem hasSelectedColour_siteOr {t : Term signature} :
    HasSelectedColour (siteColours (siteOr L₁ L₂)) t ↔
      HasSelectedColour (siteColours L₁) t ∨ HasSelectedColour (siteColours L₂) t := by
  have h : siteColours (siteOr L₁ L₂) = fun p f => siteColours L₁ p f ∨ siteColours L₂ p f := by
    funext p f
    refine propext ⟨?_, ?_⟩
    · rintro ⟨ℓ, hℓ | hℓ, e⟩
      · exact .inl ⟨ℓ, hℓ, e⟩
      · exact .inr ⟨ℓ, hℓ, e⟩
    · rintro (⟨ℓ, hℓ, e⟩ | ⟨ℓ, hℓ, e⟩)
      · exact ⟨ℓ, .inl hℓ, e⟩
      · exact ⟨ℓ, .inr hℓ, e⟩
  rw [h, hasSelectedColour_or]

/-- **No ray has a colour of no site.** -/
theorem not_hasSelectedColour_noSite {t : Term signature} :
    ¬ HasSelectedColour (siteColours fun _ => False) t := fun h =>
  not_hasSelectedColour_none (HasSelectedColour.mono (fun _ _ ⟨_, h, _⟩ => h) h)

theorem siteOr_comm (L₁ L₂ : StableSite → Prop) : siteOr L₁ L₂ = siteOr L₂ L₁ :=
  funext fun _ => propext Or.comm

/-- **Freezing `L₁` and then `L₂` is freezing `L₁ ∪ L₂`**, ray by ray. -/
theorem freezeRay_freezeRay (t : Term signature) :
    freezeRay L₂ (freezeRay L₁ t) = freezeRay (siteOr L₁ L₂) t := by
  by_cases h₁ : HasSelectedColour (siteColours L₁) t
  · rw [freezeRay_of_not (not_hasSelectedColour_freezeRay h₁), freezeRay_of_sel h₁,
      freezeRay_of_sel (hasSelectedColour_siteOr.mpr (.inl h₁))]
  · rw [freezeRay_of_not h₁]
    by_cases h₂ : HasSelectedColour (siteColours L₂) t
    · rw [freezeRay_of_sel h₂, freezeRay_of_sel (hasSelectedColour_siteOr.mpr (.inr h₂))]
    · rw [freezeRay_of_not h₂,
        freezeRay_of_not fun h => (hasSelectedColour_siteOr.mp h).elim h₁ h₂]

/-- **Freezing `L₁` and then `L₂` is freezing `L₁ ∪ L₂`.** -/
theorem freeze_freeze (Ψ : RawConstellation signature) :
    freeze L₂ (freeze L₁ Ψ) = freeze (siteOr L₁ L₂) Ψ := by
  funext i
  unfold freeze RawConstellation.mapRays
  cases Ψ i with
  | none => rfl
  | some s =>
      obtain ⟨n, f⟩ := s
      show (some ⟨n, fun k => freezeRay L₂ (freezeRay L₁ (f k))⟩ : Option (RawStar signature)) =
        some ⟨n, fun k => freezeRay (siteOr L₁ L₂) (f k)⟩
      congr 2
      funext k
      exact freezeRay_freezeRay (f k)

/-- A ray of a frozen constellation is a ray, frozen. -/
theorem freeze_ray {L : StableSite → Prop} {Ψ : RawConstellation signature} {k p : Nat}
    {y : Term signature} (h : (freeze L Ψ).rayRef k p = some y) :
    ∃ x, Ψ.rayRef k p = some x ∧ y = freezeRay L x := by
  have hr : (Ψ.rayRef k p).map (freezeRay L) = some y := (rayRef_mapRays _ _ _ _).symm.trans h
  obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp hr
  exact ⟨x, hx, he.symm⟩

/-- A frozen ray, at its place. -/
theorem freeze_rayRef {L : StableSite → Prop} {Ψ : RawConstellation signature} {k p : Nat}
    {x : Term signature} (h : Ψ.rayRef k p = some x) :
    (freeze L Ψ).rayRef k p = some (freezeRay L x) :=
  (rayRef_mapRays _ _ _ _).trans (by rw [h]; rfl)

/-- **A frozen constellation has no ray with a colour of the frozen sites.** -/
theorem noSelectedRay_freeze (L : StableSite → Prop) (Ψ : RawConstellation signature) :
    (freeze L Ψ).NoSelectedRay (siteColours L) := by
  intro j s hs
  obtain ⟨x, -, hx⟩ := freeze_ray s.rayRef_eq
  rw [hx] at hs
  by_cases hL : HasSelectedColour (siteColours L) x
  · exact not_hasSelectedColour_freezeRay hL hs
  · rw [freezeRay_of_not hL] at hs
    exact hL hs

/-- **Freezing adds no ray with a selected colour.** -/
theorem noSelectedRay_freeze_of {B : Bool → Nat → Prop} {L : StableSite → Prop}
    {Ψ : RawConstellation signature} (h : Ψ.NoSelectedRay B) : (freeze L Ψ).NoSelectedRay B := by
  intro j s hs
  obtain ⟨x, hx, he⟩ := freeze_ray s.rayRef_eq
  rw [he] at hs
  by_cases hL : HasSelectedColour (siteColours L) x
  · exact not_hasSelectedColour_freezeRay hL hs
  · rw [freezeRay_of_not hL] at hs
    exact NoSelectedRay.rayRef h hx hs

/-- **Freezing changes nothing when there is nothing to freeze.** -/
theorem freeze_eq_self {L : StableSite → Prop} {Ψ : RawConstellation signature}
    (h : Ψ.NoSelectedRay (siteColours L)) : freeze L Ψ = Ψ :=
  TreeExecution.mapRays_eq_self fun _ _ _ hx => freezeRay_of_not (NoSelectedRay.rayRef h hx)

/-- **Having no ray with a selected colour respects presentations.** -/
theorem noSelectedRay_of_equivalent {σ : Signature} {B : Bool → Nat → Prop}
    {Φ Φ' : RawConstellation σ} (h : Φ.PresentationEquivalent Φ') (hΦ : Φ.NoSelectedRay B) :
    Φ'.NoSelectedRay B := by
  obtain ⟨e⟩ := h
  intro j s hs
  refine hΦ (e.symm.ray s) ?_
  rw [e.symm.ray_value s]
  exact (hasSelectedColour_rename B _ _).mpr hs

/-- **Contracting adds no ray with a selected colour**: its rays are plain instances of rays. -/
theorem noSelectedRay_contracted
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    {B B' : Bool → Nat → Prop} {X : RawConstellation signature} (h : X.NoSelectedRay B') :
    (contracted hMGU X B).NoSelectedRay B' := by
  intro j s hs
  obtain ⟨x, α, hα, hx, he⟩ := freeRay_rayRef_of_contracted hMGU s.rayRef_eq
  obtain ⟨d, q, -, -, rfl⟩ := freeRay_rayRef_iff.mp hx
  refine NoSelectedRay.rayRef h (rayRef_portRef d q) (HasSelectedColour.of_subst_plain hα ?_)
  rw [← he]
  exact hs

end Freezing

/-! ## The frozen contraction, the frozen cut, and C7a for them -/

section Frozen

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L K K' : StableSite → Prop} {X Y : RawConstellation signature}

/-- **The frozen contraction** of `X` at the sites of `L`: contracted for their colours, and frozen
at them. -/
noncomputable abbrev frozenContraction (L : StableSite → Prop) (X : RawConstellation signature) :
    RawConstellation signature :=
  freeze L (contracted hMGU X (siteColours L))

/-- **The frozen cut** of `X` and `Y` at the interface `L`: the frozen contraction of `X ⊎ Y`. -/
noncomputable abbrev frozenCut (L : StableSite → Prop) (X Y : RawConstellation signature) :
    RawConstellation signature :=
  frozenContraction hMGU L (X.disjointUnion Y)

/-- **The frozen contraction respects presentations.** -/
theorem frozenContraction_equivalent {X' : RawConstellation signature}
    (h : X.PresentationEquivalent X') :
    (frozenContraction hMGU L X).PresentationEquivalent (frozenContraction hMGU L X') := by
  obtain ⟨e⟩ := contracted_equivalent hMGU (B := siteColours L) h
  exact ⟨FrozenCutChecks.freeze_equiv L e⟩

/-- **C7a, locality of the frozen contraction**: with no link across `X` and `Y` for the colours of
`L`, the frozen contraction of their union is the union of their frozen contractions. -/
theorem frozenContraction_disjointUnion (h : X.NoLinkAcross Y (siteColours L)) :
    (frozenContraction hMGU L (X.disjointUnion Y)).PresentationEquivalent
      ((frozenContraction hMGU L X).disjointUnion (frozenContraction hMGU L Y)) := by
  obtain ⟨e⟩ := contracted_disjointUnion hMGU h
  have e' := FrozenCutChecks.freeze_equiv L e
  rw [show freeze L ((contracted hMGU X (siteColours L)).disjointUnion
      (contracted hMGU Y (siteColours L))) = (frozenContraction hMGU L X).disjointUnion
      (frozenContraction hMGU L Y) from mapRays_disjointUnion _ _ _] at e'
  exact ⟨e'⟩

/-- **A constellation is its own frozen contraction at `L`, up to the choice of presentation,
exactly when it has no ray with a colour of `L`**: a ray of such a colour is consumed or frozen. -/
theorem frozenContraction_equivalent_self_iff :
    (frozenContraction hMGU L Y).PresentationEquivalent Y ↔ Y.NoSelectedRay (siteColours L) := by
  refine ⟨fun h => noSelectedRay_of_equivalent h (noSelectedRay_freeze L _), fun h => ?_⟩
  obtain ⟨e⟩ := contracted_of_unlinked hMGU (B := siteColours L) h.no_dependencyEdge
  have e' := FrozenCutChecks.freeze_equiv L e
  rw [freeze_eq_self h] at e'
  exact ⟨e'⟩

/-- **C7a, with `Y` without rays at `L`**, which stays as it is. -/
theorem frozenContraction_disjointUnion_right (hY : Y.NoSelectedRay (siteColours L)) :
    (frozenContraction hMGU L (X.disjointUnion Y)).PresentationEquivalent
      ((frozenContraction hMGU L X).disjointUnion Y) := by
  obtain ⟨e⟩ := frozenContraction_disjointUnion hMGU (X := X) hY.noLinkAcross
  obtain ⟨y⟩ := (frozenContraction_equivalent_self_iff hMGU).mpr hY
  exact ⟨e.trans ((RawConstellation.PresentationEquiv.refl _).disjointUnion y)⟩

/-- **C7a, with `X` without rays at `L`**, which stays as it is. -/
theorem frozenContraction_disjointUnion_left (hX : X.NoSelectedRay (siteColours L)) :
    (frozenContraction hMGU L (X.disjointUnion Y)).PresentationEquivalent
      (X.disjointUnion (frozenContraction hMGU L Y)) := by
  obtain ⟨e⟩ := frozenContraction_disjointUnion hMGU (X := X) (Y := Y) (L := L)
    fun r _ => ⟨fun hd => hX r hd.1, fun hd => hX r hd.2.1⟩
  obtain ⟨x⟩ := (frozenContraction_equivalent_self_iff hMGU).mpr hX
  exact ⟨e.trans (x.disjointUnion (RawConstellation.PresentationEquiv.refl _))⟩

/-- **Sites at which `X` has no ray change nothing.** -/
theorem frozenContraction_siteOr_right (h : X.NoSelectedRay (siteColours K')) :
    (frozenContraction hMGU (siteOr K K') X).PresentationEquivalent
      (frozenContraction hMGU K X) := by
  have hcol : ∀ {t : Term signature}, ¬ HasSelectedColour (siteColours K') t →
      (HasSelectedColour (siteColours (siteOr K K')) t ↔ HasSelectedColour (siteColours K) t) :=
    fun ht => hasSelectedColour_siteOr.trans (or_iff_left ht)
  have hsame : X.SameLinks (siteColours (siteOr K K')) (siteColours K) := fun r s =>
    ⟨fun hd => ⟨(hcol (h r)).mp hd.1, (hcol (h s)).mp hd.2.1, hd.2.2⟩,
      fun hd => ⟨(hcol (h r)).mpr hd.1, (hcol (h s)).mpr hd.2.1, hd.2.2⟩⟩
  obtain ⟨a⟩ := execution_presentationEquivalent hMGU (R := X) (B := siteColours (siteOr K K'))
  obtain ⟨b⟩ := execution_presentationEquivalent hMGU (R := X) (B := siteColours K)
  have e := FrozenCutChecks.freeze_equiv (siteOr K K')
    ((a.symm.trans (rayInjectiveExecutionRaw_reselect hMGU hsame)).trans b)
  rw [← freeze_freeze (contracted hMGU X (siteColours K)),
    freeze_eq_self (noSelectedRay_freeze_of (noSelectedRay_contracted hMGU h))] at e
  exact ⟨e⟩

theorem frozenContraction_siteOr_left (h : X.NoSelectedRay (siteColours K)) :
    (frozenContraction hMGU (siteOr K K') X).PresentationEquivalent
      (frozenContraction hMGU K' X) := by
  rw [siteOr_comm]
  exact frozenContraction_siteOr_right hMGU h

end Frozen

/-! ## Solvable forests: smaller selections, presentations, and the sides of a union -/

section Forests

variable {σ : Signature} {R R' X Y : RawConstellation σ} {B B' : Bool → Nat → Prop} {N : Nat}

/-- **A solvable forest is one for every smaller selection.** -/
theorem SolvableForest.mono (hB : ∀ p f, B p f → B' p f) (H : SolvableForest R B' N) :
    SolvableForest R B N := by
  obtain ⟨κ, hκ⟩ := H.solvable
  exact ⟨H.support, RawConstellation.AtMostOnePartner.mono hB H.partner, H.acyclic.mono hB, κ,
    fun s s' hd => hκ s s' (Dual.mono hB hd)⟩

/-- **A solvable forest is one in every presentation**, for some bound of the support. -/
theorem SolvableForest.of_equivalent (h : R.PresentationEquivalent R')
    (H : SolvableForest R B N) : ∃ M, SolvableForest R' B M := by
  obtain ⟨e⟩ := h
  obtain ⟨M, hM⟩ := RawConstellation.SupportBelow.exists_of_presentationEquiv e H.support
  obtain ⟨κ, hκ⟩ := H.solvable
  classical
  let κ' : Nat → Nat → Term σ := fun j =>
    if hj : (R' j).isSome then fun x =>
      κ (e.symm.occurrence.forward ⟨j, hj⟩).val ((e.symm.star ⟨j, hj⟩).permutation.forward x)
    else Term.var
  have key : ∀ {j : Nat} (s : IndexedRay R' j), Term.subst (κ' j) (Term.underlying s.value) =
      Term.subst (κ (e.symm.occurrence.forward s.occurrence).val)
        (Term.underlying (e.symm.ray s).value) := by
    intro j s
    have hj : κ' j = fun x => κ (e.symm.occurrence.forward s.occurrence).val
        ((e.symm.star s.occurrence).permutation.forward x) := by
      simp only [κ']
      rw [dite_eq_left (show (R' j).isSome from s.occurrence.property)]
      rfl
    rw [hj, e.symm.ray_value s, Term.underlying_rename, Term.subst_rename]
  refine ⟨M, hM, RawConstellation.AtMostOnePartner.of_presentationEquiv e H.partner,
    (DependencyAcyclic.presentationEquiv_iff e).mp H.acyclic, κ', fun s s' hd => ?_⟩
  rw [key s, key s']
  refine hκ (e.symm.ray s) (e.symm.ray s') ?_
  rw [e.symm.ray_value, e.symm.ray_value]
  exact dual_rename B _ _ _ _ hd

/-- **The left side of a solvable forest is one.** -/
theorem SolvableForest.left (H : SolvableForest (X.disjointUnion Y) B N) :
    SolvableForest X B N := by
  obtain ⟨κ, hκ⟩ := H.solvable
  exact ⟨supportBelow_left H.support, (RawConstellation.RayEmbedding.inl X Y).atMostOnePartner
    H.partner, DependencyAcyclic.left_of_disjointUnion H.acyclic, fun i => κ (2 * i),
    fun s s' hd => hκ (s.relabel (RawConstellation.disjointUnion_even X Y _))
      (s'.relabel (RawConstellation.disjointUnion_even X Y _)) hd⟩

/-- **And its right side**, for some bound of the support. -/
theorem SolvableForest.right (H : SolvableForest (X.disjointUnion Y) B N) :
    ∃ M, SolvableForest Y B M := by
  obtain ⟨M, H'⟩ := SolvableForest.of_equivalent ⟨RawConstellation.disjointUnion_comm X Y⟩ H
  exact ⟨M, SolvableForest.left H'⟩

/-- **A constellation with no link, of bounded support, is a solvable forest.** -/
theorem SolvableForest.of_noLink (hN : R.SupportBelow N)
    (hno : ∀ {i j : Nat} (r : IndexedRay R i) (s : IndexedRay R j), ¬ Dual B r.value s.value) :
    SolvableForest R B N := by
  have hone : R.AtMostOnePartner B := fun r s _ hd _ => absurd hd (hno r s)
  have hl : ∀ {a b : Nat × Nat}, ¬ R.LinkedRefs B a b := by
    rintro a b ⟨x, y, ha, hb, hd⟩
    obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef ha
    obtain ⟨s, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hb
    exact hno r s hd
  exact ⟨hN, hone, DependencyAcyclic.of_rank hone (fun _ => 0) (fun _ _ _ _ h => absurd h hl)
    (fun _ _ _ _ _ _ _ h => absurd h hl), fun _ => Term.var, fun r s hd => absurd hd (hno r s)⟩

end Forests

/-! ## The second stage's forest, from the joined one -/

section SecondForest

variable {L L₁ L₂ : StableSite → Prop} {R : RawConstellation signature} {N : Nat}

/-- **Reach for `L₁` is internal joining**, among the links of `L₁ ∪ L₂`. -/
theorem internallyJoined_of_linkReach {i j : Nat} (h : R.LinkReach (siteColours L₁) i j) :
    InternallyJoined R (siteColours (siteOr L₁ L₂)) (siteColours L₁) i j := by
  induction h with
  | refl => exact .refl _
  | @tail j k _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      exact ih.trans (.single ⟨(j, r.index.val), (k, s.index.val), r.value, s.value, rfl, rfl,
        r.rayRef_eq, s.rayRef_eq, Dual.mono siteColours_le_left hd, hd.1⟩)

/-- **A located ray with a colour of `L₂` has none of `L₁`**, when they are apart. -/
theorem not_hasSelectedColour_of_apart (hap : Apart L₁ L₂) {x : Term signature}
    (hx : LocatedRay L x) (h : HasSelectedColour (siteColours L₂) x) :
    ¬ HasSelectedColour (siteColours L₁) x := by
  rcases hx with ⟨b, ℓ, t, -, ht, rfl⟩ | hp
  · exact fun h₁ =>
      hap ℓ ((hasSelectedColour_siteRay ht).mp h₁) ((hasSelectedColour_siteRay ht).mp h)
  · exact (PlainTerm.not_hasSelectedColour hp h).elim

/-- **`R` contracts, along the links of `L₁`, to its free-ray contraction** (the library's
`Contraction`): from its links for `L₁ ∪ L₂` to the links for `L₂`. -/
theorem stage_contraction (hR : Located L R) (H₁ : SolvableForest R (siteColours L₁) N) :
    Contraction R (siteColours (siteOr L₁ L₂)) (siteColours L₁)
      (R.freeRayExecution (siteColours L₁)) (siteColours L₂) (refR R (siteColours L₁))
      (fun a => starR H₁ a.1) where
  closed a b v w ha hb hd hv :=
    siteColours_closed (hR _ _ _ ha) (hR _ _ _ hb) (Dual.mono (siteColours_le _) hd) hv
  internal_acyclic := H₁.acyclic
  link a b v w ha hb hd hvI := by
    have hd₂ := (dual_or_of_siteOr (hR _ _ _ ha) (hR _ _ _ hb) hd).resolve_left fun h => hvI h.1
    have hwI : ¬ HasSelectedColour (siteColours L₁) w := fun hw =>
      hvI (siteColours_closed (hR _ _ _ hb) (hR _ _ _ ha) (Dual.mono (siteColours_le _) hd.symm) hw)
    exact ⟨v, w, (refR_of_free H₁ ha fun _ _ _ h => hvI h.1).2,
      (refR_of_free H₁ hb fun _ _ _ h => hwI h.1).2, hd₂⟩
  star a v ha _ hvI := (refR_of_free H₁ ha fun _ _ _ h => hvI h.1).1
  same a b v w _ _ _ _ hab := by
    show starR H₁ a.1 = starR H₁ b.1
    rw [hab]
  inside a b v w ha hb hd hv := by
    have hw := siteColours_closed (hR _ _ _ ha) (hR _ _ _ hb) (Dual.mono (siteColours_le _) hd) hv
    have hcl := (classOf_eq_iff H₁ ⟨a.1, RawConstellation.isSome_of_rayRef ha⟩
      ⟨b.1, RawConstellation.isSome_of_rayRef hb⟩).mpr
        (RawConstellation.LinkReach.single (linked_of_refs ha hb ⟨hv, hw, hd.2.2⟩))
    show starR H₁ a.1 = starR H₁ b.1
    rw [starR_eq H₁ ⟨a.1, RawConstellation.isSome_of_rayRef ha⟩,
      starR_eq H₁ ⟨b.1, RawConstellation.isSome_of_rayRef hb⟩, hcl]
  inj a b a₀ b₀ v w v₀ w₀ ha hb _ _ _ _ hvI hwI heq := by
    obtain ⟨q, hq⟩ := exists_portRef H₁ ha fun _ _ _ hd => hvI hd.1
    obtain ⟨q', hq'⟩ := exists_portRef H₁ hb fun _ _ _ hd => hwI hd.1
    rw [← hq, ← hq', refR_portRef H₁, refR_portRef H₁] at heq
    simp only [Prod.mk.injEq] at heq
    have ed := RayInjectiveCorrectSaturatedDiagram.natCode_injective heq.1
    generalize hda : classOf H₁ ⟨a.1, RawConstellation.isSome_of_rayRef ha⟩ = da at q hq ed heq
    generalize hdb : classOf H₁ ⟨b.1, RawConstellation.isSome_of_rayRef hb⟩ = db at q' hq' ed heq
    subst ed
    have eq : q = q' := Fin.ext heq.2
    subst eq
    exact hq.symm.trans hq'

/-- **Every link for `L₂` of the free-ray contraction lifts** to a link of `R`, which is not one for
`L₁` (`L₁` and `L₂` apart). -/
theorem stage_lifts (hR : Located L R) (hap : Apart L₁ L₂)
    (H₁ : SolvableForest R (siteColours L₁) N) :
    Contraction.Lifts R (siteColours (siteOr L₁ L₂)) (siteColours L₁)
      (R.freeRayExecution (siteColours L₁)) (siteColours L₂) (refR R (siteColours L₁)) := by
  intro a' b' v' w' ha' hb' hd'
  obtain ⟨d, q, hk, hp, rfl⟩ := freeRay_rayRef_iff.mp ha'
  obtain ⟨d', q', hk', hp', rfl⟩ := freeRay_rayRef_iff.mp hb'
  refine ⟨portRef d q, portRef d' q', _, _, rayRef_portRef d q, rayRef_portRef d' q',
    Dual.mono siteColours_le_right hd',
    not_hasSelectedColour_of_apart hap (hR _ _ _ (rayRef_portRef d q)) hd'.1, ?_, ?_⟩
  · rw [refR_portRef H₁]
    exact Prod.ext hk hp
  · rw [refR_portRef H₁]
    exact Prod.ext hk' hp'

/-- **Each class of `L₁` is connected** by internal links. -/
theorem stage_connected (H₁ : SolvableForest R (siteColours L₁) N) :
    Contraction.Connected R (siteColours (siteOr L₁ L₂)) (siteColours L₁)
      (fun a => starR H₁ a.1) := by
  intro a b v w ha hb _ _ _ _ hc
  have hc' : starR H₁ a.1 = starR H₁ b.1 := hc
  rw [starR_eq H₁ ⟨a.1, RawConstellation.isSome_of_rayRef ha⟩,
    starR_eq H₁ ⟨b.1, RawConstellation.isSome_of_rayRef hb⟩] at hc'
  exact internallyJoined_of_linkReach ((classOf_eq_iff H₁ _ _).mp
    (RayInjectiveCorrectSaturatedDiagram.natCode_injective hc'))

/-- **The free-ray contraction has at most one partner per ray for `L₂`**: two partners lift to two
partners of one ray of `R`. -/
theorem stage_atMostOnePartner (hR : Located L R) (hap : Apart L₁ L₂)
    (H₁₂ : SolvableForest R (siteColours (siteOr L₁ L₂)) N) :
    (R.freeRayExecution (siteColours L₁)).AtMostOnePartner (siteColours L₂) := by
  have H₁ : SolvableForest R (siteColours L₁) N := SolvableForest.mono siteColours_le_left H₁₂
  have C := stage_contraction (L₂ := L₂) hR H₁
  have hl := stage_lifts hR hap H₁
  have h : R.AtMostOnePartner (siteColours (siteOr L₁ L₂)) := H₁₂.partner
  rw [RawConstellation.atMostOnePartner_iff_refs] at h ⊢
  intro a b c v w w' ha hb hc hd hd'
  obtain ⟨a₁, b₁, v₁, w₁, ha₁, hb₁, hd₁, hI₁, hfa₁, hfb₁⟩ := hl _ _ _ _ ha hb hd
  obtain ⟨a₂, c₂, v₂, w₂, ha₂, hc₂, hd₂, hI₂, hfa₂, hfc₂⟩ := hl _ _ _ _ ha hc hd'
  have e : a₁ = a₂ := C.inj a₁ a₂ b₁ c₂ v₁ v₂ w₁ w₂ ha₁ ha₂ hb₁ hc₂ hd₁ hd₂ hI₁ hI₂
    (hfa₁.trans hfa₂.symm)
  subst e
  have ev : v₂ = v₁ := Option.some.inj (ha₂.symm.trans ha₁)
  subst ev
  rw [← hfb₁, ← hfc₂, h a₁ b₁ c₂ v₂ w₁ w₂ ha₁ hb₁ hc₂ hd₁ hd₂]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Every link of the contracted constellation is one of the free-ray contraction**, at the same
references: instances that unify have originals that unify. -/
theorem stage_linkedRefs {B S : Bool → Nat → Prop} {a b : Nat × Nat}
    (h : (contracted hMGU R B).LinkedRefs S a b) : (R.freeRayExecution B).LinkedRefs S a b := by
  obtain ⟨y, y', ha, hb, hd⟩ := h
  obtain ⟨x, α, hα, hx, rfl⟩ := freeRay_rayRef_of_contracted hMGU ha
  obtain ⟨z, β, hβ, hz, rfl⟩ := freeRay_rayRef_of_contracted hMGU hb
  exact ⟨x, z, hx, hz, dual_of_subst_plain hα hβ hd⟩

/-- **A solution of the joined links gives one of the second stage's**: it factors through the
principal solution of each class of `L₁`, and the factors solve the links of the instances. -/
theorem stage_solvable (H₁₂ : SolvableForest R (siteColours (siteOr L₁ L₂)) N) :
    ∃ κ : Nat → Nat → Term signature,
      (contracted hMGU R (siteColours L₁)).LinksSolvedBySubstitutions (siteColours L₂) κ := by
  obtain ⟨κ, hκ⟩ := H₁₂.solvable
  have hκ₁ : R.LinksSolvedBySubstitutions (siteColours L₁) κ :=
    fun s s' hd => hκ s s' (Dual.mono siteColours_le_left hd)
  let τ : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁) →
      Nat → Term signature := fun d => Classical.choose (exists_factor hMGU d hκ₁)
  have hτ : ∀ d v x, Term.subst (τ d) (vertexSubst hMGU d v x) =
      κ (d.onRaw.presentation.map.vertex v) x :=
    fun d => Classical.choose_spec (exists_factor hMGU d hκ₁)
  classical
  let κ' : Nat → Nat → Term signature := fun k =>
    if h : ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁),
        d.val.val.natCode = k then τ (Classical.choose h) else Term.var
  have hκ' : ∀ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁),
      κ' d.val.val.natCode = τ d := by
    intro d
    have hex : ∃ d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁),
        d'.val.val.natCode = d.val.val.natCode := ⟨d, rfl⟩
    simp only [κ']
    rw [dite_eq_left hex]
    congr 1
    exact RayInjectiveCorrectSaturatedDiagram.natCode_injective (Classical.choose_spec hex)
  have hfac : ∀ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁))
      (v : Fin d.onRaw.presentation.graph.vertexCount) (x : Term signature),
      Term.subst (τ d) (Term.underlying (Term.subst (vertexSubst hMGU d v) x)) =
        Term.subst (κ (d.onRaw.presentation.map.vertex v)) (Term.underlying x) := by
    intro d v x
    rw [underlying_subst_plain (plainTerm_vertexSubst hMGU d v), SourceDualDescent.subst_subst]
    congr 1
    funext w
    exact hτ d v w
  refine ⟨κ', LinksSolved.of_refs fun c c' y y' hy hy' hd => ?_⟩
  obtain ⟨d, q, hk, -, rfl⟩ := (contracted_rayRef_iff hMGU).mp hy
  obtain ⟨d', q', hk', -, rfl⟩ := (contracted_rayRef_iff hMGU).mp hy'
  have hdR := dual_of_subst_plain (plainTerm_vertexSubst hMGU d _)
    (plainTerm_vertexSubst hMGU d' _) hd
  rw [← hk, ← hk', hκ', hκ']
  exact (hfac d _ _).trans ((LinksSolved.refs hκ (rayRef_portRef d q) (rayRef_portRef d' q')
    (Dual.mono siteColours_le_right hdR)).trans (hfac d' _ _).symm)

/-- **The second stage's forest, from the joined one.** If `R` is located and a solvable forest for
the colours of `L₁ ∪ L₂`, with `L₁` and `L₂` apart, then its contraction for `L₁` is a solvable
forest for the colours of `L₂`. So C6's third forest is not a separate hypothesis. -/
theorem exists_second_forest (hR : Located L R) (hap : Apart L₁ L₂)
    (H₁₂ : SolvableForest R (siteColours (siteOr L₁ L₂)) N) :
    ∃ M, SolvableForest (contracted hMGU R (siteColours L₁)) (siteColours L₂) M := by
  have H₁ : SolvableForest R (siteColours L₁) N := SolvableForest.mono siteColours_le_left H₁₂
  obtain ⟨M, hM⟩ := contracted_supportBelow hMGU H₁
  exact ⟨M, hM, atMostOnePartner_of_linkedRefs (fun _ _ => stage_linkedRefs hMGU)
      (stage_atMostOnePartner hR hap H₁₂),
    dependencyAcyclic_of_linkedRefs (fun _ _ => stage_linkedRefs hMGU)
      ((stage_contraction (L₂ := L₂) hR H₁).dependencyAcyclic_of_lifts (stage_lifts hR hap H₁)
        (stage_connected H₁) H₁₂.acyclic),
    stage_solvable hMGU H₁₂⟩

end SecondForest

/-! ## Frozen contractions in turn -/

section Stages

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L L₁ L₂ : StableSite → Prop} {R u : RawConstellation signature} {N : Nat}

/-- **C6 from the joined forest alone**: `R` located and a solvable forest for the colours of
`L₁ ∪ L₂`, with `L₁` and `L₂` apart. -/
theorem contracted_stages_of_forest (hR : Located L R) (hap : Apart L₁ L₂)
    (H : SolvableForest R (siteColours (siteOr L₁ L₂)) N) :
    (contracted hMGU (contracted hMGU R (siteColours L₁)) (siteColours L₂)).PresentationEquivalent
      (contracted hMGU R (siteColours (siteOr L₁ L₂))) := by
  obtain ⟨M, H₂⟩ := exists_second_forest hMGU hR hap H
  exact contracted_stages hMGU hR hap (SolvableForest.mono siteColours_le_left H) H H₂

/-- Two frozen contractions in turn, at sites apart. -/
theorem frozenContraction_stages_of_apart (hR : Located L R) (hap : Apart L₁ L₂)
    (H : SolvableForest R (siteColours (siteOr L₁ L₂)) N) :
    (frozenContraction hMGU L₂ (frozenContraction hMGU L₁ R)).PresentationEquivalent
      (frozenContraction hMGU (siteOr L₁ L₂) R) := by
  obtain ⟨M, H₂⟩ := exists_second_forest hMGU hR hap H
  obtain ⟨e⟩ := contracted_stages_frozen hMGU hR hap
    (SolvableForest.mono siteColours_le_left H) H H₂
  have e' := FrozenCutChecks.freeze_equiv L₂ e
  rw [freeze_freeze] at e'
  exact ⟨e'⟩

/-- **Two frozen contractions in turn are one, at both interfaces**: `R` located and a solvable
forest for the colours of `L₁ ∪ L₂`. The interfaces need not be apart: after the first, there is no
ray at `L₁`, so the second is the one at the sites of `L₂` outside `L₁`. -/
theorem frozenContraction_stages (hR : Located L R)
    (H : SolvableForest R (siteColours (siteOr L₁ L₂)) N) :
    (frozenContraction hMGU L₂ (frozenContraction hMGU L₁ R)).PresentationEquivalent
      (frozenContraction hMGU (siteOr L₁ L₂) R) := by
  classical
  let L₂' : StableSite → Prop := fun ℓ => L₂ ℓ ∧ ¬ L₁ ℓ
  let C : StableSite → Prop := fun ℓ => L₂ ℓ ∧ L₁ ℓ
  have h₁ : siteOr L₁ L₂' = siteOr L₁ L₂ := funext fun ℓ => propext
    ⟨fun h => h.elim .inl fun h => .inr h.1, fun h => h.elim .inl fun h =>
      if h' : L₁ ℓ then .inl h' else .inr ⟨h, h'⟩⟩
  have h₂ : siteOr L₂' C = L₂ := funext fun ℓ => propext
    ⟨fun h => h.elim (fun h => h.1) fun h => h.1, fun h =>
      if h' : L₁ ℓ then .inr ⟨h, h'⟩ else .inl ⟨h, h'⟩⟩
  have hno : (frozenContraction hMGU L₁ R).NoSelectedRay (siteColours C) := fun r hr =>
    noSelectedRay_freeze L₁ _ r (HasSelectedColour.mono (fun _ _ ⟨ℓ, h, e⟩ => ⟨ℓ, h.2, e⟩) hr)
  obtain ⟨a⟩ := frozenContraction_siteOr_right hMGU (K := L₂') hno
  rw [h₂] at a
  have hap : Apart L₁ L₂' := fun _ h h' => h'.2 h
  obtain ⟨b⟩ := frozenContraction_stages_of_apart hMGU hR hap (h₁ ▸ H)
  rw [h₁] at b
  exact ⟨a.trans b⟩

/-- **And in the other order.** -/
theorem frozenContraction_stages_symm (hR : Located L R)
    (H : SolvableForest R (siteColours (siteOr L₁ L₂)) N) :
    (frozenContraction hMGU L₁ (frozenContraction hMGU L₂ R)).PresentationEquivalent
      (frozenContraction hMGU (siteOr L₁ L₂) R) := by
  rw [siteOr_comm] at H ⊢
  exact frozenContraction_stages hMGU hR H

/-- **The forests of a one-class tree**: if `R ⊎ u` is a one-class tree for `selectStable`, then `R`
is a solvable forest for the colours of any set of sites, whatever `u` (the first two forests of
C6's `exists_forests_of_tree`, which asks more of `u` for its third). -/
theorem exists_joined_forest_of_tree {K : StableSite → Prop}
    (hone : (R.disjointUnion u).AtMostOnePartner selectStable)
    (hacyc : DependencyAcyclic (R.disjointUnion u) selectStable)
    (hconn : ∀ o o' : (R.disjointUnion u).Occurrence,
      (R.disjointUnion u).LinkReach selectStable o.val o'.val)
    (hsc : (R.disjointUnion u).SingleClass selectStable) :
    ∃ N, SolvableForest R (siteColours K) N := by
  obtain ⟨N, hN⟩ := supportBelow_of_singleClass hone hsc hconn
  obtain ⟨κ, hκ⟩ := hone.exists_linksSolvedBySubstitutions_of_singleClass hN hacyc hsc hconn
  exact ⟨N, solvableForest_of_tree hN hone hacyc hκ⟩

end Stages

/-! ## C7b: two cuts -/

section TwoCuts

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L LΦ LΨ LΩ LA LB : StableSite → Prop} {Φ Ψ Ω u : RawConstellation signature} {N : Nat}

/-- **`A` first, then `B`, with no link across at `A`**: then `Ω` is to be frozen at `A` too. -/
theorem frozenCut_left_of_noLinkAcross (hR : Located L ((Φ.disjointUnion Ψ).disjointUnion Ω))
    (hΩ : (Φ.disjointUnion Ψ).NoLinkAcross Ω (siteColours LA))
    (H : SolvableForest ((Φ.disjointUnion Ψ).disjointUnion Ω) (siteColours (siteOr LA LB)) N) :
    (frozenCut hMGU LB (frozenCut hMGU LA Φ Ψ)
        (frozenContraction hMGU LA Ω)).PresentationEquivalent
      (frozenContraction hMGU (siteOr LA LB) ((Φ.disjointUnion Ψ).disjointUnion Ω)) := by
  obtain ⟨e₁⟩ := frozenContraction_disjointUnion hMGU hΩ
  obtain ⟨e₂⟩ := frozenContraction_equivalent hMGU (L := LB) ⟨e₁.symm⟩
  obtain ⟨e₃⟩ := frozenContraction_stages hMGU hR H
  exact ⟨e₂.trans e₃⟩

/-- **`B` first, then `A`, with no link across at `B`**: then `Φ` is to be frozen at `B` too. -/
theorem frozenCut_right_of_noLinkAcross (hR : Located L ((Φ.disjointUnion Ψ).disjointUnion Ω))
    (hΦ : Φ.NoLinkAcross (Ψ.disjointUnion Ω) (siteColours LB))
    (H : SolvableForest ((Φ.disjointUnion Ψ).disjointUnion Ω) (siteColours (siteOr LA LB)) N) :
    (frozenCut hMGU LA (frozenContraction hMGU LB Φ)
        (frozenCut hMGU LB Ψ Ω)).PresentationEquivalent
      (frozenContraction hMGU (siteOr LA LB) ((Φ.disjointUnion Ψ).disjointUnion Ω)) := by
  obtain ⟨e₀⟩ := frozenContraction_equivalent hMGU (L := LB)
    ⟨RawConstellation.disjointUnion_assoc Φ Ψ Ω⟩
  obtain ⟨e₁⟩ := frozenContraction_disjointUnion hMGU hΦ
  obtain ⟨e₂⟩ := frozenContraction_equivalent hMGU (L := LA) ⟨(e₀.trans e₁).symm⟩
  obtain ⟨e₃⟩ := frozenContraction_stages_symm hMGU hR H
  exact ⟨e₂.trans e₃⟩

/-- **C7b, `A` first, then `B`**, against the simultaneous frozen contraction: `R = (Φ ⊎ Ψ) ⊎ Ω`
located and a solvable forest for the colours of `L_A ∪ L_B`, and `Ω` without rays at `L_A`. Nothing
is asked of `Φ` or `Ψ` at `L_B`. -/
theorem frozenCut_left (hR : Located L ((Φ.disjointUnion Ψ).disjointUnion Ω))
    (hΩ : Ω.NoSelectedRay (siteColours LA))
    (H : SolvableForest ((Φ.disjointUnion Ψ).disjointUnion Ω) (siteColours (siteOr LA LB)) N) :
    (frozenCut hMGU LB (frozenCut hMGU LA Φ Ψ) Ω).PresentationEquivalent
      (frozenContraction hMGU (siteOr LA LB) ((Φ.disjointUnion Ψ).disjointUnion Ω)) := by
  obtain ⟨e₁⟩ := frozenContraction_disjointUnion_right hMGU (X := Φ.disjointUnion Ψ) hΩ
  obtain ⟨e₂⟩ := frozenContraction_equivalent hMGU (L := LB) ⟨e₁.symm⟩
  obtain ⟨e₃⟩ := frozenContraction_stages hMGU hR H
  exact ⟨e₂.trans e₃⟩

/-- **C7b, `B` first, then `A`**, against the simultaneous frozen contraction: `R = (Φ ⊎ Ψ) ⊎ Ω`
located and a solvable forest for the colours of `L_A ∪ L_B`, and `Φ` without rays at `L_B`. Nothing
is asked of `Ψ` or `Ω` at `L_A`. -/
theorem frozenCut_right (hR : Located L ((Φ.disjointUnion Ψ).disjointUnion Ω))
    (hΦ : Φ.NoSelectedRay (siteColours LB))
    (H : SolvableForest ((Φ.disjointUnion Ψ).disjointUnion Ω) (siteColours (siteOr LA LB)) N) :
    (frozenCut hMGU LA Φ (frozenCut hMGU LB Ψ Ω)).PresentationEquivalent
      (frozenContraction hMGU (siteOr LA LB) ((Φ.disjointUnion Ψ).disjointUnion Ω)) := by
  obtain ⟨e₀⟩ := frozenContraction_equivalent hMGU (L := LB)
    ⟨RawConstellation.disjointUnion_assoc Φ Ψ Ω⟩
  obtain ⟨e₁⟩ := frozenContraction_disjointUnion_left hMGU (Y := Ψ.disjointUnion Ω) hΦ
  obtain ⟨e₂⟩ := frozenContraction_equivalent hMGU (L := LA) ⟨(e₀.trans e₁).symm⟩
  obtain ⟨e₃⟩ := frozenContraction_stages_symm hMGU hR H
  exact ⟨e₂.trans e₃⟩

/-- **C7b, for solvable forests.** Let `R = (Φ ⊎ Ψ) ⊎ Ω` be located and a solvable forest for the
colours of `L_A ∪ L_B`, with no ray of `Φ` at `L_B` and no ray of `Ω` at `L_A`. Then the two frozen
cuts, `A` first then `B`, and `B` first then `A`, are each equivalent to the simultaneous frozen
contraction of `R`, and so to each other. -/
theorem two_cuts_of_forest (hR : Located L ((Φ.disjointUnion Ψ).disjointUnion Ω))
    (hΦ : Φ.NoSelectedRay (siteColours LB)) (hΩ : Ω.NoSelectedRay (siteColours LA))
    (H : SolvableForest ((Φ.disjointUnion Ψ).disjointUnion Ω) (siteColours (siteOr LA LB)) N) :
    (frozenCut hMGU LB (frozenCut hMGU LA Φ Ψ) Ω).PresentationEquivalent
        (frozenContraction hMGU (siteOr LA LB) ((Φ.disjointUnion Ψ).disjointUnion Ω)) ∧
      (frozenCut hMGU LA Φ (frozenCut hMGU LB Ψ Ω)).PresentationEquivalent
        (frozenContraction hMGU (siteOr LA LB) ((Φ.disjointUnion Ψ).disjointUnion Ω)) ∧
      (frozenCut hMGU LB (frozenCut hMGU LA Φ Ψ) Ω).PresentationEquivalent
        (frozenCut hMGU LA Φ (frozenCut hMGU LB Ψ Ω)) := by
  obtain ⟨e₁⟩ := frozenCut_left hMGU hR hΩ H
  obtain ⟨e₂⟩ := frozenCut_right hMGU hR hΦ H
  exact ⟨⟨e₁⟩, ⟨e₂⟩, ⟨e₁.trans e₂.symm⟩⟩

/-- **C7b, on one-class trees.** The same when `R ⊎ u` is a one-class tree for `selectStable` (at
most one partner per ray, acyclic, every two stars reaching each other, exactly one class), with
`Φ`, `Ψ` and `Ω` located. Nothing else is asked of `u`, nor of `R` on its own. -/
theorem two_cuts_of_tree (hΦ : Located LΦ Φ) (hΨ : Located LΨ Ψ) (hΩ : Located LΩ Ω)
    (hΦB : Φ.NoSelectedRay (siteColours LB)) (hΩA : Ω.NoSelectedRay (siteColours LA))
    (hone : (((Φ.disjointUnion Ψ).disjointUnion Ω).disjointUnion u).AtMostOnePartner selectStable)
    (hacyc : DependencyAcyclic (((Φ.disjointUnion Ψ).disjointUnion Ω).disjointUnion u)
      selectStable)
    (hconn : ∀ o o' : (((Φ.disjointUnion Ψ).disjointUnion Ω).disjointUnion u).Occurrence,
      (((Φ.disjointUnion Ψ).disjointUnion Ω).disjointUnion u).LinkReach selectStable o.val o'.val)
    (hsc : (((Φ.disjointUnion Ψ).disjointUnion Ω).disjointUnion u).SingleClass selectStable) :
    (frozenCut hMGU LB (frozenCut hMGU LA Φ Ψ) Ω).PresentationEquivalent
        (frozenContraction hMGU (siteOr LA LB) ((Φ.disjointUnion Ψ).disjointUnion Ω)) ∧
      (frozenCut hMGU LA Φ (frozenCut hMGU LB Ψ Ω)).PresentationEquivalent
        (frozenContraction hMGU (siteOr LA LB) ((Φ.disjointUnion Ψ).disjointUnion Ω)) ∧
      (frozenCut hMGU LB (frozenCut hMGU LA Φ Ψ) Ω).PresentationEquivalent
        (frozenCut hMGU LA Φ (frozenCut hMGU LB Ψ Ω)) := by
  obtain ⟨N, H⟩ := exists_joined_forest_of_tree (K := siteOr LA LB) hone hacyc hconn hsc
  exact two_cuts_of_forest hMGU (Located.disjointUnion (Located.disjointUnion hΦ hΨ) hΩ) hΦB hΩA H

end TwoCuts

/-! ## Two cuts through wirings -/

section Wired

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L LA LB : StableSite → Prop} {P KA Q KB S u : RawConstellation signature} {N : Nat}

/-- **C7b, through wirings, for solvable forests.** The model's cut configuration of `P` and `Q`
through the wiring `K` is `compose P K Q`. Here `P` and `Q` are cut through `K_A` at `L_A`, and `Q`
and `S` through `K_B` at `L_B`, with `P` and `K_A` without rays at `L_B`, and `K_B` and `S` without
rays at `L_A`. -/
theorem two_wired_cuts_of_forest (hR : Located L (compose (compose P KA Q) KB S))
    (hP : P.NoSelectedRay (siteColours LB)) (hKA : KA.NoSelectedRay (siteColours LB))
    (hKB : KB.NoSelectedRay (siteColours LA)) (hS : S.NoSelectedRay (siteColours LA))
    (H : SolvableForest (compose (compose P KA Q) KB S) (siteColours (siteOr LA LB)) N) :
    (frozenContraction hMGU LB
        (compose (frozenContraction hMGU LA (compose P KA Q)) KB S)).PresentationEquivalent
        (frozenContraction hMGU (siteOr LA LB) (compose (compose P KA Q) KB S)) ∧
      (frozenContraction hMGU LA
        (compose P KA (frozenContraction hMGU LB (compose Q KB S)))).PresentationEquivalent
        (frozenContraction hMGU (siteOr LA LB) (compose (compose P KA Q) KB S)) ∧
      (frozenContraction hMGU LB
        (compose (frozenContraction hMGU LA (compose P KA Q)) KB S)).PresentationEquivalent
        (frozenContraction hMGU LA
          (compose P KA (frozenContraction hMGU LB (compose Q KB S)))) := by
  have a₀ := RawConstellation.disjointUnion_assoc (compose P KA Q) KB S
  obtain ⟨M, H'⟩ := SolvableForest.of_equivalent ⟨a₀⟩ H
  obtain ⟨⟨e₁⟩, ⟨e₂⟩, -⟩ := two_cuts_of_forest hMGU (Φ := P.disjointUnion KA) (Ψ := Q)
    (Ω := KB.disjointUnion S) (Located.of_presentationEquiv a₀ hR) (hP.disjointUnion hKA)
    (hKB.disjointUnion hS) H'
  obtain ⟨j⟩ := frozenContraction_equivalent hMGU (L := siteOr LA LB) ⟨a₀⟩
  obtain ⟨l⟩ := frozenContraction_equivalent hMGU (L := LB)
    ⟨RawConstellation.disjointUnion_assoc (frozenContraction hMGU LA (compose P KA Q)) KB S⟩
  obtain ⟨r₀⟩ := frozenContraction_equivalent hMGU (L := LB)
    ⟨RawConstellation.disjointUnion_assoc Q KB S⟩
  obtain ⟨r⟩ := frozenContraction_equivalent hMGU (L := LA)
    ⟨(RawConstellation.PresentationEquiv.refl (P.disjointUnion KA)).disjointUnion r₀⟩
  have left := (l.trans e₁).trans j.symm
  have right := (r.trans e₂).trans j.symm
  exact ⟨⟨left⟩, ⟨right⟩, ⟨left.trans right.symm⟩⟩

/-- **C7b, through wirings, on one-class trees.** -/
theorem two_wired_cuts_of_tree (hR : Located L (compose (compose P KA Q) KB S))
    (hP : P.NoSelectedRay (siteColours LB)) (hKA : KA.NoSelectedRay (siteColours LB))
    (hKB : KB.NoSelectedRay (siteColours LA)) (hS : S.NoSelectedRay (siteColours LA))
    (hone : ((compose (compose P KA Q) KB S).disjointUnion u).AtMostOnePartner selectStable)
    (hacyc : DependencyAcyclic ((compose (compose P KA Q) KB S).disjointUnion u) selectStable)
    (hconn : ∀ o o' : ((compose (compose P KA Q) KB S).disjointUnion u).Occurrence,
      ((compose (compose P KA Q) KB S).disjointUnion u).LinkReach selectStable o.val o'.val)
    (hsc : ((compose (compose P KA Q) KB S).disjointUnion u).SingleClass selectStable) :
    (frozenContraction hMGU LB
        (compose (frozenContraction hMGU LA (compose P KA Q)) KB S)).PresentationEquivalent
        (frozenContraction hMGU (siteOr LA LB) (compose (compose P KA Q) KB S)) ∧
      (frozenContraction hMGU LA
        (compose P KA (frozenContraction hMGU LB (compose Q KB S)))).PresentationEquivalent
        (frozenContraction hMGU (siteOr LA LB) (compose (compose P KA Q) KB S)) ∧
      (frozenContraction hMGU LB
        (compose (frozenContraction hMGU LA (compose P KA Q)) KB S)).PresentationEquivalent
        (frozenContraction hMGU LA
          (compose P KA (frozenContraction hMGU LB (compose Q KB S)))) := by
  obtain ⟨N, H⟩ := exists_joined_forest_of_tree (K := siteOr LA LB) hone hacyc hconn hsc
  exact two_wired_cuts_of_forest hMGU hR hP hKA hKB hS H

end Wired

/-! ## Two cuts, executed with every stable site selected -/

section Executed

/-- **Every link of `X` is at a site of `L`**, for `selectStable`: the hypothesis of C5. -/
def LinksAt (L : StableSite → Prop) (X : RawConstellation signature) : Prop :=
  ∀ (i j : Nat) (r : IndexedRay X i) (s : IndexedRay X j), Dual selectStable r.value s.value →
    HasSelectedColour (siteColours L) r.value

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L L₁ L₂ LA LB : StableSite → Prop} {R X Y P KA Q KB S u : RawConstellation signature} {N : Nat}

theorem linksAt_of_equivalent (h : X.PresentationEquivalent Y) (hX : LinksAt L X) :
    LinksAt L Y := by
  obtain ⟨e⟩ := h
  intro i j r s hd
  have hd' : Dual selectStable (e.symm.ray r).value (e.symm.ray s).value := by
    rw [e.symm.ray_value, e.symm.ray_value]
    exact dual_rename selectStable _ _ _ _ hd
  have := hX _ _ (e.symm.ray r) (e.symm.ray s) hd'
  rw [e.symm.ray_value] at this
  exact (hasSelectedColour_rename _ _ _).mp this

/-- **The links of a frozen contraction** of `R` at `L₁` are at the sites of `L₂`, if those of `R`
are at the sites of `L₁ ∪ L₂`: a link is between rays that are not frozen, plain instances of two
linked rays of `R`. -/
theorem linksAt_frozenContraction (h : LinksAt (siteOr L₁ L₂) R) :
    LinksAt L₂ (frozenContraction hMGU L₁ R) := by
  intro i j r s hd
  obtain ⟨y, hy, hr⟩ := freeze_ray r.rayRef_eq
  obtain ⟨z, hz, hs⟩ := freeze_ray s.rayRef_eq
  rw [hr, hs] at hd
  rw [hr]
  have hy₁ : ¬ HasSelectedColour (siteColours L₁) y := fun h₁ =>
    not_hasSelectedColour_freezeRay h₁ hd.1
  have hz₁ : ¬ HasSelectedColour (siteColours L₁) z := fun h₁ =>
    not_hasSelectedColour_freezeRay h₁ hd.2.1
  rw [freezeRay_of_not hy₁, freezeRay_of_not hz₁] at hd
  rw [freezeRay_of_not hy₁]
  obtain ⟨x, α, hα, hx, rfl⟩ := freeRay_rayRef_of_contracted hMGU hy
  obtain ⟨w, β, hβ, hw, rfl⟩ := freeRay_rayRef_of_contracted hMGU hz
  obtain ⟨d, q, -, -, rfl⟩ := freeRay_rayRef_iff.mp hx
  obtain ⟨d', q', -, -, rfl⟩ := freeRay_rayRef_iff.mp hw
  obtain ⟨t, -, ht⟩ := RawConstellation.exists_ray_of_rayRef (rayRef_portRef d q)
  obtain ⟨t', -, ht'⟩ := RawConstellation.exists_ray_of_rayRef (rayRef_portRef d' q')
  have hdR := dual_of_subst_plain hα hβ hd
  rw [← ht, ← ht'] at hdR
  have hcol := h _ _ t t' hdR
  rw [ht] at hcol
  rcases hasSelectedColour_siteOr.mp hcol with hc | hc
  · exact absurd (hc.subst α) hy₁
  · exact hc.subst α

/-- **The frozen execution** of `X` at `L`: the model's execution of `X`, with every stable site
selected, frozen at the sites of `L`. -/
noncomputable abbrev frozenExecution (L : StableSite → Prop) (X : RawConstellation signature) :
    RawConstellation signature :=
  freeze L (rayInjectiveExecutionRaw hMGU X selectStable)

theorem frozenExecution_equivalent (h : X.PresentationEquivalent Y) :
    (frozenExecution hMGU L X).PresentationEquivalent (frozenExecution hMGU L Y) := by
  obtain ⟨x⟩ := h
  obtain ⟨e⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable) x
  exact ⟨FrozenCutChecks.freeze_equiv L e⟩

/-- **The frozen execution is the frozen contraction**, when every link is at a site of `L` (C5). -/
theorem frozenExecution_equivalent_frozenContraction (h : LinksAt L X) :
    (frozenExecution hMGU L X).PresentationEquivalent (frozenContraction hMGU L X) := by
  obtain ⟨e⟩ := (FrozenCutSelection.execution_selectStable_equiv_contracted hMGU (h _ _)).2
  exact ⟨FrozenCutChecks.freeze_equiv L e⟩

/-- **C7b for the model's cuts, executed with every stable site selected, for solvable forests.**
With the hypotheses of `two_wired_cuts_of_forest`, let every link of the whole configuration be at a
site of `L_A ∪ L_B`, every link of `compose P K_A Q` at a site of `L_A`, and every link of
`compose Q K_B S` at a site of `L_B`. -/
theorem two_executed_cuts_of_forest (hR : Located L (compose (compose P KA Q) KB S))
    (hP : P.NoSelectedRay (siteColours LB)) (hKA : KA.NoSelectedRay (siteColours LB))
    (hKB : KB.NoSelectedRay (siteColours LA)) (hS : S.NoSelectedRay (siteColours LA))
    (hlink : LinksAt (siteOr LA LB) (compose (compose P KA Q) KB S))
    (hA : LinksAt LA (compose P KA Q)) (hB : LinksAt LB (compose Q KB S))
    (H : SolvableForest (compose (compose P KA Q) KB S) (siteColours (siteOr LA LB)) N) :
    (frozenExecution hMGU LB
        (compose (frozenExecution hMGU LA (compose P KA Q)) KB S)).PresentationEquivalent
        (frozenContraction hMGU (siteOr LA LB) (compose (compose P KA Q) KB S)) ∧
      (frozenExecution hMGU LA
        (compose P KA (frozenExecution hMGU LB (compose Q KB S)))).PresentationEquivalent
        (frozenContraction hMGU (siteOr LA LB) (compose (compose P KA Q) KB S)) ∧
      (frozenExecution hMGU LB
        (compose (frozenExecution hMGU LA (compose P KA Q)) KB S)).PresentationEquivalent
        (frozenExecution hMGU LA
          (compose P KA (frozenExecution hMGU LB (compose Q KB S)))) := by
  obtain ⟨⟨f₁⟩, ⟨f₂⟩, -⟩ := two_wired_cuts_of_forest hMGU hR hP hKA hKB hS H
  -- `A` first
  obtain ⟨a₁⟩ := frozenExecution_equivalent_frozenContraction hMGU hA
  obtain ⟨a₂⟩ := frozenExecution_equivalent hMGU (L := LB)
    (X := compose (frozenExecution hMGU LA (compose P KA Q)) KB S)
    ⟨(a₁.disjointUnion (RawConstellation.PresentationEquiv.refl KB)).disjointUnion
      (RawConstellation.PresentationEquiv.refl S)⟩
  obtain ⟨a₃⟩ := frozenContraction_disjointUnion_right hMGU (X := compose P KA Q)
    (hKB.disjointUnion hS)
  obtain ⟨a₀⟩ := frozenContraction_equivalent hMGU (L := LA)
    ⟨RawConstellation.disjointUnion_assoc (compose P KA Q) KB S⟩
  have hAB : LinksAt LB (compose (frozenContraction hMGU LA (compose P KA Q)) KB S) :=
    linksAt_of_equivalent
      ⟨(a₀.trans a₃).trans (RawConstellation.disjointUnion_assoc _ KB S).symm⟩
      (linksAt_frozenContraction hMGU hlink)
  obtain ⟨a₄⟩ := frozenExecution_equivalent_frozenContraction hMGU hAB
  -- `B` first
  obtain ⟨b₁⟩ := frozenExecution_equivalent_frozenContraction hMGU hB
  obtain ⟨b₂⟩ := frozenExecution_equivalent hMGU (L := LA)
    (X := compose P KA (frozenExecution hMGU LB (compose Q KB S)))
    ⟨(RawConstellation.PresentationEquiv.refl (P.disjointUnion KA)).disjointUnion b₁⟩
  have hBA : LinksAt LA (compose P KA (frozenContraction hMGU LB (compose Q KB S))) := by
    have hlink' : LinksAt (siteOr LB LA) (compose (compose P KA Q) KB S) := by
      rw [siteOr_comm]
      exact hlink
    obtain ⟨c₃⟩ := frozenContraction_disjointUnion_left hMGU (L := LB) (Y := compose Q KB S)
      (hP.disjointUnion hKA)
    have c₁ : (compose (compose P KA Q) KB S).PresentationEquiv
        ((P.disjointUnion KA).disjointUnion (compose Q KB S)) :=
      ((RawConstellation.disjointUnion_assoc (P.disjointUnion KA) Q KB).disjointUnion
        (RawConstellation.PresentationEquiv.refl S)).trans
        (RawConstellation.disjointUnion_assoc (P.disjointUnion KA) (Q.disjointUnion KB) S)
    obtain ⟨c₂⟩ := frozenContraction_equivalent hMGU (L := LB) ⟨c₁⟩
    exact linksAt_of_equivalent ⟨c₂.trans c₃⟩ (linksAt_frozenContraction hMGU hlink')
  obtain ⟨b₄⟩ := frozenExecution_equivalent_frozenContraction hMGU hBA
  have left := (a₂.trans a₄).trans f₁
  have right := (b₂.trans b₄).trans f₂
  exact ⟨⟨left⟩, ⟨right⟩, ⟨left.trans right.symm⟩⟩

/-- **C7b for the model's cuts, executed with every stable site selected, on one-class trees.** -/
theorem two_executed_cuts_of_tree (hR : Located L (compose (compose P KA Q) KB S))
    (hP : P.NoSelectedRay (siteColours LB)) (hKA : KA.NoSelectedRay (siteColours LB))
    (hKB : KB.NoSelectedRay (siteColours LA)) (hS : S.NoSelectedRay (siteColours LA))
    (hlink : LinksAt (siteOr LA LB) (compose (compose P KA Q) KB S))
    (hA : LinksAt LA (compose P KA Q)) (hB : LinksAt LB (compose Q KB S))
    (hone : ((compose (compose P KA Q) KB S).disjointUnion u).AtMostOnePartner selectStable)
    (hacyc : DependencyAcyclic ((compose (compose P KA Q) KB S).disjointUnion u) selectStable)
    (hconn : ∀ o o' : ((compose (compose P KA Q) KB S).disjointUnion u).Occurrence,
      ((compose (compose P KA Q) KB S).disjointUnion u).LinkReach selectStable o.val o'.val)
    (hsc : ((compose (compose P KA Q) KB S).disjointUnion u).SingleClass selectStable) :
    (frozenExecution hMGU LB
        (compose (frozenExecution hMGU LA (compose P KA Q)) KB S)).PresentationEquivalent
        (frozenContraction hMGU (siteOr LA LB) (compose (compose P KA Q) KB S)) ∧
      (frozenExecution hMGU LA
        (compose P KA (frozenExecution hMGU LB (compose Q KB S)))).PresentationEquivalent
        (frozenContraction hMGU (siteOr LA LB) (compose (compose P KA Q) KB S)) ∧
      (frozenExecution hMGU LB
        (compose (frozenExecution hMGU LA (compose P KA Q)) KB S)).PresentationEquivalent
        (frozenExecution hMGU LA
          (compose P KA (frozenExecution hMGU LB (compose Q KB S)))) := by
  obtain ⟨N, H⟩ := exists_joined_forest_of_tree (K := siteOr LA LB) hone hacyc hconn hsc
  exact two_executed_cuts_of_forest hMGU hR hP hKA hKB hS hlink hA hB H

end Executed

/-! ## Frozen rays are carried along, and can be instantiated -/

section Carried

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L : StableSite → Prop} {Ξ : RawConstellation signature} {N : Nat}

/-- **A plain ray is carried along by a frozen contraction**, in the star of its class, under the
principal substitution of its star: a plain ray (a frozen ray of an earlier cut, or padding) has no
partner, and nothing to freeze. -/
theorem plain_ray_carried (H : SolvableForest Ξ (siteColours L) N) {a : Nat × Nat}
    {v : Term signature} (hv : Ξ.rayRef a.1 a.2 = some v) (hp : PlainTerm v) :
    ∃ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Ξ) (siteColours L))
      (q : Fin (freeCount d)), portRef d q = a ∧
        d = classOf H ⟨a.1, RawConstellation.isSome_of_rayRef hv⟩ ∧
        (frozenContraction hMGU L Ξ).rayRef d.val.val.natCode q.val =
          some (Term.subst (theta hMGU H a.1) v) := by
  obtain ⟨d, q, hq, hd, hy⟩ := contracted_ray_of_free hMGU H hv fun _ _ _ hdual =>
    not_dual_plain_left hp hdual
  refine ⟨d, q, hq, hd, (freeze_rayRef hy).trans (congrArg some (freezeRay_of_not ?_))⟩
  exact PlainTerm.not_hasSelectedColour (hp.subst_closed _ (theta_plain hMGU H a.1))

end Carried

/-! ## Any number of cuts -/

section Trees

theorem located_left {L : StableSite → Prop} {X Y : RawConstellation signature}
    (h : Located L (X.disjointUnion Y)) : Located L X := fun k p x hx =>
  h (2 * k) p x (by rw [rayRef_union_even]; exact hx)

theorem located_right {L : StableSite → Prop} {X Y : RawConstellation signature}
    (h : Located L (X.disjointUnion Y)) : Located L Y := fun k p x hx =>
  h (2 * k + 1) p x (by rw [rayRef_union_odd]; exact hx)

/-- **Cut trees**: constellations cut two at a time, each cut at an interface. -/
inductive CutTree where
  /-- A constellation. -/
  | leaf (Φ : RawConstellation signature) : CutTree
  /-- A cut, at the sites of an interface. -/
  | cut (L : StableSite → Prop) (s t : CutTree) : CutTree

namespace CutTree

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The frozen cuts of a cut tree**, in its order: each side first, then their cut. -/
noncomputable def eval : CutTree → RawConstellation signature
  | leaf Φ => Φ
  | cut L s t => frozenCut hMGU L (eval s) (eval t)

/-- **Its constellations, side by side.** -/
def flat : CutTree → RawConstellation signature
  | leaf Φ => Φ
  | cut _ s t => s.flat.disjointUnion t.flat

/-- **Its interfaces, together.** -/
def sites : CutTree → StableSite → Prop
  | leaf _ => fun _ => False
  | cut L s t => siteOr (siteOr s.sites t.sites) L

/-- **Admissible cut trees**: at each cut, neither side has a ray at an interface cut on the other
side. -/
def Admissible : CutTree → Prop
  | leaf _ => True
  | cut _ s t => s.Admissible ∧ t.Admissible ∧ s.flat.NoSelectedRay (siteColours t.sites) ∧
      t.flat.NoSelectedRay (siteColours s.sites)

/-- **Coherence, against the simultaneous frozen contraction**: the constellations of an admissible
cut tree, side by side, being located and a solvable forest for the colours of its interfaces
together, its frozen cuts are the simultaneous frozen contraction, up to the choice of
presentation. -/
theorem eval_equivalent {L : StableSite → Prop} : ∀ (t : CutTree) {N : Nat}, t.Admissible →
    Located L t.flat → SolvableForest t.flat (siteColours t.sites) N →
    (t.eval hMGU).PresentationEquivalent (frozenContraction hMGU t.sites t.flat)
  | leaf Φ, _, _, _, _ => by
      obtain ⟨e⟩ := (frozenContraction_equivalent_self_iff hMGU (L := fun _ => False) (Y := Φ)).mpr
        (fun _ => not_hasSelectedColour_noSite)
      exact ⟨e.symm⟩
  | cut L₀ s t, N, hA, hR, H => by
      obtain ⟨hs, ht, hst, hts⟩ := hA
      -- the two sides, each contracted at its own interfaces
      have Hst : SolvableForest (s.flat.disjointUnion t.flat)
          (siteColours (siteOr s.sites t.sites)) N := SolvableForest.mono siteColours_le_left H
      obtain ⟨Mt, Ht⟩ := SolvableForest.right Hst
      obtain ⟨es⟩ := eval_equivalent s hs (located_left hR)
        (SolvableForest.mono siteColours_le_left (SolvableForest.left Hst))
      obtain ⟨et⟩ := eval_equivalent t ht (located_right hR)
        (SolvableForest.mono siteColours_le_right Ht)
      -- and at both sides' interfaces, as neither side has a ray at the other's
      obtain ⟨es'⟩ := frozenContraction_siteOr_right hMGU (K := s.sites) hst
      obtain ⟨et'⟩ := frozenContraction_siteOr_left hMGU (K' := t.sites) hts
      -- so the union of the two sides, contracted at both sides' interfaces
      have hno : s.flat.NoLinkAcross t.flat (siteColours (siteOr s.sites t.sites)) := fun r r' =>
        ⟨fun hd => hts r' (siteColours_closed (located_left hR _ _ _ r.rayRef_eq)
            (located_right hR _ _ _ r'.rayRef_eq) (Dual.mono (siteColours_le _) hd)
            ((hasSelectedColour_siteOr.mp hd.1).resolve_right (hst r))),
          fun hd => hst r (siteColours_closed (located_right hR _ _ _ r'.rayRef_eq)
            (located_left hR _ _ _ r.rayRef_eq) (Dual.mono (siteColours_le _) hd)
            ((hasSelectedColour_siteOr.mp hd.1).resolve_left (hts r')))⟩
      obtain ⟨eu⟩ := frozenContraction_disjointUnion hMGU hno
      obtain ⟨ec⟩ := frozenContraction_equivalent hMGU (L := L₀)
        ⟨((es.trans es'.symm).disjointUnion (et.trans et'.symm)).trans eu.symm⟩
      obtain ⟨ej⟩ := frozenContraction_stages hMGU hR H
      exact ⟨ec.trans ej⟩

/-- **Coherence on one-class trees**: the same when the constellations, beside some `u`, are a
one-class tree for `selectStable`. -/
theorem eval_equivalent_of_tree {L : StableSite → Prop} {t : CutTree}
    {u : RawConstellation signature} (hA : t.Admissible) (hR : Located L t.flat)
    (hone : (t.flat.disjointUnion u).AtMostOnePartner selectStable)
    (hacyc : DependencyAcyclic (t.flat.disjointUnion u) selectStable)
    (hconn : ∀ o o' : (t.flat.disjointUnion u).Occurrence,
      (t.flat.disjointUnion u).LinkReach selectStable o.val o'.val)
    (hsc : (t.flat.disjointUnion u).SingleClass selectStable) :
    (t.eval hMGU).PresentationEquivalent (frozenContraction hMGU t.sites t.flat) := by
  obtain ⟨N, H⟩ := exists_joined_forest_of_tree (K := t.sites) hone hacyc hconn hsc
  exact eval_equivalent hMGU t hA hR H

/-- **Any two admissible orders of the cuts are equivalent**: two admissible cut trees on the same
constellations, up to the choice of presentation, with the same interfaces together. -/
theorem coherence {L : StableSite → Prop} {s t : CutTree} {N : Nat} (hs : s.Admissible)
    (ht : t.Admissible) (hflat : s.flat.PresentationEquivalent t.flat)
    (hsites : ∀ ℓ, s.sites ℓ ↔ t.sites ℓ) (hR : Located L s.flat)
    (H : SolvableForest s.flat (siteColours s.sites) N) :
    (s.eval hMGU).PresentationEquivalent (t.eval hMGU) := by
  have hst : s.sites = t.sites := funext fun ℓ => propext (hsites ℓ)
  obtain ⟨M, H'⟩ := SolvableForest.of_equivalent hflat H
  obtain ⟨e⟩ := hflat
  obtain ⟨es⟩ := eval_equivalent hMGU s hs hR H
  obtain ⟨et⟩ := eval_equivalent hMGU t ht (Located.of_presentationEquiv e hR) (hst ▸ H')
  obtain ⟨ef⟩ := frozenContraction_equivalent hMGU (L := s.sites) ⟨e⟩
  rw [← hst] at et
  exact ⟨(es.trans ef).trans et.symm⟩

end CutTree

end Trees

/-! ## An instance: two cuts, and a frozen ray that the second cut instantiates -/

section Example

variable {ℓ₀ ℓ ℓ' : StableSite}

/-- `[+ℓ₀(X)]`. -/
abbrev exΦ (ℓ₀ : StableSite) : RawConstellation signature := oneRay true ℓ₀ X

/-- `[−ℓ₀(X), +ℓ(X), +ℓ'(X)]`. -/
abbrev exΨ (ℓ₀ ℓ ℓ' : StableSite) : RawConstellation signature :=
  RawConstellation.ofList [listStar [siteRay false ℓ₀ X, siteRay true ℓ X, siteRay true ℓ' X]]

/-- `[−ℓ'(l)]`, `l` a constant. -/
abbrev exΩ (ℓ' : StableSite) : RawConstellation signature := oneRay false ℓ' (branchTerm .left)

/-- The three, side by side. -/
abbrev exR (ℓ₀ ℓ ℓ' : StableSite) : RawConstellation signature :=
  ((exΦ ℓ₀).disjointUnion (exΨ ℓ₀ ℓ ℓ')).disjointUnion (exΩ ℓ')

/-- The interface of the first cut. -/
abbrev exA (ℓ₀ ℓ : StableSite) : StableSite → Prop := fun m => m = ℓ₀ ∨ m = ℓ

/-- The interface of the second cut. -/
abbrev exB (ℓ' : StableSite) : StableSite → Prop := fun m => m = ℓ'

theorem exR_rays {k p : Nat} {x : Term signature} (h : (exR ℓ₀ ℓ ℓ').rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = siteRay true ℓ₀ X) ∨ (k = 2 ∧ p = 0 ∧ x = siteRay false ℓ₀ X) ∨
      (k = 2 ∧ p = 1 ∧ x = siteRay true ℓ X) ∨ (k = 2 ∧ p = 2 ∧ x = siteRay true ℓ' X) ∨
      (k = 1 ∧ p = 0 ∧ x = siteRay false ℓ' (branchTerm .left)) := by
  rcases Nat.mod_two_eq_zero_or_one k with e | e
  · rw [rayRef_union_of_even e] at h
    rcases Nat.mod_two_eq_zero_or_one (k / 2) with e' | e'
    · rw [rayRef_union_of_even e'] at h
      obtain ⟨h0, rfl, rfl⟩ := oneRay_rayRef h
      exact .inl ⟨by omega, rfl, rfl⟩
    · rw [rayRef_union_of_odd e', rayRef_ofList_listStar] at h
      split at h
      · rename_i h0
        have hk : k = 2 := by omega
        rcases p with _ | _ | _ | p
        · exact .inr (.inl ⟨hk, rfl, (Option.some.inj h).symm⟩)
        · exact .inr (.inr (.inl ⟨hk, rfl, (Option.some.inj h).symm⟩))
        · exact .inr (.inr (.inr (.inl ⟨hk, rfl, (Option.some.inj h).symm⟩)))
        · simp at h
      · cases h
  · rw [rayRef_union_of_odd e] at h
    obtain ⟨h0, rfl, rfl⟩ := oneRay_rayRef h
    exact .inr (.inr (.inr (.inr ⟨by omega, rfl, rfl⟩)))

/-- **The two links.** -/
theorem exR_links (h₁ : ℓ₀ ≠ ℓ) (h₂ : ℓ₀ ≠ ℓ') (h₃ : ℓ ≠ ℓ') {a b : Nat × Nat}
    {x y : Term signature} (ha : (exR ℓ₀ ℓ ℓ').rayRef a.1 a.2 = some x)
    (hb : (exR ℓ₀ ℓ ℓ').rayRef b.1 b.2 = some y) (hd : Dual selectStable x y) :
    (a = (0, 0) ∧ b = (2, 0)) ∨ (a = (2, 0) ∧ b = (0, 0)) ∨ (a = (2, 2) ∧ b = (1, 0)) ∨
      (a = (1, 0) ∧ b = (2, 2)) := by
  obtain ⟨i, p⟩ := a
  obtain ⟨j, q⟩ := b
  have hc : PlainTerm (branchTerm .left) := plainTerm_branchTerm _
  rcases exR_rays ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;>
    rcases exR_rays hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ <;>
    obtain ⟨hs, hℓ, -⟩ := (dual_siteRay_iff (by first | exact plainTerm_X | exact hc)
      (by first | exact plainTerm_X | exact hc)).mp hd <;>
    first
    | exact absurd hs (by decide)
    | exact absurd hℓ h₁
    | exact absurd hℓ h₂
    | exact absurd hℓ h₃
    | exact absurd hℓ.symm h₁
    | exact absurd hℓ.symm h₂
    | exact absurd hℓ.symm h₃
    | simp

theorem exR_rayRef :
    (exR ℓ₀ ℓ ℓ').rayRef 0 0 = some (siteRay true ℓ₀ X) ∧
      (exR ℓ₀ ℓ ℓ').rayRef 2 0 = some (siteRay false ℓ₀ X) ∧
      (exR ℓ₀ ℓ ℓ').rayRef 2 1 = some (siteRay true ℓ X) ∧
      (exR ℓ₀ ℓ ℓ').rayRef 2 2 = some (siteRay true ℓ' X) ∧
      (exR ℓ₀ ℓ ℓ').rayRef 1 0 = some (siteRay false ℓ' (branchTerm .left)) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The three stars are a solvable forest**, a tree of two links. -/
theorem exR_forest (h₁ : ℓ₀ ≠ ℓ) (h₂ : ℓ₀ ≠ ℓ') (h₃ : ℓ ≠ ℓ') {S : Bool → Nat → Prop}
    (hS : ∀ p f, S p f → selectStable p f) : SolvableForest (exR ℓ₀ ℓ ℓ') S 3 := by
  have links : ∀ {a b : Nat × Nat}, (exR ℓ₀ ℓ ℓ').LinkedRefs S a b →
      (a = (0, 0) ∧ b = (2, 0)) ∨ (a = (2, 0) ∧ b = (0, 0)) ∨ (a = (2, 2) ∧ b = (1, 0)) ∨
        (a = (1, 0) ∧ b = (2, 2)) := fun ⟨_, _, ha, hb, hd⟩ =>
    exR_links h₁ h₂ h₃ ha hb (Dual.mono hS hd)
  have hone : (exR ℓ₀ ℓ ℓ').AtMostOnePartner S := by
    rw [RawConstellation.atMostOnePartner_iff_linked]
    intro a b c hb hc
    rcases links hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases links hc with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all
  refine ⟨fun i hi => ?_, hone, ?_, fun _ _ => branchTerm .left, LinksSolved.of_refs
    (κ := fun _ _ => branchTerm .left) fun a b x y ha hb hd => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one i with e | e
    · rw [isSome_union_of_even e] at hi
      rcases Nat.mod_two_eq_zero_or_one (i / 2) with e' | e'
      · rw [isSome_union_of_even e'] at hi
        have := RawConstellation.ofList_isSome_iff.mp hi
        simp at this
        omega
      · rw [isSome_union_of_odd e'] at hi
        have := RawConstellation.ofList_isSome_iff.mp hi
        simp at this
        omega
    · rw [isSome_union_of_odd e] at hi
      have := RawConstellation.ofList_isSome_iff.mp hi
      simp at this
      omega
  · refine DependencyAcyclic.of_rank hone (fun k => if k = 2 then 0 else 1) ?_ ?_
    · intro i p j q hl
      rcases links hl with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        · simp only [Prod.mk.injEq] at h h'
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨rfl, rfl⟩ := h'
          simp
    · intro i p q j p' k q' hl hl' hj hk
      rcases links hl with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        rcases links hl' with ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩ <;>
        · simp only [Prod.mk.injEq] at h h' g g'
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨rfl, rfl⟩ := h'
          obtain ⟨g₁, rfl⟩ := g
          obtain ⟨rfl, rfl⟩ := g'
          first
          | rfl
          | exact absurd g₁ (by decide)
          | simp at hj hk
  · have hc : PlainTerm (branchTerm .left) := plainTerm_branchTerm _
    have hX : Term.subst (fun _ => branchTerm .left) X = branchTerm .left := rfl
    have hcc : Term.subst (fun _ => branchTerm .left) (branchTerm .left) = branchTerm .left :=
      subst_branchTerm _ _
    obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := exR_rayRef (ℓ₀ := ℓ₀) (ℓ := ℓ) (ℓ' := ℓ')
    rcases exR_links h₁ h₂ h₃ ha hb (Dual.mono hS hd) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩
    · cases r₁.symm.trans ha
      cases r₂.symm.trans hb
      rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ plainTerm_X]
    · cases r₂.symm.trans ha
      cases r₁.symm.trans hb
      rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ plainTerm_X]
    · cases r₄.symm.trans ha
      cases r₅.symm.trans hb
      rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ hc, hX, hcc]
    · cases r₅.symm.trans ha
      cases r₄.symm.trans hb
      rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ hc, hX, hcc]

theorem exR_located : Located (fun _ => True) (exR ℓ₀ ℓ ℓ') := by
  intro k p x hx
  have hc : PlainTerm (branchTerm .left) := plainTerm_branchTerm _
  rcases exR_rays hx with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact .inl ⟨_, _, _, trivial, plainTerm_X, rfl⟩
  · exact .inl ⟨_, _, _, trivial, plainTerm_X, rfl⟩
  · exact .inl ⟨_, _, _, trivial, plainTerm_X, rfl⟩
  · exact .inl ⟨_, _, _, trivial, plainTerm_X, rfl⟩
  · exact .inl ⟨_, _, _, trivial, hc, rfl⟩

theorem noSelectedRay_oneRay {K : StableSite → Prop} {b : Bool} {m : StableSite}
    {t : Term signature} (ht : PlainTerm t) (hm : ¬ K m) :
    (oneRay b m t).NoSelectedRay (siteColours K) := by
  intro j s hs
  obtain ⟨-, -, he⟩ := oneRay_rayRef s.rayRef_eq
  rw [he] at hs
  exact hm ((hasSelectedColour_siteRay ht).mp hs)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The instance satisfies C7b's hypotheses.** -/
theorem ex_two_cuts (h₁ : ℓ₀ ≠ ℓ) (h₂ : ℓ₀ ≠ ℓ') (h₃ : ℓ ≠ ℓ') :
    (frozenCut hMGU (exB ℓ') (frozenCut hMGU (exA ℓ₀ ℓ) (exΦ ℓ₀) (exΨ ℓ₀ ℓ ℓ'))
        (exΩ ℓ')).PresentationEquivalent
        (frozenContraction hMGU (siteOr (exA ℓ₀ ℓ) (exB ℓ')) (exR ℓ₀ ℓ ℓ')) ∧
      (frozenCut hMGU (exA ℓ₀ ℓ) (exΦ ℓ₀)
        (frozenCut hMGU (exB ℓ') (exΨ ℓ₀ ℓ ℓ') (exΩ ℓ'))).PresentationEquivalent
        (frozenContraction hMGU (siteOr (exA ℓ₀ ℓ) (exB ℓ')) (exR ℓ₀ ℓ ℓ')) ∧
      (frozenCut hMGU (exB ℓ') (frozenCut hMGU (exA ℓ₀ ℓ) (exΦ ℓ₀) (exΨ ℓ₀ ℓ ℓ'))
        (exΩ ℓ')).PresentationEquivalent
        (frozenCut hMGU (exA ℓ₀ ℓ) (exΦ ℓ₀)
          (frozenCut hMGU (exB ℓ') (exΨ ℓ₀ ℓ ℓ') (exΩ ℓ'))) := by
  have hΦ : (exΦ ℓ₀).NoSelectedRay (siteColours (exB ℓ')) :=
    noSelectedRay_oneRay (K := exB ℓ') plainTerm_X h₂
  have hΩ : (exΩ ℓ').NoSelectedRay (siteColours (exA ℓ₀ ℓ)) :=
    noSelectedRay_oneRay (plainTerm_branchTerm _) fun h => h.elim (fun h => h₂ h.symm) fun h =>
      h₃ h.symm
  exact two_cuts_of_forest hMGU exR_located hΦ hΩ (exR_forest h₁ h₂ h₃ (siteColours_le _))

/-- **The first cut has the frozen ray `ℓ(X)`**, with a variable. -/
theorem ex_frozen_ray (h₁ : ℓ₀ ≠ ℓ) (h₂ : ℓ₀ ≠ ℓ') (h₃ : ℓ ≠ ℓ') :
    ∃ k p z, (frozenCut hMGU (exA ℓ₀ ℓ) (exΦ ℓ₀) (exΨ ℓ₀ ℓ ℓ')).rayRef k p =
      some (Term.underlying (siteRay true ℓ (.var z))) := by
  have H : SolvableForest ((exΦ ℓ₀).disjointUnion (exΨ ℓ₀ ℓ ℓ')) (siteColours (exA ℓ₀ ℓ)) 3 :=
    SolvableForest.left (exR_forest h₁ h₂ h₃ (siteColours_le _))
  have hx : ((exΦ ℓ₀).disjointUnion (exΨ ℓ₀ ℓ ℓ')).rayRef 1 1 = some (siteRay true ℓ X) := rfl
  obtain ⟨d, q, -, -, hψ⟩ := contracted_ray_of_free hMGU H (a := (1, 1)) hx fun b z hz hd => by
    have hb : (exR ℓ₀ ℓ ℓ').rayRef (2 * b.1) b.2 = some z := by
      rw [rayRef_union_even]
      exact hz
    rcases exR_links h₁ h₂ h₃ (a := (2, 1)) (b := (2 * b.1, b.2)) rfl hb
      (Dual.mono (siteColours_le _) hd) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp at h
  -- the principal substitution does not instantiate the variable
  have hsol : ((exΦ ℓ₀).disjointUnion (exΨ ℓ₀ ℓ ℓ')).LinksSolvedBySubstitutions
      (siteColours (exA ℓ₀ ℓ)) (fun _ => Term.var) := LinksSolved.of_refs
      (κ := fun _ => Term.var) fun a b x y ha hb hd => by
    have ha' : (exR ℓ₀ ℓ ℓ').rayRef (2 * a.1) a.2 = some x := by rw [rayRef_union_even]; exact ha
    have hb' : (exR ℓ₀ ℓ ℓ').rayRef (2 * b.1) b.2 = some y := by rw [rayRef_union_even]; exact hb
    obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := exR_rayRef (ℓ₀ := ℓ₀) (ℓ := ℓ) (ℓ' := ℓ')
    rcases exR_links h₁ h₂ h₃ (a := (2 * a.1, a.2)) (b := (2 * b.1, b.2)) ha' hb'
      (Dual.mono (siteColours_le _) hd) with ⟨h, g⟩ | ⟨h, g⟩ | ⟨h, g⟩ | ⟨h, g⟩
    · simp only [Prod.mk.injEq] at h g
      rw [h.1, h.2] at ha'
      rw [g.1, g.2] at hb'
      cases r₁.symm.trans ha'
      cases r₂.symm.trans hb'
      rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ plainTerm_X]
    · simp only [Prod.mk.injEq] at h g
      rw [h.1, h.2] at ha'
      rw [g.1, g.2] at hb'
      cases r₂.symm.trans ha'
      cases r₁.symm.trans hb'
      rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ plainTerm_X]
    · simp only [Prod.mk.injEq] at g
      omega
    · simp only [Prod.mk.injEq] at h
      omega
  obtain ⟨τ, hτ⟩ := theta_factor hMGU H hsol ⟨1, RawConstellation.isSome_of_rayRef hx⟩
  have hv := hτ ⟨1, RawConstellation.isSome_of_rayRef hx⟩ rfl 0
  obtain ⟨z, hz⟩ : ∃ z, theta hMGU H 1 0 = .var z := by
    cases ht : theta hMGU H 1 0 with
    | var z => exact ⟨z, rfl⟩
    | app f args =>
        have : Term.subst τ (theta hMGU H 1 0) = .var 0 := hv
        rw [ht] at this
        cases this
  refine ⟨d.val.val.natCode, q.val, z, ?_⟩
  show ((contracted hMGU _ _).mapRays (freezeRay (exA ℓ₀ ℓ))).rayRef _ _ = _
  rw [rayRef_mapRays, hψ]
  have hs : Term.subst (theta hMGU H (1, 1).1) (siteRay true ℓ X) = siteRay true ℓ (.var z) := by
    show siteRay true ℓ (theta hMGU H 1 0) = _
    rw [hz]
  rw [hs]
  exact congrArg some
    (freezeRay_of_sel ((hasSelectedColour_siteRay (PlainTerm.var z)).mpr (.inr rfl)))

/-- **Links at a site of the selection.** -/
theorem dual_site {K : StableSite → Prop} {b : Bool} {m : StableSite} {t t' : Term signature}
    (hm : K m) (ht : PlainTerm t) (ht' : PlainTerm t') (hu : Unifiable t t') :
    Dual (siteColours K) (siteRay b m t) (siteRay (!b) m t') :=
  ⟨(hasSelectedColour_siteRay ht).mpr hm, (hasSelectedColour_siteRay ht').mpr hm,
    ((dual_siteRay_iff ht ht').mpr ⟨by simp, rfl, hu⟩).2.2⟩

/-- **The second cut instantiates it**: its result has the closed ray `ℓ(l)`, and no other. -/
theorem ex_instantiated (h₁ : ℓ₀ ≠ ℓ) (h₂ : ℓ₀ ≠ ℓ') (h₃ : ℓ ≠ ℓ') :
    (∀ k p y, (frozenCut hMGU (exB ℓ') (frozenCut hMGU (exA ℓ₀ ℓ) (exΦ ℓ₀) (exΨ ℓ₀ ℓ ℓ'))
        (exΩ ℓ')).rayRef k p = some y →
        y = Term.underlying (siteRay true ℓ (branchTerm .left))) ∧
      ∃ k p, (frozenCut hMGU (exB ℓ') (frozenCut hMGU (exA ℓ₀ ℓ) (exΦ ℓ₀) (exΨ ℓ₀ ℓ ℓ'))
        (exΩ ℓ')).rayRef k p = some (Term.underlying (siteRay true ℓ (branchTerm .left))) := by
  let K : StableSite → Prop := siteOr (exA ℓ₀ ℓ) (exB ℓ')
  have H : SolvableForest (exR ℓ₀ ℓ ℓ') (siteColours K) 3 := exR_forest h₁ h₂ h₃ (siteColours_le _)
  have hc : PlainTerm (branchTerm .left) := plainTerm_branchTerm _
  have hXc : Unifiable X (branchTerm .left) := unifiable_X _
  obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := exR_rayRef (ℓ₀ := ℓ₀) (ℓ := ℓ) (ℓ' := ℓ')
  have hd₁ : Dual (siteColours K) (siteRay true ℓ₀ X) (siteRay false ℓ₀ X) :=
    dual_site (b := true) (.inl (.inl rfl)) plainTerm_X plainTerm_X (unifiable_X _)
  have hd₂ : Dual (siteColours K) (siteRay true ℓ' X) (siteRay false ℓ' (branchTerm .left)) :=
    dual_site (b := true) (.inr rfl) plainTerm_X hc hXc
  -- the principal substitution of the middle star sends the variable to `l`
  have hθ : theta hMGU H 2 0 = branchTerm .left := by
    have he := theta_solves hMGU H (a := (2, 2)) (b := (1, 0)) r₄ r₅ hd₂
    rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ hc,
      subst_branchTerm] at he
    injection he with _ hargs
    exact congrFun hargs ⟨0, arity_site ℓ'⟩
  have hfree : ∀ (b : Nat × Nat) (z : Term signature), (exR ℓ₀ ℓ ℓ').rayRef b.1 b.2 = some z →
      ¬ Dual (siteColours K) (siteRay true ℓ X) z := fun b z hz hd => by
    rcases exR_links h₁ h₂ h₃ (a := (2, 1)) r₃ hz (Dual.mono (siteColours_le _) hd) with
      ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp at h
  have hinst : freezeRay K (Term.subst (theta hMGU H 2) (siteRay true ℓ X)) =
      Term.underlying (siteRay true ℓ (branchTerm .left)) := by
    have hs : Term.subst (theta hMGU H 2) (siteRay true ℓ X) =
        siteRay true ℓ (branchTerm .left) := by
      show siteRay true ℓ (theta hMGU H 2 0) = _
      rw [hθ]
    rw [hs]
    exact freezeRay_of_sel ((hasSelectedColour_siteRay hc).mpr (.inl (.inr rfl)))
  -- the rays of the simultaneous frozen contraction
  have hall : ∀ k p y, (frozenContraction hMGU K (exR ℓ₀ ℓ ℓ')).rayRef k p = some y →
      y = Term.underlying (siteRay true ℓ (branchTerm .left)) := by
    intro k p y hy
    have hy' : ((contracted hMGU (exR ℓ₀ ℓ ℓ') (siteColours K)).mapRays (freezeRay K)).rayRef k p =
      some y := hy
    rw [rayRef_mapRays] at hy'
    obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.mp hy'
    obtain ⟨d, q, x, -, -, hx, rfl, hno⟩ := contracted_ray_origin hMGU H hy₀
    rcases exR_rays hx with ⟨h, -, rfl⟩ | ⟨h, -, rfl⟩ | ⟨h, -, rfl⟩ | ⟨h, -, rfl⟩ | ⟨h, -, rfl⟩
    · exact absurd hd₁ (hno (2, 0) _ r₂)
    · exact absurd hd₁.symm (hno (0, 0) _ r₁)
    · rw [h]
      exact hinst
    · exact absurd hd₂ (hno (1, 0) _ r₅)
    · exact absurd hd₂.symm (hno (2, 2) _ r₄)
  have hex : ∃ k p, (frozenContraction hMGU K (exR ℓ₀ ℓ ℓ')).rayRef k p =
      some (Term.underlying (siteRay true ℓ (branchTerm .left))) := by
    obtain ⟨d, q, -, -, hψ⟩ := contracted_ray_of_free hMGU H (a := (2, 1)) r₃ hfree
    refine ⟨d.val.val.natCode, q.val, ?_⟩
    show ((contracted hMGU _ _).mapRays (freezeRay K)).rayRef _ _ = _
    rw [rayRef_mapRays, hψ]
    exact congrArg some hinst
  -- carried back along the equivalence
  have hren : ∀ ρ : Nat → Nat, Term.rename ρ (Term.underlying (siteRay true ℓ (branchTerm .left))) =
      Term.underlying (siteRay true ℓ (branchTerm .left)) := fun ρ =>
    congrArg (Term.app (.plain ℓ.colour)) (funext fun _ =>
      congrArg (Term.app (.plain 2)) (funext fun j => Fin.elim0 j))
  obtain ⟨⟨e⟩, -, -⟩ := ex_two_cuts hMGU h₁ h₂ h₃
  constructor
  · intro k p y hy
    obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hy
    have h := hall _ _ _ (e.ray r).rayRef_eq
    rw [e.ray_value] at h
    have h' := congrArg (Term.rename (e.star r.occurrence).permutation.backward) h
    rwa [Term.rename_backward_forward, hren] at h'
  · obtain ⟨k, p, hy⟩ := hex
    obtain ⟨r, -, hr⟩ := RawConstellation.exists_ray_of_rayRef hy
    refine ⟨_, _, (e.symm.ray r).rayRef_eq.trans ?_⟩
    rw [e.symm.ray_value, hr, hren]

end Example

/-! ## No link across is not enough to keep a constellation as it is -/

section Needed

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- The empty constellation has no ray. -/
theorem noSelectedRay_empty {B : Bool → Nat → Prop} :
    (emptyConstellation signature).NoSelectedRay B := fun s => by
  have := s.found
  simp [emptyConstellation] at this

/-- **The hypothesis on `Ω` in `frozenCut_left` is needed**, and no link across is not enough: for
`Φ = Ψ = ∅` and `Ω = [+ℓ(X)]`, with `ℓ` in `L_A` and not in `L_B`, the configuration is located and
a solvable forest, with no link across (none at all), but cutting `A` first and then `B` keeps
`Ω`'s ray live, while the simultaneous frozen contraction freezes it. -/
theorem left_needs_noSelectedRay {ℓ : StableSite} {LA LB : StableSite → Prop} (hA : LA ℓ)
    (hB : ¬ LB ℓ) :
    let O := emptyConstellation signature
    let Ω := oneRay true ℓ X
    Located (fun _ => True) ((O.disjointUnion O).disjointUnion Ω) ∧
      (O.disjointUnion O).NoLinkAcross Ω (siteColours LA) ∧
      (∃ N, SolvableForest ((O.disjointUnion O).disjointUnion Ω) (siteColours (siteOr LA LB)) N) ∧
      ¬ (frozenCut hMGU LB (frozenCut hMGU LA O O) Ω).PresentationEquivalent
        (frozenContraction hMGU (siteOr LA LB) ((O.disjointUnion O).disjointUnion Ω)) := by
  intro O Ω
  have hO : ∀ B, (O.disjointUnion O).NoSelectedRay B := fun B =>
    RawConstellation.NoSelectedRay.disjointUnion noSelectedRay_empty noSelectedRay_empty
  have hrays : ∀ {k p : Nat} {x : Term signature},
      ((O.disjointUnion O).disjointUnion Ω).rayRef k p = some x → x = siteRay true ℓ X := by
    intro k p x hx
    rcases Nat.mod_two_eq_zero_or_one k with e | e
    · rw [rayRef_union_of_even e] at hx
      rcases Nat.mod_two_eq_zero_or_one (k / 2) with e' | e'
      · rw [rayRef_union_of_even e'] at hx
        simp [RawConstellation.rayRef, O, emptyConstellation] at hx
      · rw [rayRef_union_of_odd e'] at hx
        simp [RawConstellation.rayRef, O, emptyConstellation] at hx
    · rw [rayRef_union_of_odd e] at hx
      exact (oneRay_rayRef hx).2.2
  refine ⟨fun k p x hx => .inl ⟨true, ℓ, X, trivial, plainTerm_X, hrays hx⟩,
    fun r _ => ⟨fun hd => hO _ r hd.1, fun hd => hO _ r hd.2.1⟩, ⟨2, ?_⟩, fun h => ?_⟩
  · refine SolvableForest.of_noLink (fun i hi => ?_) fun r s hd => ?_
    · rcases Nat.mod_two_eq_zero_or_one i with e | e
      · rw [isSome_union_of_even e] at hi
        rcases Nat.mod_two_eq_zero_or_one (i / 2) with e' | e'
        · rw [isSome_union_of_even e'] at hi
          simp [O, emptyConstellation] at hi
        · rw [isSome_union_of_odd e'] at hi
          simp [O, emptyConstellation] at hi
      · rw [isSome_union_of_odd e] at hi
        have := RawConstellation.ofList_isSome_iff.mp hi
        simp at this
        omega
    · rw [hrays r.rayRef_eq, hrays s.rayRef_eq] at hd
      exact absurd ((dual_siteRay_iff plainTerm_X plainTerm_X).mp
        (Dual.mono (siteColours_le _) hd)).1 (by decide)
  · -- the first side keeps the ray of `Ω`
    have hZ : ∀ B, (frozenCut hMGU LA O O).NoSelectedRay B := fun B =>
      noSelectedRay_freeze_of (noSelectedRay_contracted hMGU (hO B))
    obtain ⟨e₁⟩ := (frozenContraction_equivalent_self_iff hMGU (L := LB)
      (Y := (frozenCut hMGU LA O O).disjointUnion Ω)).mpr
        (RawConstellation.NoSelectedRay.disjointUnion (hZ _) (noSelectedRay_oneRay plainTerm_X hB))
    obtain ⟨e₂⟩ := h
    have hno : ((frozenCut hMGU LA O O).disjointUnion Ω).NoSelectedRay
        (siteColours (siteOr LA LB)) :=
      noSelectedRay_of_equivalent ⟨(e₁.symm.trans e₂).symm⟩ (noSelectedRay_freeze _ _)
    refine NoSelectedRay.rayRef hno (k := 1) (p := 0) (x := siteRay true ℓ X) rfl
      ((hasSelectedColour_siteRay plainTerm_X).mpr (.inl hA))

end Needed

end TranscendentalSyntax.MLL.LocalisedStellar.FrozenCutCoherence
