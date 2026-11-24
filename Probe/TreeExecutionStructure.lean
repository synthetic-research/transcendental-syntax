import Experiments.LocalisedStellar.Core
import Probe.TreeExecutionContracted

/-!
# Probe (#58, C3, track C), task C1: the structure of `Ex_{B₁}(R)` on solvable forests

Research probe, never merged. `R` is a raw constellation and `B` a selection, with the tree
hypotheses `SolvableForest R B N`: bounded support, at most one partner per ray, `D[R; B]`
acyclic, and one substitution per star solving every link for `B`. Under `hMGU`:

- **One star per component** (`execution_one_star_per_component`, and for the explicit
  presentation `Ψ = contracted hMGU R B`, `contracted_one_star_per_component`): the occurrences of
  `Ex_B(R)` correspond to the components of `R` for `B`, singleton components included.
- **The star of a component** (`contracted_star_rays`): the star of `Ψ` at a component has one
  ray for each ray of the component with no partner for `B`, each once, and that ray is the
  component's ray under the class's principal solution at its star (`vertexSubst`), which solves
  the component's links (`vertexSubst_solves`) and through which every solution of them factors
  (`exists_factor`). `Ψ` is a presentation of `Ex_B(R)` (`execution_presentationEquivalent`).
- **Free rays embed injectively** (`portRef_inj`): two rays of `Ψ` come from one ray of `R` only
  when they are one ray of `Ψ`.
- **A closed component gives one empty star** (`contracted_closed_component`,
  `execution_closed_component`): a component all of whose rays have partners gives a star of `Ψ`,
  and an occurrence of `Ex_B(R)`, with no ray; a constellation whose only star is empty has exactly
  one class (`singleClass_of_single_emptyStar`), the empty constellation none
  (`not_singleClass_emptyConstellation`); an empty star is a class by itself in any constellation
  (`emptyStar_class`), so next to a star that lies in some class it breaks `SingleClass`
  (`not_singleClass_of_emptyStar`). Next to a star in no class (an unsolvable component), it does
  not.
- **Leftover rays of `B` have no partner** (`leftover_noPartner`, `execution_leftover_noPartner`):
  in the model's located setting, with `B = siteColours L₁` and `u` without rays of `B`, a ray of
  `Ψ ⊎ u`, or of `Ex_B(R) ⊎ u`, with a colour of `B` has no partner for `selectStable`. This needs
  no tree hypothesis: a free ray of a class has no partner in `R`.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.TreeExecution

open SourceStellar

/-! ## One star per component -/

section Components

variable {σ : Signature} {R : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}
  (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) (H : SolvableForest R B N)

include H in
/-- **C1: `Ex_B(R)` has exactly one star per component for `B`**, singleton components included:
a map from the stars of `R` onto the occurrences of `Ex_B(R)` that identifies exactly the stars
that reach each other. -/
theorem execution_one_star_per_component :
    ∃ f : R.Occurrence → (rayInjectiveExecutionRaw hMGU R B).Occurrence,
      (∀ o' : (rayInjectiveExecutionRaw hMGU R B).Occurrence, ∃ o, f o = o') ∧
        ∀ o o' : R.Occurrence, f o = f o' ↔ R.LinkReach B o.val o'.val := by
  let e := rayInjectiveExecutionRaw_occurrences hMGU (Φ := R) (A := B)
  refine ⟨fun o => e.backward (classOf H o), fun o' => ?_, fun o o' => ?_⟩
  · obtain ⟨o, ho⟩ := exists_eq_classOf H (e.forward o')
    refine ⟨o, ?_⟩
    show e.backward (classOf H o) = o'
    rw [← ho, e.leftInv]
  · rw [← classOf_eq_iff H o o']
    show e.backward (classOf H o) = e.backward (classOf H o') ↔ _
    constructor
    · intro h
      have := congrArg e.forward h
      rwa [e.rightInv, e.rightInv] at this
    · intro h
      rw [h]

/-- The occurrence of `Ψ` at a class. -/
noncomputable def contractedOccurrence (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) :
    (contracted hMGU R B).Occurrence :=
  ⟨d.val.val.natCode, by rw [contracted_code hMGU d]; rfl⟩

/-- **The same for `Ψ`**: its star at the code of `o`'s class is the star of `o`'s component. -/
theorem contracted_one_star_per_component :
    (∀ o' : (contracted hMGU R B).Occurrence, ∃ o : R.Occurrence,
        contractedOccurrence hMGU (classOf H o) = o') ∧
      ∀ o o' : R.Occurrence, contractedOccurrence hMGU (classOf H o) =
        contractedOccurrence hMGU (classOf H o') ↔ R.LinkReach B o.val o'.val := by
  refine ⟨fun o' => ?_, fun o o' => ?_⟩
  · have hk : ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B,
        d.val.val.natCode = o'.val := by
      refine Classical.byContradiction fun hk => ?_
      have := o'.property
      rw [show contracted hMGU R B o'.val = none from
        ofFamily_none (fun d hd => hk ⟨d, hd⟩)] at this
      cases this
    obtain ⟨d, hd⟩ := hk
    obtain ⟨o, rfl⟩ := exists_eq_classOf H d
    exact ⟨o, Subtype.ext hd⟩
  · rw [← classOf_eq_iff H o o']
    constructor
    · intro h
      exact RayInjectiveCorrectSaturatedDiagram.natCode_injective (congrArg Subtype.val h)
    · intro h
      rw [h]

/-- **C1: the star of a component in `Ψ`.** For the class `d` of `o`'s component:
- its rays are its free ports, the `q`-th the ray of `R` at `portRef d q` under the class's
  principal solution at that ray's star (and nothing beyond them);
- each free port's ray is a ray of the component with no partner for `B`;
- every ray of the component with no partner is at exactly one free port. -/
theorem contracted_star_rays (o : R.Occurrence) :
    (∀ q : Fin (freeCount (classOf H o)),
      (contracted hMGU R B).rayRef (classOf H o).val.val.natCode q.val =
        (R.rayRef (portRef (classOf H o) q).1 (portRef (classOf H o) q).2).map
          (Term.subst (vertexSubst hMGU (classOf H o) (freePortAt (classOf H o) q).val.vertex))) ∧
    (∀ p, freeCount (classOf H o) ≤ p →
      (contracted hMGU R B).rayRef (classOf H o).val.val.natCode p = none) ∧
    (∀ q : Fin (freeCount (classOf H o)), R.LinkReach B o.val (portRef (classOf H o) q).1 ∧
      ∀ (b : Nat × Nat) (x y : Term σ),
        R.rayRef (portRef (classOf H o) q).1 (portRef (classOf H o) q).2 = some x →
        R.rayRef b.1 b.2 = some y → ¬ Dual B x y) ∧
    (∀ (a : Nat × Nat) (x : Term σ), R.rayRef a.1 a.2 = some x → R.LinkReach B o.val a.1 →
      (∀ (b : Nat × Nat) (y : Term σ), R.rayRef b.1 b.2 = some y → ¬ Dual B x y) →
      ∃ q, portRef (classOf H o) q = a ∧ ∀ q', portRef (classOf H o) q' = a → q' = q) := by
  refine ⟨fun q => ?_, fun p hp => ?_, fun q => ⟨?_, fun b x y hx hy => ?_⟩, ?_⟩
  · rw [rayRef_portRef]
    exact (contracted_rayRef_iff hMGU).mpr ⟨_, q, rfl, rfl, rfl⟩
  · cases h : (contracted hMGU R B).rayRef (classOf H o).val.val.natCode p with
    | none => rfl
    | some y =>
        obtain ⟨d, q, hd, hq, -⟩ := (contracted_rayRef_iff hMGU).mp h
        have := RayInjectiveCorrectSaturatedDiagram.natCode_injective hd
        subst this
        omega
  · obtain ⟨v, hv⟩ : ∃ v, (classOf H o).onRaw.presentation.map.vertex v = o.val :=
      (classOf_hasVertexAt H o).of_class (presentedDiagramOver (classOf H o).onRaw)
        (classOf H o).onRaw_class
    have := linkReach_of_vertices H.support (classOf H o) v (freePortAt (classOf H o) q).val.vertex
    rwa [hv] at this
  · exact noPartner_portRef _ q hx hy
  · intro a x hx hreach hno
    have hcl : classOf H o = classOf H ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩ :=
      (classOf_eq_iff H o ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩).mpr hreach
    have hv : (classOf H o).HasVertexAt a.1 := by
      rw [hcl]
      exact classOf_hasVertexAt H _
    obtain ⟨q, hq⟩ := exists_portRef_of_hasVertexAt H hx hv hno
    exact ⟨q, hq, fun q' hq' => Fin.ext (portRef_inj H (hq'.trans hq.symm)).2⟩

/-- **C1: a closed component gives one empty star of `Ψ`**: if every ray of every star of `o`'s
component has a partner, the class has no free port, and its star in `Ψ`, which is present, has
no ray. -/
theorem contracted_closed_component (o : R.Occurrence)
    (hclosed : ∀ (a : Nat × Nat) (x : Term σ), R.rayRef a.1 a.2 = some x →
      R.LinkReach B o.val a.1 → ∃ (b : Nat × Nat) (y : Term σ), R.rayRef b.1 b.2 = some y ∧
        Dual B x y) :
    contracted hMGU R B (classOf H o).val.val.natCode = some (contractedStar hMGU (classOf H o)) ∧
      (contractedStar hMGU (classOf H o)).1 = 0 := by
  refine ⟨contracted_code hMGU _, ?_⟩
  show freeCount (classOf H o) = 0
  refine Nat.eq_zero_of_not_pos fun hpos => ?_
  let q : Fin (freeCount (classOf H o)) := ⟨0, hpos⟩
  obtain ⟨-, -, h3, -⟩ := contracted_star_rays hMGU H o
  obtain ⟨hreach, hno⟩ := h3 q
  obtain ⟨b, y, hy, hd⟩ := hclosed _ _ (rayRef_portRef (classOf H o) q) hreach
  exact hno b _ y (rayRef_portRef (classOf H o) q) hy hd

/-- **C1: the same in `Ex_B(R)`**: the occurrence of the closed component's class carries a star
with no ray. It is an occurrence: the empty star is kept, distinct from no star. -/
theorem execution_closed_component (o : R.Occurrence)
    (hclosed : ∀ (a : Nat × Nat) (x : Term σ), R.rayRef a.1 a.2 = some x →
      R.LinkReach B o.val a.1 → ∃ (b : Nat × Nat) (y : Term σ), R.rayRef b.1 b.2 = some y ∧
        Dual B x y) :
    ((rayInjectiveExecutionRaw hMGU R B).starAt
      ((rayInjectiveExecutionRaw_occurrences hMGU).backward (classOf H o))).1 = 0 := by
  have h := rayInjectiveExecutionRaw_starAt hMGU
    ((rayInjectiveExecutionRaw_occurrences hMGU).backward (classOf H o))
  rw [(rayInjectiveExecutionRaw_occurrences hMGU).rightInv,
    rayInjectiveExecution_eq hMGU ⟨presentedDiagramOver (classOf H o).onRaw,
      (classOf H o).onRaw_class, solutionOf hMGU (classOf H o)⟩] at h
  obtain ⟨π, -, -⟩ := Quotient.exact h
  have h0 : (contractedStar hMGU (classOf H o)).1 = 0 := (contracted_closed_component hMGU H o hclosed).2
  refine Nat.eq_zero_of_not_pos fun hpos => ?_
  have := (π.forward ⟨0, hpos⟩).isLt
  change _ < (contractedStar hMGU (classOf H o)).1 at this
  omega

end Components

/-! ## The empty star is one class; the empty constellation is none -/

section EmptyStar

variable {σ : Signature} {S : Bool → Nat → Prop}

/-- **An empty star is one class by itself**, in any constellation and for any selection: the
one-vertex diagram at it is closed, so saturated, and correct, and its only star is the empty
star. -/
theorem emptyStar_class {Φ : RawConstellation σ} {k : Nat} {s : Star σ 0}
    (hk : Φ k = some ⟨0, s⟩) :
    ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) S, d.HasVertexAt k ∧
      ∀ j, d.HasVertexAt j → j = k := by
  let o : Φ.Occurrence := ⟨k, by rw [hk]; rfl⟩
  have hclosed : DiagramClosed (DiagramOver.single S o) := by
    rintro ⟨p, ⟨t, ht, hlt⟩, -⟩
    have hq : quotientOfRaw Φ k = some t := ht
    simp only [quotientOfRaw, hk, Option.map_some, Option.some.injEq] at hq
    rw [← hq] at hlt
    exact Nat.not_lt_zero _ hlt
  let d := RayInjectiveCorrectSaturatedDiagram.ofClosed (DiagramOver.single S o)
    (DiagramOver.single_rayInjective o) hclosed (DiagramOver.single_correct o)
  refine ⟨d, ⟨DiagramOver.single S o, rfl, ⟨0, Nat.zero_lt_one⟩, rfl⟩, fun j hj => ?_⟩
  obtain ⟨v, hv⟩ := hj.of_class (DiagramOver.single S o) rfl
  exact hv.symm

/-- **A constellation whose only star is an empty star has exactly one class.** -/
theorem singleClass_of_single_emptyStar {Φ : RawConstellation σ} {k : Nat} {s : Star σ 0}
    (hk : Φ k = some ⟨0, s⟩) (honly : ∀ i, (Φ i).isSome → i = k) : Φ.SingleClass S := by
  have hnone : ∀ {i p : Nat} {x : Term σ}, Φ.rayRef i p = some x → False := by
    intro i p x h
    have hi := honly i (RawConstellation.isSome_of_rayRef h)
    subst hi
    rw [rayRef_of_eq hk] at h
    rw [dite_eq_right (fun hp : p < 0 => Nat.not_lt_zero _ hp)] at h
    cases h
  have hN : Φ.SupportBelow (k + 1) := fun i hi => by
    have := honly i hi
    omega
  refine (RawConstellation.singleClass_iff_of_noLink (fun _ _ _ _ ha _ => (hnone ha).elim) hN).mpr
    ⟨⟨⟨k, by rw [hk]; rfl⟩⟩, fun o o' => (honly _ o.property).trans (honly _ o'.property).symm⟩

/-- **An empty star next to a star in some class breaks `SingleClass`**: the empty star is a class
by itself (`emptyStar_class`), whose only star is the empty one. -/
theorem not_singleClass_of_emptyStar {Φ : RawConstellation σ} {k j : Nat} {s : Star σ 0}
    (hk : Φ k = some ⟨0, s⟩) (hjk : j ≠ k) {d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) S}
    (hd : d.HasVertexAt j) : ¬ Φ.SingleClass S := by
  rintro ⟨c, hc⟩
  obtain ⟨d₀, -, hd₀⟩ := emptyStar_class (S := S) hk
  rw [hc d₀] at hd₀
  rw [hc d] at hd
  exact hjk (hd₀ j hd)

/-- **The empty constellation has no class**: a class has a vertex, at a star. -/
theorem not_singleClass_emptyConstellation : ¬ (emptyConstellation σ).SingleClass S := by
  rintro ⟨d, -⟩
  have := d.onRaw.presentation.map.vertexDefined ⟨0, d.onRaw.connected.1⟩
  simp [Occurs, emptyConstellation] at this

end EmptyStar

/-! ## Located rays, and the colours of a set of sites -/

section Located

/-- **The colours of the sites of `L₁`**, in both polarities: the selection `B₁`. -/
def siteColours (L₁ : StableSite → Prop) : Bool → Nat → Prop :=
  fun _ f => ∃ ℓ : StableSite, L₁ ℓ ∧ f = ℓ.colour

theorem siteColours_le (L₁ : StableSite → Prop) : ∀ b f, siteColours L₁ b f → selectStable b f :=
  fun _ _ ⟨ℓ, _, h⟩ => ⟨ℓ, h⟩

/-- **A site ray has a colour of `L₁` exactly when its site is in `L₁`.** -/
theorem hasSelectedColour_siteRay {L₁ : StableSite → Prop} {b : Bool} {ℓ : StableSite}
    {t : Term signature} (ht : PlainTerm t) :
    HasSelectedColour (siteColours L₁) (siteRay b ℓ t) ↔ L₁ ℓ := by
  unfold siteRay
  rw [hasSelectedColour_colouredBy_iff ht]
  constructor
  · rintro ⟨ℓ', h, e⟩
    rwa [StableSite.colour_injective e]
  · intro h
    exact ⟨ℓ, h, rfl⟩

/-- **A link at a ray of `L₁` ends at a ray of `L₁`**: linked located rays share their site. -/
theorem siteColours_closed {L₁ L L' : StableSite → Prop} {x y : Term signature}
    (hx : LocatedRay L x) (hy : LocatedRay L' y) (hd : Dual selectStable x y)
    (h : HasSelectedColour (siteColours L₁) x) : HasSelectedColour (siteColours L₁) y := by
  obtain ⟨c, ℓ, t, s, -, -, ht, hs, rfl, rfl, -⟩ := dual_located hx hy hd
  exact (hasSelectedColour_siteRay hs).mpr ((hasSelectedColour_siteRay ht).mp h)

/-- **A plain instance of a located ray is located there.** -/
theorem LocatedRay.subst_plain {L : StableSite → Prop} {x : Term signature} (h : LocatedRay L x)
    {α : Nat → Term signature} (hα : ∀ z, PlainTerm (α z)) : LocatedRay L (Term.subst α x) := by
  rcases h with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | h
  · exact .inl ⟨b, ℓ, Term.subst α t, hℓ, ht.subst_closed α hα, rfl⟩
  · exact .inr (h.subst_closed α hα)

/-- **A link between plain instances is a link between the rays.** -/
theorem dual_of_subst_plain {S : Bool → Nat → Prop} {α β : Nat → Term signature}
    (hα : ∀ z, PlainTerm (α z)) (hβ : ∀ z, PlainTerm (β z)) {x y : Term signature}
    (h : Dual S (Term.subst α x) (Term.subst β y)) : Dual S x y :=
  SourceDualDescent.dual_of_subst S α β x y (HasSelectedColour.of_subst_plain hα h.1)
    (HasSelectedColour.of_subst_plain hβ h.2.1) h

/-- **A union of located constellations is located.** -/
theorem Located.disjointUnion {L L' : StableSite → Prop} {Φ Ψ : RawConstellation signature}
    (hΦ : Located L Φ) (hΨ : Located L' Ψ) :
    Located (fun ℓ => L ℓ ∨ L' ℓ) (Φ.disjointUnion Ψ) := fun k p x hx => by
  rw [RawConstellation.rayRef_disjointUnion] at hx
  split at hx
  · exact (hΦ _ _ _ hx).mono fun _ h => .inl h
  · exact (hΨ _ _ _ hx).mono fun _ h => .inr h

/-- **No ray of `u` has a colour of `B`**, by reference. -/
theorem NoSelectedRay.rayRef {B : Bool → Nat → Prop} {u : RawConstellation signature}
    (h : u.NoSelectedRay B) {k p : Nat} {x : Term signature} (hx : u.rayRef k p = some x) :
    ¬ HasSelectedColour B x := by
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
  exact h r

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **`Ψ` is located where `R` is**: its rays are plain instances of rays of `R`. -/
theorem contracted_located {B : Bool → Nat → Prop} {L : StableSite → Prop}
    {R : RawConstellation signature} (hR : Located L R) : Located L (contracted hMGU R B) := by
  intro k p y hy
  obtain ⟨x, α, hα, hx, rfl⟩ := freeRay_rayRef_of_contracted hMGU hy
  obtain ⟨d, q, -, -, rfl⟩ := freeRay_rayRef_iff.mp hx
  exact LocatedRay.subst_plain (hR _ _ _ (rayRef_portRef d q)) hα

/-- **The free-ray contraction is located where `R` is.** -/
theorem freeRay_located {B : Bool → Nat → Prop} {L : StableSite → Prop}
    {R : RawConstellation signature} (hR : Located L R) : Located L (R.freeRayExecution B) := by
  intro k p x hx
  obtain ⟨d, q, -, -, rfl⟩ := freeRay_rayRef_iff.mp hx
  exact hR _ _ _ (rayRef_portRef d q)

/-- **C1: leftover rays of `L₁` have no partner in `Ψ ⊎ u`**, for `selectStable`. Such a ray of `Ψ`
is a plain instance of a free ray of `R` with a colour of `L₁`; a partner would be at the same
site, so a ray of `Ψ` too (`u` has no ray of `L₁`), and the two free rays of `R` would be linked. -/
theorem leftover_noPartner {L₁ L L' : StableSite → Prop} {R u : RawConstellation signature}
    (hR : Located L R) (hu : Located L' u)
    (hu₁ : u.NoSelectedRay (siteColours L₁)) {a b : Nat × Nat} {y w : Term signature}
    (ha : ((contracted hMGU R (siteColours L₁)).disjointUnion u).rayRef a.1 a.2 = some y)
    (hb : ((contracted hMGU R (siteColours L₁)).disjointUnion u).rayRef b.1 b.2 = some w)
    (hy : HasSelectedColour (siteColours L₁) y) : ¬ Dual selectStable y w := by
  intro hd
  have hloc := Located.disjointUnion (contracted_located hMGU (B := siteColours L₁) hR) hu
  have hw := siteColours_closed (hloc _ _ _ ha) (hloc _ _ _ hb) hd hy
  have even : ∀ {c : Nat × Nat} {z : Term signature},
      ((contracted hMGU R (siteColours L₁)).disjointUnion u).rayRef c.1 c.2 = some z →
      HasSelectedColour (siteColours L₁) z →
      (contracted hMGU R (siteColours L₁)).rayRef (c.1 / 2) c.2 = some z := by
    intro c z hc hz
    rw [RawConstellation.rayRef_disjointUnion] at hc
    split at hc
    · exact hc
    · exact absurd hz (NoSelectedRay.rayRef hu₁ hc)
  obtain ⟨x, α, hα, hx, rfl⟩ := freeRay_rayRef_of_contracted hMGU (even ha hy)
  obtain ⟨z, β, hβ, hz, rfl⟩ := freeRay_rayRef_of_contracted hMGU (even hb hw)
  obtain ⟨d, q, -, -, rfl⟩ := freeRay_rayRef_iff.mp hx
  obtain ⟨d', q', -, -, rfl⟩ := freeRay_rayRef_iff.mp hz
  exact noPartner_portRef d q (rayRef_portRef d q) (rayRef_portRef d' q')
    ⟨HasSelectedColour.of_subst_plain hα hy, HasSelectedColour.of_subst_plain hβ hw,
      (dual_of_subst_plain hα hβ hd).2.2⟩

/-- **C1: the same in `Ex_{B₁}(R) ⊎ u`**: a ray with a colour of `L₁` has no partner for
`selectStable`, through the equivalence of presentations with `Ψ ⊎ u`. -/
theorem execution_leftover_noPartner {L₁ L L' : StableSite → Prop}
    {R u : RawConstellation signature} (hR : Located L R) (hu : Located L' u)
    (hu₁ : u.NoSelectedRay (siteColours L₁)) {i j : Nat}
    (r : IndexedRay ((rayInjectiveExecutionRaw hMGU R (siteColours L₁)).disjointUnion u) i)
    (s : IndexedRay ((rayInjectiveExecutionRaw hMGU R (siteColours L₁)).disjointUnion u) j)
    (hr : HasSelectedColour (siteColours L₁) r.value) : ¬ Dual selectStable r.value s.value := by
  obtain ⟨e₀⟩ := execution_presentationEquivalent hMGU (R := R) (B := siteColours L₁)
  let e := e₀.disjointUnion (RawConstellation.PresentationEquiv.refl u)
  intro hd
  have hr' := (hasSelectedColour_rename (siteColours L₁)
    (e.star r.occurrence).permutation.forward r.value).mpr hr
  rw [← e.ray_value r] at hr'
  have hd' := dual_rename selectStable _ _ (e.star r.occurrence).permutation
    (e.star s.occurrence).permutation hd
  rw [← e.ray_value r, ← e.ray_value s] at hd'
  exact leftover_noPartner hMGU hR hu hu₁ (a := (_, (e.ray r).index.val))
    (b := (_, (e.ray s).index.val)) (e.ray r).rayRef_eq (e.ray s).rayRef_eq hr' hd'

end Located

end TranscendentalSyntax.MLL.LocalisedStellar.TreeExecution
