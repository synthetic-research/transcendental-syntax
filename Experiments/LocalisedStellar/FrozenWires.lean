import Experiments.LocalisedStellar.CutRelocation

/-!
# The localised stellar model: what the equivalences keep, and frozen cuts of wires

What equivalent presentations, and constellations equivalent up to the sites of plain rays, have in
common, and the frozen cuts of lists of wires, computed, in the localised stellar model ((V0) in
#58, C3), under the library's assumption on unification (`hMGU`) wherever something is contracted.
These are the observations behind the boundary results of the frozen-cut package
(`LocalisedStellar.IdentityFailures`, `LocalisedStellar.AddressDependence`). Like the rest of the
model, this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed;
(c) stays the established reconstruction in the main library.

**What it defines and proves.**
- *What the equivalences keep.* A ray of a presentation is, renamed, a ray of every equivalent one
  (`exists_ray_of_equivalent`). So equivalent presentations have the same plain site rays, by the
  site whose symbol heads them (`HasPlainSiteRay`, `HasPlainSiteRay.of_equivalent`). Equivalence up
  to the sites of plain rays keeps the site rays, by sign and site (`HasSiteRay`,
  `HasSiteRay.of_plainSite`), and both keep the stars (`TwoStars`, `TwoStars.of_presentationEquiv`,
  `TwoStars.of_plainSite`).
- *The rays of a contraction* (`exists_free_of_contracted_rayRef`): each is an instance of a ray
  with no partner, at a free port of its class, with no hypothesis on the constellation. So a
  constellation whose every ray has a partner contracts to one with no ray
  (`contracted_rayRef_eq_none`).
- *Lists of wires, frozen.* Frozen at `L`, a list of wires `ofPairs l` has its signed sites at `L`
  as its plain site rays (`hasPlainSiteRay_freeze_ofPairs_iff`). With no link the frozen contraction
  only freezes it, as it does any constellation with no two dual rays
  (`frozenContraction_of_noDual`, `frozenContraction_ofPairs_of_linkless`); with distinct signed
  sites, no cycle and its links at `L`, its frozen contraction is a list of wires frozen at `L`
  whose signed sites are its free ends (`exists_frozenContraction_ofPairs`).
- *Two cuts of lists of wires.* With all the wires at distinct signed sites and no cycle, the first
  list without a ray at the second interface and the third without one at the first, two frozen cuts
  in turn give a list of wires frozen at both, whose signed sites are the free ends
  (`exists_twoCuts_ofPairs`): the three lists are a solvable forest for any sites
  (`solvableForest_ofPairs`). For members at apart addresses, no cycle need be asked:
  ```lean
  theorem exists_wiredCut_ofPairs
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      {A : Formula} {w w' : SequentVertex} {Γ Δ : Placement}
      (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ))) (hX : placed ((A, w) :: Γ) (ofPairs l₁))
      (hY : placed ((A.dual, w') :: Δ) (ofPairs l₃))
      (hnd : (pairEnds (l₁ ++ cutWirePairs A w w' ++ l₃)).Nodup) :
      ∃ E, (pairEnds E).Perm (freeEnds (l₁ ++ cutWirePairs A w w' ++ l₃)) ∧
        (wiredCut hMGU A w w' (ofPairs l₁) (ofPairs l₃)).PresentationEquivalent
          (freeze (sitesUnion (formulaSites A w) (formulaSites A w')) (ofPairs E))
  ```

**The proof.** Equivalent presentations correspond ray by ray, up to a renaming, which keeps the
symbol at a ray's head and its plainness. The rays of the contracted constellation are its classes'
free rays, instantiated (`contracted_rayRef_iff`, `LocalisedStellar.ForestContraction`). A link of
wires joins the two signs of one site, so the substitution of each variable by itself solves the
links; then the coherence of two cuts applies (`two_cuts_of_forest`), and the main library computes
the execution of a list of wires with no cycle (`exists_execution_ofPairs`,
`LocatedCutElimination`). For members, the tree of two cuts and a test has no cycle
(`two_cuts_oneClassTree`), and the executed wired cut is the staged one (`exWiredCut_equiv`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`, through its contraction.
- Item 2 [H4]: located rays, wires and their links.
- Items 4–9 [H1–H4]: membership of placements, in `exists_wiredCut_ofPairs` only.
- Item 10: the polarised cut wiring.
Item 3 (the selection) is the colours of some sites, or every stable site.

**Changes from the research proofs.** `exists_ray_of_equivalent`, `HasSiteRay`,
`HasSiteRay.of_plainSite`, `wire_eq_ofPairs`, and `TwoStars` with its lemmas are the probes'. The
rest is new: the probes compute their wires case by case.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed.

**Not here.** What these observations show: `LocalisedStellar.IdentityFailures`,
`LocalisedStellar.AddressDependence` and `LocalisedStellar.ContractionCounterexamples`; the rays
that a cut keeps, by sign and site, are in `LocalisedStellar.ExternalCoverage`. Statements
of the research probes `Probe/FrozenCutRelocation.lean` (its rays of equivalent presentations and
its wires), `Probe/ExternalCoverage.lean` (its `HasSiteRay`) and `Probe/IdentityMorphismFails.lean`
(its `TwoStars`), of branch `research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## What the equivalences keep -/

section Observables

variable {Φ Φ' : RawConstellation signature} {s : Bool} {ℓ : StableSite}

/-- **A ray of a presentation is, renamed, a ray of every equivalent one.** -/
theorem exists_ray_of_equivalent {Φ Φ' : RawConstellation signature}
    (h : Φ.PresentationEquivalent Φ') {k p : Nat} {x : Term signature}
    (hx : Φ.rayRef k p = some x) :
    ∃ (k' p' : Nat) (π : Nat → Nat), Φ'.rayRef k' p' = some (Term.rename π x) := by
  obtain ⟨e⟩ := h
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hx
  exact ⟨_, _, _, (e.ray r).rayRef_eq.trans (congrArg some (e.ray_value r))⟩

/-- **A site ray**: `Φ` has a ray `±ℓ(t)` of the sign `s` at the site `ℓ`. -/
def HasSiteRay (Φ : RawConstellation signature) (s : Bool) (ℓ : StableSite) : Prop :=
  ∃ k p t, Φ.rayRef k p = some (siteRay s ℓ t)

/-- **A plain site ray**: `Φ` has a plain ray `ℓ(u)`, with the symbol of the site `ℓ` at its head,
as freezing makes of a site ray `±ℓ(u)`. -/
def HasPlainSiteRay (Φ : RawConstellation signature) (ℓ : StableSite) : Prop :=
  ∃ k p u, PlainTerm u ∧ Φ.rayRef k p = some (unaryApp ℓ.colour u)

/-- **A constellation with two different stars.** -/
def TwoStars (Φ : RawConstellation signature) : Prop :=
  ∃ m n : Nat, m ≠ n ∧ (Φ m).isSome ∧ (Φ n).isSome

theorem HasPlainSiteRay.of_equivalent (h : Φ.PresentationEquivalent Φ')
    (hΦ : HasPlainSiteRay Φ ℓ) : HasPlainSiteRay Φ' ℓ := by
  obtain ⟨k, p, u, hu, hx⟩ := hΦ
  obtain ⟨k', p', π, hx'⟩ := exists_ray_of_equivalent h hx
  exact ⟨k', p', Term.rename π u, hu.rename π, hx'⟩

/-- **Forgetting the sites of plain rays keeps the site rays.** -/
theorem HasSiteRay.of_plainSite (h : PlainSiteEquivalent Φ Φ') (hΦ : HasSiteRay Φ s ℓ) :
    HasSiteRay Φ' s ℓ := by
  obtain ⟨k, p, t, hx⟩ := hΦ
  have h₁ : (Φ.mapRays forgetSite).rayRef k p = some (siteRay s ℓ t) := by
    rw [RawConstellation.rayRef_mapRays, hx]
    exact congrArg some (forgetSite_of_not_plain siteRay_not_plain)
  obtain ⟨k', p', π, h₂⟩ := exists_ray_of_equivalent h h₁
  rw [RawConstellation.rayRef_mapRays, rename_siteRay] at h₂
  obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp h₂
  have hy' : ¬ PlainTerm y := fun hp => siteRay_not_plain (he ▸ plainTerm_forgetSite_iff.mpr hp)
  rw [forgetSite_of_not_plain hy'] at he
  exact ⟨k', p', Term.rename π t, hy.trans (congrArg some he)⟩

theorem TwoStars.of_presentationEquiv (e : Φ.PresentationEquiv Φ') (h : TwoStars Φ) :
    TwoStars Φ' := by
  obtain ⟨m, n, hne, hm, hn⟩ := h
  refine ⟨(e.occurrence.forward ⟨m, hm⟩).val, (e.occurrence.forward ⟨n, hn⟩).val, fun he => hne ?_,
    (e.occurrence.forward _).property, (e.occurrence.forward _).property⟩
  have hb := congrArg e.occurrence.backward (Subtype.ext he :
    e.occurrence.forward ⟨m, hm⟩ = e.occurrence.forward ⟨n, hn⟩)
  rw [e.occurrence.leftInv, e.occurrence.leftInv] at hb
  exact congrArg Subtype.val hb

theorem twoStars_mapRays_iff (g : Term signature → Term signature)
    {Φ : RawConstellation signature} : TwoStars (Φ.mapRays g) ↔ TwoStars Φ := by
  unfold TwoStars
  simp only [isSome_mapRays]

/-- **Forgetting the sites of plain rays keeps the stars.** -/
theorem TwoStars.of_plainSite (h : PlainSiteEquivalent Φ Φ') (hΦ : TwoStars Φ) : TwoStars Φ' := by
  obtain ⟨e⟩ := h
  exact (twoStars_mapRays_iff _).mp
    (TwoStars.of_presentationEquiv e ((twoStars_mapRays_iff _).mpr hΦ))

theorem TwoStars.freeze_iff (L : StableSite → Prop) {Φ : RawConstellation signature} :
    TwoStars (freeze L Φ) ↔ TwoStars Φ :=
  twoStars_mapRays_iff _

end Observables

/-! ## The rays of the contraction -/

section Contracted

variable {σ : Signature} (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  {R : RawConstellation σ} {B : Bool → Nat → Prop}

/-- **Every ray of the contracted constellation is an instance of a ray of `R` with no partner**:
the ray at a free port of its class, under the solution at the port's vertex. No hypothesis on `R`.
-/
theorem exists_free_of_contracted_rayRef {k p : Nat} {y : Term σ}
    (h : (contracted hMGU R B).rayRef k p = some y) :
    ∃ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B) (q : Fin (freePortCount d))
      (x : Term σ), R.rayRef (freeRayRef d q).1 (freeRayRef d q).2 = some x ∧
        y = Term.subst (vertexSubst hMGU d (freePortAt d q).val.vertex) x ∧
        ∀ (b : Nat × Nat) (z : Term σ), R.rayRef b.1 b.2 = some z → ¬ Dual B x z := by
  obtain ⟨d, q, -, -, rfl⟩ := (contracted_rayRef_iff hMGU).mp h
  exact ⟨d, q, _, rayRef_freeRayRef d q, rfl,
    fun _ _ hz => not_dual_freeRayRef d q (rayRef_freeRayRef d q) hz⟩

/-- **When every ray has a partner, the contraction has no ray.** -/
theorem contracted_rayRef_eq_none
    (hR : ∀ (a : Nat × Nat) (x : Term σ), R.rayRef a.1 a.2 = some x →
      ∃ (b : Nat × Nat) (z : Term σ), R.rayRef b.1 b.2 = some z ∧ Dual B x z) (k p : Nat) :
    (contracted hMGU R B).rayRef k p = none := by
  cases h : (contracted hMGU R B).rayRef k p with
  | none => rfl
  | some y =>
      obtain ⟨d, q, x, hx, -, hno⟩ := exists_free_of_contracted_rayRef hMGU h
      obtain ⟨b, z, hz, hd⟩ := hR _ x hx
      exact (hno b z hz hd).elim

end Contracted

/-! ## Lists of wires, frozen -/

section Wires

variable {l E : List (SignedSite × SignedSite)} {L : StableSite → Prop} {ℓ : StableSite}

/-- **A wire `[+u(X), −v(X)]` is a list of one wire.** -/
theorem wire_eq_ofPairs (u v : SequentVertex) :
    wire u v = ofPairs [((true, .address u), (false, .address v))] :=
  oneLinkingVehicle_eq_ofPairs _

/-- **A list of wires is located**, at its sites. -/
theorem located_ofPairs (l : List (SignedSite × SignedSite)) :
    Located (fun _ => True) (ofPairs l) := fun _ _ _ hx => by
  obtain ⟨-, y, -, rfl⟩ := rayRef_ofPairs_lt hx
  exact .inl ⟨y.1, y.2, X, trivial, plainTerm_X, rfl⟩

/-- **A list of wires with at least two wires has two stars.** -/
theorem twoStars_ofPairs (h : 2 ≤ l.length) : TwoStars (ofPairs l) :=
  ⟨0, 1, by decide, RawConstellation.ofList_isSome_iff.mpr (by simp; omega),
    RawConstellation.ofList_isSome_iff.mpr (by simp; omega)⟩

/-- **One wire is one star.** -/
theorem not_twoStars_ofPairs_singleton (e : SignedSite × SignedSite) :
    ¬ TwoStars (ofPairs [e]) := by
  rintro ⟨m, n, hne, hm, hn⟩
  have hm' := RawConstellation.ofList_isSome_iff.mp hm
  have hn' := RawConstellation.ofList_isSome_iff.mp hn
  simp at hm' hn'
  omega

/-- **A plain site ray of a list of wires frozen at `L`** is a signed site of the list, at a site of
`L`, frozen. -/
theorem hasPlainSiteRay_freeze_ofPairs_iff :
    HasPlainSiteRay (freeze L (ofPairs E)) ℓ ↔ (∃ b, (b, ℓ) ∈ pairEnds E) ∧ L ℓ := by
  constructor
  · rintro ⟨k, p, u, hu, h⟩
    obtain ⟨z, hz, he⟩ := exists_rayRef_of_freeze h
    obtain ⟨-, x, hx, rfl⟩ := rayRef_ofPairs_lt hz
    rw [show signedRay x = siteRay x.1 x.2 X from rfl] at he
    by_cases hL : L x.2
    · rw [freezeRay_siteRay plainTerm_X hL] at he
      obtain ⟨rfl, -⟩ := unaryApp_site_inj he
      exact ⟨⟨x.1, List.mem_of_getElem? hx⟩, hL⟩
    · rw [freezeRay_of_not_selected fun h => hL ((hasSelectedColour_siteRay_iff plainTerm_X).mp h)]
        at he
      exact absurd (he ▸ plainTerm_unaryApp hu) siteRay_not_plain
  · rintro ⟨⟨b, hb⟩, hL⟩
    obtain ⟨j, s, hs⟩ := ray_of_mem_pairEnds hb
    refine ⟨j, s.index.val, X, plainTerm_X, ?_⟩
    rw [freeze, RawConstellation.rayRef_mapRays, s.rayRef_eq, hs]
    exact congrArg some (freezeRay_siteRay plainTerm_X hL)

/-- **Every link of a list of wires is at `L`** when every site with both signs is. -/
theorem linksAt_ofPairs (h : ∀ y ∈ pairEnds l, siteOpposite y ∈ pairEnds l → L y.2) :
    LinksAt L (ofPairs l) := by
  intro a b x y hx hy hd
  obtain ⟨-, u, hu, rfl⟩ := rayRef_ofPairs_lt hx
  obtain ⟨-, v, hv, rfl⟩ := rayRef_ofPairs_lt hy
  rw [dual_signedRay_iff'] at hd
  subst hd
  exact (hasSelectedColour_siteRay_iff plainTerm_X).mpr
    (h u (List.mem_of_getElem? hu) (List.mem_of_getElem? hv))

/-- **A list of wires with no link has no cycle.** -/
theorem dependencyAcyclic_of_linkless (h : Linkless l) :
    DependencyAcyclic (ofPairs l) selectStable := by
  intro t _ _ _
  obtain ⟨v, v', ha, hb, hd⟩ := t.linkedRefs
  obtain ⟨-, y, hy, rfl⟩ := rayRef_ofPairs_lt ha
  obtain ⟨-, y', hy', rfl⟩ := rayRef_ofPairs_lt hb
  rw [dual_signedRay_iff'] at hd
  subst hd
  exact h y (List.mem_of_getElem? hy) (List.mem_of_getElem? hy')

/-- **No list of wires without a ray at `L`** has a ray with a colour of `L`. -/
theorem noSelectedRay_ofPairs (h : ∀ y ∈ pairEnds l, ¬ L y.2) :
    (ofPairs l).NoSelectedRay (siteColours L) := fun r hr => by
  obtain ⟨y, hy, hv⟩ := ray_mem_ofPairs r
  rw [hv] at hr
  exact h y hy ((hasSelectedColour_siteRay_iff plainTerm_X).mp hr)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A constellation with no two dual rays is only frozen** by the frozen contraction. -/
theorem frozenContraction_of_noDual {R : RawConstellation signature} (L : StableSite → Prop)
    (h : ∀ {k p k' p' : Nat} {x y : Term signature}, R.rayRef k p = some x →
      R.rayRef k' p' = some y → ¬ Dual selectStable x y) :
    (frozenContraction hMGU L R).PresentationEquivalent (freeze L R) := by
  obtain ⟨e⟩ := contracted_of_unlinked hMGU (B := siteColours L) (Y := R) fun d =>
    h d.left.rayRef_eq d.right.rayRef_eq (Dual.mono (siteColours_le_selectStable L) d.dual)
  exact ⟨freeze_presentationEquiv L e⟩

/-- **So is a list of wires with no link.** -/
theorem frozenContraction_ofPairs_of_linkless (h : Linkless l) (L : StableSite → Prop) :
    (frozenContraction hMGU L (ofPairs l)).PresentationEquivalent (freeze L (ofPairs l)) :=
  frozenContraction_of_noDual hMGU L fun hx hy hd => by
    obtain ⟨-, u, hu, rfl⟩ := rayRef_ofPairs_lt hx
    obtain ⟨-, v, hv, rfl⟩ := rayRef_ofPairs_lt hy
    rw [dual_signedRay_iff'] at hd
    subst hd
    exact h u (List.mem_of_getElem? hu) (List.mem_of_getElem? hv)

/-- **The frozen contraction of a list of wires**, with distinct signed sites, no cycle, and every
link at `L`: a list of wires frozen at `L`, whose signed sites are the free ends of the first. -/
theorem exists_frozenContraction_ofPairs (hnd : (pairEnds l).Nodup)
    (hac : DependencyAcyclic (ofPairs l) selectStable)
    (hL : ∀ y ∈ pairEnds l, siteOpposite y ∈ pairEnds l → L y.2) :
    ∃ E, (pairEnds E).Perm (freeEnds l) ∧
      (frozenContraction hMGU L (ofPairs l)).PresentationEquivalent (freeze L (ofPairs E)) := by
  obtain ⟨E, -, -, hp, ⟨e⟩⟩ :=
    exists_execution_ofPairs hMGU hnd ((finiteClasses_ofPairs_iff hnd).mpr hac)
  obtain ⟨c⟩ := frozenExecution_equiv_frozenContraction hMGU (L := L) (linksAt_ofPairs hL)
  exact ⟨E, hp, ⟨c.symm.trans (freeze_presentationEquiv L e)⟩⟩

end Wires

/-! ## Two cuts of lists of wires -/

section TwoCuts

variable {l₁ l₂ l₃ : List (SignedSite × SignedSite)}

/-- **Three lists of wires side by side present the list of all their wires.** -/
theorem ofPairs_append_three (l₁ l₂ l₃ : List (SignedSite × SignedSite)) :
    (ofPairs (l₁ ++ l₂ ++ l₃)).PresentationEquivalent
      (((ofPairs l₁).disjointUnion (ofPairs l₂)).disjointUnion (ofPairs l₃)) :=
  ⟨(ofPairsAppend (l₁ ++ l₂) l₃).trans
    ((ofPairsAppend l₁ l₂).disjointUnion (RawConstellation.PresentationEquiv.refl _))⟩

/-- **Their rays are the rays of signed sites.** -/
theorem signedRay_of_rayRef_ofPairs_three {k p : Nat} {x : Term signature}
    (h : (((ofPairs l₁).disjointUnion (ofPairs l₂)).disjointUnion (ofPairs l₃)).rayRef k p =
      some x) : ∃ y, x = signedRay y := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  split at h
  · rw [RawConstellation.rayRef_disjointUnion] at h
    split at h <;> exact (rayRef_ofPairs_lt h).2.imp fun _ h => h.2
  · exact (rayRef_ofPairs_lt h).2.imp fun _ h => h.2

/-- **Three lists of wires side by side are a solvable forest**, for the colours of any sites, when
all their wires have distinct signed sites and no cycle: a link joins the two signs of one site, and
the substitution of each variable by itself solves it. -/
theorem solvableForest_ofPairs (hnd : (pairEnds (l₁ ++ l₂ ++ l₃)).Nodup)
    (hac : DependencyAcyclic (ofPairs (l₁ ++ l₂ ++ l₃)) selectStable) (L : StableSite → Prop) :
    ∃ N, SolvableForest (((ofPairs l₁).disjointUnion (ofPairs l₂)).disjointUnion (ofPairs l₃))
      (siteColours L) N := by
  obtain ⟨e⟩ := ofPairs_append_three l₁ l₂ l₃
  refine ⟨_, ⟨((supportBelow_ofPairs l₁).disjointUnion (supportBelow_ofPairs l₂)).disjointUnion
    (supportBelow_ofPairs l₃),
    RawConstellation.AtMostOnePartner.mono (siteColours_le_selectStable L)
      (RawConstellation.AtMostOnePartner.of_presentationEquiv e (atMostOnePartner_ofPairs hnd)),
    ((DependencyAcyclic.presentationEquiv_iff e).mp hac).mono (siteColours_le_selectStable L),
    fun _ => Term.var, fun r s hd => ?_⟩⟩
  obtain ⟨y, hy⟩ := signedRay_of_rayRef_ofPairs_three r.rayRef_eq
  obtain ⟨y', hy'⟩ := signedRay_of_rayRef_ofPairs_three s.rayRef_eq
  have hd' := Dual.mono (siteColours_le_selectStable L) hd
  rw [hy, hy', dual_signedRay_iff'] at hd'
  rw [hy, hy', hd']
  rfl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Two frozen cuts of three lists of wires, in turn**: with all their wires at distinct signed
sites and no cycle, the first list without a ray at `L_B`, the third without a ray at `L_A`, and
every site with both signs in `L_A ∪ L_B`, the frozen cut at `L_A` of the first two, cut at `L_B`
with the third, is a list of wires frozen at both, whose signed sites are the free ends. -/
theorem exists_twoCuts_ofPairs {LA LB : StableSite → Prop}
    (hnd : (pairEnds (l₁ ++ l₂ ++ l₃)).Nodup)
    (hac : DependencyAcyclic (ofPairs (l₁ ++ l₂ ++ l₃)) selectStable)
    (h₁ : ∀ y ∈ pairEnds l₁, ¬ LB y.2) (h₃ : ∀ y ∈ pairEnds l₃, ¬ LA y.2)
    (hL : ∀ y ∈ pairEnds (l₁ ++ l₂ ++ l₃), siteOpposite y ∈ pairEnds (l₁ ++ l₂ ++ l₃) →
      sitesUnion LA LB y.2) :
    ∃ E, (pairEnds E).Perm (freeEnds (l₁ ++ l₂ ++ l₃)) ∧
      (frozenCut hMGU LB (frozenCut hMGU LA (ofPairs l₁) (ofPairs l₂))
        (ofPairs l₃)).PresentationEquivalent (freeze (sitesUnion LA LB) (ofPairs E)) := by
  obtain ⟨e⟩ := ofPairs_append_three l₁ l₂ l₃
  obtain ⟨N, H⟩ := solvableForest_ofPairs hnd hac (sitesUnion LA LB)
  obtain ⟨⟨e₁⟩, -, -⟩ := two_cuts_of_forest hMGU
    (Located.of_presentationEquiv e (located_ofPairs _))
    (noSelectedRay_ofPairs h₁) (noSelectedRay_ofPairs h₃) H
  obtain ⟨E, hp, ⟨e₂⟩⟩ := exists_frozenContraction_ofPairs hMGU hnd hac hL
  obtain ⟨e₃⟩ := frozenContraction_congr hMGU (L := sitesUnion LA LB) ⟨e.symm⟩
  exact ⟨E, hp, ⟨(e₁.trans e₃).trans e₂⟩⟩

/-- **The wired cut of two lists of wires that are members**, at apart addresses, with all the wires
at distinct signed sites: a list of wires frozen at the two addresses, whose signed sites are the
free ends. The members give the tree of the cut, so no cycle. -/
theorem exists_wiredCut_ofPairs {A : Formula} {w w' : SequentVertex} {Γ Δ : Placement}
    (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ))) (hX : placed ((A, w) :: Γ) (ofPairs l₁))
    (hY : placed ((A.dual, w') :: Δ) (ofPairs l₃))
    (hnd : (pairEnds (l₁ ++ cutWirePairs A w w' ++ l₃)).Nodup) :
    ∃ E, (pairEnds E).Perm (freeEnds (l₁ ++ cutWirePairs A w w' ++ l₃)) ∧
      (wiredCut hMGU A w w' (ofPairs l₁) (ofPairs l₃)).PresentationEquivalent
        (freeze (sitesUnion (formulaSites A w) (formulaSites A w')) (ofPairs E)) := by
  obtain ⟨e⟩ := ofPairs_append_three l₁ (cutWirePairs A w w') l₃
  obtain ⟨T, hT⟩ := exists_placedTests (Γ ++ ([] ++ Δ))
  have ht := two_cuts_oneClassTree hMGU (Δ' := []) hap hX (placed_wiring hap) hY hT
  have hac : DependencyAcyclic (ofPairs (l₁ ++ cutWirePairs A w w' ++ l₃)) selectStable :=
    (DependencyAcyclic.presentationEquiv_iff e).mpr
      (DependencyAcyclic.left_of_disjointUnion ht.acyclic)
  obtain ⟨E, -, -, hp, ⟨x⟩⟩ :=
    exists_execution_ofPairs hMGU hnd ((finiteClasses_ofPairs_iff hnd).mpr hac)
  obtain ⟨c⟩ := exWiredCut_equiv hMGU hap hX hY
  obtain ⟨y⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable) e
  exact ⟨E, hp, ⟨c.symm.trans (freeze_presentationEquiv _ (y.symm.trans x))⟩⟩

end TwoCuts

end TranscendentalSyntax.MLL.LocalisedStellar
