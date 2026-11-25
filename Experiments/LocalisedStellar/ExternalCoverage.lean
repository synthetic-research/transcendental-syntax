import Experiments.LocalisedStellar.CanonicalIdentity
import Experiments.LocalisedStellar.FrozenWires

/-!
# The localised stellar model: external coverage is invariant under composition

A cut keeps the active rays at the sites that it does not consume, with their signs, in the
localised stellar model ((V0) in #58, C3), under the library's assumption on unification (`hMGU`).
So the leaves of a formula that is not cut at which a composite has its designated ray are those of
the member that holds the formula: external coverage is invariant under composition. Like the rest
of the model, this is an experimental alternative in the blueprint's sense (role X), not ES2022 as
printed; (c) stays the established reconstruction in the main library.

**What it defines and proves.**
- *The literals along the leaf routes* (`isNegativeRoute`): whether the literal of `C` at a leaf
  route is `Xᵢ^⊥`. The dual flips it (`isNegativeRoute_dual`), and it gives the sign of the leaf at
  every address (`isNegativeLeaf_route`, `leafSign_route`); the leaf sites are the addresses of the
  leaf routes (`formulaSites_iff_route`).
- *The rays at a site* (`HasSiteRay Φ s ℓ`, `LocalisedStellar.FrozenWires`: an active ray of sign
  `s` at the site `ℓ`). A located constellation has them at its sites (`HasSiteRay.mem`), a union
  those of its two sides (`hasSiteRay_disjointUnion`); freezing at `L` keeps those off `L` and
  leaves none at `L` (`hasSiteRay_freeze`); a contraction has no new one, for any selection
  (`HasSiteRay.of_contracted`).
- *The frozen contraction* (`hasSiteRay_frozenContraction`, `hasSiteRay_frozenCut`). At a site, the
  frozen contraction at `L` of a located constellation has a ray of a given sign exactly when the
  constellation has one and the site is not in `L`, if the links at `L` are a solvable forest: a ray
  off `L` then survives (`HasSiteRay.contracted`). Two members at a cut are such a forest
  (`cut_solvableForest`), so for the frozen cut of members there is no condition
  (`hasSiteRay_memberCut`).
- *The wired cut* (`hasSiteRay_wiredCut`). For members `X` of `⊢ A, Γ` and `Y` of `⊢ A^⊥, Δ`, all
  the addresses apart, the composite has a ray of a given sign at a site exactly when `X` or `Y` has
  one and the site is not at the interface. At a site of `Γ` the rays are `X`'s, at a site of `Δ`
  they are `Y`'s. The wiring contributes none: all its sites are consumed.
  ```lean
  theorem hasSiteRay_wiredCut_left
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      {A : Formula} {w w' : SequentVertex} {Γ Δ : Placement} {s : Bool} {ℓ : StableSite}
      (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ))) {X Y : RawConstellation signature}
      (hX : placed ((A, w) :: Γ) X) (hY : placed ((A.dual, w') :: Δ) Y) (hℓ : placedSites Γ ℓ) :
      HasSiteRay (wiredCut hMGU A w w' X Y) s ℓ ↔ HasSiteRay X s ℓ
  ```
  and `hasSiteRay_wiredCut_right` at a site of `Δ`, with `Y`'s rays.
- *Coverage* (`leafCoverage C w Φ`): the leaf routes `π` of `C` at whose leaf `Φ` has the designated
  ray, the one of the members' sign. For `f : A → B` and `g : B → C`, the composite covers the
  leaves of `C` that `g` covers and the leaves of `A^⊥` that `f` covers (`leafCoverage_output`,
  `leafCoverage_input`), as sets of routes.
- *The canonical identity covers every leaf* of `C` and of `C^⊥` (`leafCoverage_etaWires_left`,
  `leafCoverage_etaWires_right`), and its active rays are those of its wires, one of the members'
  sign at each leaf (`hasSiteRay_etaWires`, with `mem_wires_iff_route`, `hasSiteRay_ofPairs` and
  `hasSiteRay_oneLinkingVehicle`).
- *The equality and relocations* (`hasSiteRay_plainSite`, `hasSiteRay_relocate`): the equality up to
  the sites of plain rays keeps the active rays, by sign and site, and a relocation moves them with
  their sites.
The equalities are `↔` of `HasSiteRay`, for each sign and site, and `=` of sets of routes.

**What it does not say.** Nothing about how many rays a site has, or in which star. The statements
are for each sign, so rays of the tests' sign at the entries that are not cut are inherited too.
For the frozen contraction of a general located constellation, a ray off `L` survives only with the
solvable forest (`survival_needs_solvable`, `LocalisedStellar.ContractionCounterexamples`); members
at a cut always have one. Freezing is the model's operation, not ES2022's. The closest precedent is
Girard's explicit forms (Transcendental syntax I, revised 2016, §2.4), which replace residual
colours by uncoloured duplicates: there for the residues of all correct diagrams, with one duplicate
for each colour, here only for what the saturated classes leave, with the site kept and the sign
dropped. With them Girard states the Church–Rosser property for several cuts and anticipates the
compositionality of cut (§4.2). The model realises that programme locally: it is neither the
explicit-form construction nor ES2022's semantics, and it is not a proof of the result that Eng and
Seiller state and omit (a ∗-autonomous category of conducts and vehicles, ES2020, p. 17).

**The proof** (#58 issuecomment-7132880741). The rays of a contraction are instances of rays with no
partner at a free port of their class (`freeRayExecution_rayRef_of_contracted`), and a ray with no
partner lies at a free port of the class of its star, if the links are a solvable forest
(`contracted_rayRef_of_free`, `LocalisedStellar.ForestContraction`). Two members at a cut and a test
of the conclusion make a one-class tree (`cut_oneClassTree`, `LocalisedStellar.CutTrees`), so a
solvable forest (`solvableForest_of_oneClassTree`). The wired cut is two frozen cuts of members
(`cut_closure`), and the wiring's sites are all at the interface. The canonical identity's rays are
read off its wires, leaf route by leaf route.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the library's ray-injective execution, under `hMGU`, and the contraction of solvable
  forests.
- Item 2 [H4]: located rays.
- Items 4–9 [H1–H4]: the membership of placements, and the one-class tree of a cut.
- Item 10: the polarised cut wiring and the canonical identity.
Item 3 (the selection) is any, or the colours of the frozen sites.

**Changes from the research proofs.** `cut_solvableForest` and `hasSiteRay_memberCut` ask the
configuration `(A, w) :: (Γ ++ Δ)` to be apart, where the probe asks it of the two placements and of
`Γ ++ Δ`, as `cut_closure` does (`LocalisedStellar.FrozenCut`); the two are equivalent. The
probe's bookkeeping of the apart sites of a cut (`CutInterface`, `cutInterface`,
`apart_of_snd_sublist`) gives way to the library's `formulaSites_apart_placed` and
`placedSites_append_apart`, its `placedApart_of_snd_perm` to `placedApart_of_addresses`, and its
`freeze_rayRef`, `freezeRay_siteRay_of_not` and `freezeRay_plain` to `exists_rayRef_of_freeze` and
`freezeRay_of_not_selected`. `isNegativeRoute` is the probe's `litNeg`, and the right context of the
wired cut is `Δ`, the probe's `Δ₀`. The probe's `wires_route` and `not_formulaSites_left` and
`_right` are steps of the proofs here. Otherwise the statements are the probes'.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** Admissibility, which asks for the designated rays and no other active ones
(`LocalisedStellar.Admissibility`). The coverage forms of the invariance under the equality and
relocations (the probe's `leafCoverage_plainSite` and `leafCoverage_relocate`) are not ported;
`leafCoverage_iff_starPartition` is in `LocalisedStellar.MemberCount`, which needs it, and
`hasSiteRay_exWiredCut` stays on the research branch. Statements
of the research probes `Probe/ExternalCoverage.lean`, `Probe/CutWiringMembership.lean` (the literals
along the routes), `Probe/AdmissibleMorphisms.lean` (`formulaSites_iff_route`),
`Probe/NoIdentity.lean` (the coverage of the canonical identity) and
`Probe/AdmissibleFixedPoints.lean` (its rays), of branch `research/c3-v0-formula-associativity`,
unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The literals along the leaf routes -/

section Routes

/-- **Whether the literal of `C` at the leaf route `π` is negative** (`Xᵢ^⊥`). -/
def isNegativeRoute : Formula → List Branch → Bool
  | .atom _, _ => false
  | .negAtom _, _ => true
  | .tensor a b, π =>
      match π with
      | .left :: π => isNegativeRoute a π
      | .right :: π => isNegativeRoute b π
      | [] => false
  | .par a b, π =>
      match π with
      | .left :: π => isNegativeRoute a π
      | .right :: π => isNegativeRoute b π
      | [] => false

/-- **At a leaf route, the dual's literal has the opposite sign.** -/
theorem isNegativeRoute_dual : ∀ (C : Formula) {π : List Branch}, π ∈ C.leafRoutes →
    isNegativeRoute C.dual π = !isNegativeRoute C π
  | .atom _, _, _ => rfl
  | .negAtom _, _, _ => rfl
  | .tensor a b, π, h => by
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map] at h
      rcases h with ⟨π', h', rfl⟩ | ⟨π', h', rfl⟩
      · exact isNegativeRoute_dual a h'
      · exact isNegativeRoute_dual b h'
  | .par a b, π, h => by
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map] at h
      rcases h with ⟨π', h', rfl⟩ | ⟨π', h', rfl⟩
      · exact isNegativeRoute_dual a h'
      · exact isNegativeRoute_dual b h'

/-- **The negative leaves of a formula, along its leaf routes**, at every address. -/
theorem isNegativeLeaf_route : ∀ (C : Formula) (w : SequentVertex) {π : List Branch},
    π ∈ C.leafRoutes → isNegativeLeaf C w (.address (w.1, w.2 ++ π)) = isNegativeRoute C π
  | .atom _, _, _, _ => rfl
  | .negAtom _, w, π, h => by
      simp only [Formula.leafRoutes, List.mem_singleton] at h
      subst h
      simp only [isNegativeLeaf, isNegativeRoute, List.append_nil, decide_true]
  | .tensor a b, w, π, h => by
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map] at h
      rcases h with ⟨π', h', rfl⟩ | ⟨π', h', rfl⟩
      · have ha := isNegativeLeaf_route a (child w .left) h'
        have hb : isNegativeLeaf b (child w .right)
            (.address (w.1, w.2 ++ (Branch.left :: π'))) = false :=
          isNegativeLeaf_of_not_formulaSites b _ _ fun h'' =>
            apart_children w _ ⟨π', by simp [child]⟩ (formulaSites_below b _ h'')
        simp only [child, List.append_assoc, List.cons_append, List.nil_append] at ha
        simp only [isNegativeLeaf, hb, Bool.or_false, isNegativeRoute]
        exact ha
      · have hb := isNegativeLeaf_route b (child w .right) h'
        have ha : isNegativeLeaf a (child w .left)
            (.address (w.1, w.2 ++ (Branch.right :: π'))) = false :=
          isNegativeLeaf_of_not_formulaSites a _ _ fun h'' =>
            apart_children w _ (formulaSites_below a _ h'') ⟨π', by simp [child]⟩
        simp only [child, List.append_assoc, List.cons_append, List.nil_append] at hb
        simp only [isNegativeLeaf, ha, Bool.false_or, isNegativeRoute]
        exact hb
  | .par a b, w, π, h => by
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map] at h
      rcases h with ⟨π', h', rfl⟩ | ⟨π', h', rfl⟩
      · have ha := isNegativeLeaf_route a (child w .left) h'
        have hb : isNegativeLeaf b (child w .right)
            (.address (w.1, w.2 ++ (Branch.left :: π'))) = false :=
          isNegativeLeaf_of_not_formulaSites b _ _ fun h'' =>
            apart_children w _ ⟨π', by simp [child]⟩ (formulaSites_below b _ h'')
        simp only [child, List.append_assoc, List.cons_append, List.nil_append] at ha
        simp only [isNegativeLeaf, hb, Bool.or_false, isNegativeRoute]
        exact ha
      · have hb := isNegativeLeaf_route b (child w .right) h'
        have ha : isNegativeLeaf a (child w .left)
            (.address (w.1, w.2 ++ (Branch.right :: π'))) = false :=
          isNegativeLeaf_of_not_formulaSites a _ _ fun h'' =>
            apart_children w _ (formulaSites_below a _ h'') ⟨π', by simp [child]⟩
        simp only [child, List.append_assoc, List.cons_append, List.nil_append] at hb
        simp only [isNegativeLeaf, ha, Bool.false_or, isNegativeRoute]
        exact hb

/-- **The sign of a leaf is its route's**, at every address. -/
theorem leafSign_route (C : Formula) (w : SequentVertex) {π : List Branch}
    (h : π ∈ C.leafRoutes) : leafSign C w (.address (w.1, w.2 ++ π)) = !isNegativeRoute C π := by
  rw [leafSign, isNegativeLeaf_route C w h]

/-- **The leaf sites of a formula** are the addresses of its leaf routes. -/
theorem formulaSites_iff_route : ∀ (C : Formula) (w : SequentVertex) {ℓ : StableSite},
    formulaSites C w ℓ ↔ ∃ π ∈ C.leafRoutes, ℓ = .address (w.1, w.2 ++ π)
  | .atom _, w, ℓ => ⟨fun (h : ℓ = _) => ⟨[], List.mem_singleton.mpr rfl, by simpa using h⟩,
      fun ⟨π, hπ, e⟩ => by
        rw [List.mem_singleton.mp hπ] at e
        show ℓ = _
        simpa using e⟩
  | .negAtom _, w, ℓ => ⟨fun (h : ℓ = _) => ⟨[], List.mem_singleton.mpr rfl, by simpa using h⟩,
      fun ⟨π, hπ, e⟩ => by
        rw [List.mem_singleton.mp hπ] at e
        show ℓ = _
        simpa using e⟩
  | .tensor a b, w, ℓ => by
      show (formulaSites a _ ℓ ∨ formulaSites b _ ℓ) ↔ _
      rw [formulaSites_iff_route a, formulaSites_iff_route b]
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨π, hπ, e⟩ | ⟨π, hπ, e⟩)
        · exact ⟨.left :: π, .inl ⟨π, hπ, rfl⟩, by simpa [child] using e⟩
        · exact ⟨.right :: π, .inr ⟨π, hπ, rfl⟩, by simpa [child] using e⟩
      · rintro ⟨π, ⟨π', hπ', rfl⟩ | ⟨π', hπ', rfl⟩, e⟩
        · exact .inl ⟨π', hπ', by simpa [child] using e⟩
        · exact .inr ⟨π', hπ', by simpa [child] using e⟩
  | .par a b, w, ℓ => by
      show (formulaSites a _ ℓ ∨ formulaSites b _ ℓ) ↔ _
      rw [formulaSites_iff_route a, formulaSites_iff_route b]
      simp only [Formula.leafRoutes, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨π, hπ, e⟩ | ⟨π, hπ, e⟩)
        · exact ⟨.left :: π, .inl ⟨π, hπ, rfl⟩, by simpa [child] using e⟩
        · exact ⟨.right :: π, .inr ⟨π, hπ, rfl⟩, by simpa [child] using e⟩
      · rintro ⟨π, ⟨π', hπ', rfl⟩ | ⟨π', hπ', rfl⟩, e⟩
        · exact .inl ⟨π', hπ', by simpa [child] using e⟩
        · exact .inr ⟨π', hπ', by simpa [child] using e⟩

end Routes

/-! ## The rays at a site, through unions and freezing -/

section Rays

variable {Φ Ψ : RawConstellation signature} {S L : StableSite → Prop} {s : Bool} {ℓ : StableSite}

/-- **A located constellation has rays at its sites only.** -/
theorem HasSiteRay.mem (h : HasSiteRay Φ s ℓ) (hΦ : Located S Φ) : S ℓ := by
  obtain ⟨k, p, t, h⟩ := h
  exact (hΦ.rayRef_siteRay h).2

/-- **The rays of a union are those of its two sides.** -/
theorem hasSiteRay_disjointUnion :
    HasSiteRay (Φ.disjointUnion Ψ) s ℓ ↔ HasSiteRay Φ s ℓ ∨ HasSiteRay Ψ s ℓ := by
  constructor
  · rintro ⟨k, p, t, h⟩
    rw [RawConstellation.rayRef_disjointUnion] at h
    split at h
    · exact .inl ⟨_, _, _, h⟩
    · exact .inr ⟨_, _, _, h⟩
  · rintro (⟨k, p, t, h⟩ | ⟨k, p, t, h⟩)
    · exact ⟨2 * k, p, t, by rw [rayRef_disjointUnion_even]; exact h⟩
    · exact ⟨2 * k + 1, p, t, by
        rw [rayRef_disjointUnion_of_odd (by omega), show (2 * k + 1) / 2 = k by omega]
        exact h⟩

/-- **Freezing at `L` keeps the rays off `L`, and leaves none at `L`.** -/
theorem hasSiteRay_freeze (hΦ : Located S Φ) :
    HasSiteRay (freeze L Φ) s ℓ ↔ HasSiteRay Φ s ℓ ∧ ¬ L ℓ := by
  constructor
  · rintro ⟨k, p, t, h⟩
    obtain ⟨x, hx, he⟩ := exists_rayRef_of_freeze h
    rcases hΦ k p x hx with ⟨b, ℓ', t', -, ht', rfl⟩ | hp
    · by_cases hL : L ℓ'
      · rw [freezeRay_siteRay ht' hL] at he
        exact (siteRay_not_plain (he ▸ plainTerm_unaryApp ht')).elim
      · rw [freezeRay_of_not_selected (mt (hasSelectedColour_siteRay_iff ht').mp hL)] at he
        obtain ⟨rfl, rfl, -⟩ := siteRay_inj he
        exact ⟨⟨k, p, t', hx⟩, hL⟩
    · rw [freezeRay_of_not_selected (PlainTerm.not_hasSelectedColour hp)] at he
      exact (siteRay_not_plain (he ▸ hp)).elim
  · rintro ⟨⟨k, p, t, h⟩, hL⟩
    have ht : PlainTerm t := (hΦ.rayRef_siteRay h).1
    refine ⟨k, p, t, ?_⟩
    rw [freeze, RawConstellation.rayRef_mapRays, h]
    exact congrArg some (freezeRay_of_not_selected (mt (hasSelectedColour_siteRay_iff ht).mp hL))

end Rays

/-! ## The rays of a contraction and of a frozen cut -/

section Contraction

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {R X Y : RawConstellation signature} {S S' L : StableSite → Prop} {B : Bool → Nat → Prop}
  {N : Nat} {s : Bool} {ℓ : StableSite}

/-- **A contraction has no new active ray**, for any selection: its rays are plain instances of
rays of the constellation. -/
theorem HasSiteRay.of_contracted (hR : Located S R) (h : HasSiteRay (contracted hMGU R B) s ℓ) :
    HasSiteRay R s ℓ := by
  obtain ⟨k, p, t, h⟩ := h
  obtain ⟨x, α, hα, hx, he⟩ := freeRayExecution_rayRef_of_contracted hMGU h
  obtain ⟨d, q, -, -, rfl⟩ := freeRayExecution_rayRef_iff.mp hx
  have hr := rayRef_freeRayRef d q
  rcases hR _ _ _ hr with ⟨b, ℓ', t', -, -, e⟩ | hp
  · rw [e] at he hr
    obtain ⟨rfl, rfl, -⟩ := siteRay_inj (he : siteRay s ℓ t = siteRay b ℓ' (Term.subst α t'))
    exact ⟨_, _, _, hr⟩
  · exact (siteRay_not_plain (he ▸ hp.subst_closed α hα)).elim

/-- **An active ray off the contracted sites survives**, when the links at those sites are a
solvable forest: the ray has no partner for the selection, and its star lies in a class of the
forest. -/
theorem HasSiteRay.contracted (hR : Located S R) (H : SolvableForest R (siteColours L) N)
    (hℓ : ¬ L ℓ) (h : HasSiteRay R s ℓ) : HasSiteRay (contracted hMGU R (siteColours L)) s ℓ := by
  obtain ⟨k, p, t, h⟩ := h
  have ht : PlainTerm t := (hR.rayRef_siteRay h).1
  obtain ⟨d, q, -, -, hray⟩ := contracted_rayRef_of_free hMGU H (a := (k, p)) h
    fun _ _ _ hd => hℓ ((hasSelectedColour_siteRay_iff ht).mp hd.1)
  exact ⟨_, _, _, hray⟩

/-- **The rays of a frozen contraction**: at a site, the frozen contraction at `L` has a ray of a
given sign exactly when the constellation has one and the site is not in `L`, when the links at `L`
are a solvable forest. -/
theorem hasSiteRay_frozenContraction (hR : Located S R) (H : SolvableForest R (siteColours L) N) :
    HasSiteRay (frozenContraction hMGU L R) s ℓ ↔ HasSiteRay R s ℓ ∧ ¬ L ℓ := by
  rw [show frozenContraction hMGU L R = freeze L (contracted hMGU R (siteColours L)) from rfl,
    hasSiteRay_freeze (contracted_located hMGU hR)]
  exact ⟨fun h => ⟨h.1.of_contracted hMGU hR, h.2⟩, fun h => ⟨h.1.contracted hMGU hR H h.2, h.2⟩⟩

/-- **The rays of a frozen cut** of `X` and `Y` at `L`, when the links at `L` are a solvable
forest. -/
theorem hasSiteRay_frozenCut (hX : Located S X) (hY : Located S' Y)
    (H : SolvableForest (X.disjointUnion Y) (siteColours L) N) :
    HasSiteRay (frozenCut hMGU L X Y) s ℓ ↔ (HasSiteRay X s ℓ ∨ HasSiteRay Y s ℓ) ∧ ¬ L ℓ := by
  rw [hasSiteRay_frozenContraction hMGU (Located.disjointUnion hX hY) H, hasSiteRay_disjointUnion]

end Contraction

/-! ## The rays of a cut of members, and of the wired cut -/

section Members

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w w' : SequentVertex} {Γ Δ : Placement} {s : Bool} {ℓ : StableSite}

include hMGU in
/-- **Two members at a cut are a solvable forest** for the colours of the cut's sites, from the
one-class tree of the cut with a test of the conclusion. -/
theorem cut_solvableForest (hap : PlacedApart ((A, w) :: (Γ ++ Δ)))
    {Φ Ψ : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) :
    ∃ N, SolvableForest (Φ.disjointUnion Ψ) (siteColours (formulaSites A w)) N := by
  obtain ⟨T, hT⟩ := exists_placedTests (Γ ++ Δ)
  exact solvableForest_of_oneClassTree (cut_oneClassTree hMGU hap hΦ hΨ hT)

/-- **The rays of the frozen cut of two members**: it has a ray of a given sign at a site exactly
when one of them has and the site is not one of the cut formula's. -/
theorem hasSiteRay_memberCut (hap : PlacedApart ((A, w) :: (Γ ++ Δ)))
    {Φ Ψ : RawConstellation signature} (hΦ : placed ((A, w) :: Γ) Φ)
    (hΨ : placed ((A.dual, w) :: Δ) Ψ) :
    HasSiteRay (frozenCut hMGU (formulaSites A w) Φ Ψ) s ℓ ↔
      (HasSiteRay Φ s ℓ ∨ HasSiteRay Ψ s ℓ) ∧ ¬ formulaSites A w ℓ := by
  obtain ⟨N, H⟩ := cut_solvableForest hMGU hap hΦ hΨ
  exact hasSiteRay_frozenCut hMGU hΦ.1.2 hΨ.1.2 H

/-- **The rays of the wired cut of two members**: it has a ray of a given sign at a site exactly
when one of them has and the site is not at the interface. The wiring contributes none: all of its
sites are consumed. -/
theorem hasSiteRay_wiredCut (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ)))
    {X Y : RawConstellation signature} (hX : placed ((A, w) :: Γ) X)
    (hY : placed ((A.dual, w') :: Δ) Y) :
    HasSiteRay (wiredCut hMGU A w w' X Y) s ℓ ↔
      (HasSiteRay X s ℓ ∨ HasSiteRay Y s ℓ) ∧ ¬ (formulaSites A w ℓ ∨ formulaSites A w' ℓ) := by
  have hK : placed [(A.dual, w), (A, w')] (wiring A w w') := placed_wiring hap
  have hap₁ : PlacedApart ((A, w) :: (Γ ++ [(A, w')])) := placedApart_of_addresses hap
  have hap₂ : PlacedApart ((A, w') :: (Γ ++ Δ)) := placedApart_of_addresses hap
  have hM : placed ((A, w') :: Γ) (frozenCut hMGU (formulaSites A w) X (wiring A w w')) :=
    placed_perm (List.perm_append_singleton (A, w') Γ) (cut_closure hMGU hap₁ hX hK)
  have h₁ := hasSiteRay_memberCut hMGU (s := s) (ℓ := ℓ) hap₁ hX hK
  have h₂ := hasSiteRay_memberCut hMGU (s := s) (ℓ := ℓ) hap₂ hM hY
  have aΔ : Apart (formulaSites A w) (placedSites Δ) := formulaSites_apart_placed fun d hd =>
    hap.head d (List.mem_cons_of_mem _ (List.mem_append_right _ hd))
  -- the wiring's sites, and `Y`'s
  have kK : HasSiteRay (wiring A w w') s ℓ → formulaSites A w ℓ ∨ formulaSites A w' ℓ := fun h => by
    have := h.mem hK.1.2
    rw [placedSites_cons, placedSites_cons, formulaSites_dual] at this
    rcases this with h | h | ⟨c, hc, -⟩
    · exact .inl h
    · exact .inr h
    · exact absurd hc List.not_mem_nil
  have kY : HasSiteRay Y s ℓ → formulaSites A w' ℓ ∨ placedSites Δ ℓ := fun h => by
    have := h.mem hY.1.2
    rwa [placedSites_cons, formulaSites_dual] at this
  show HasSiteRay (frozenCut hMGU (formulaSites A w')
    (frozenCut hMGU (formulaSites A w) X (wiring A w w')) Y) s ℓ ↔ _
  rw [h₂, h₁]
  constructor
  · rintro ⟨⟨hX' | hK', hw⟩ | hY', hw'⟩
    · exact ⟨.inl hX', fun h => h.elim hw hw'⟩
    · exact ((kK hK').elim hw hw').elim
    · exact ⟨.inr hY', fun h => h.elim
        (fun hw => (kY hY').elim hw' fun hΔ => aΔ ℓ hw hΔ) hw'⟩
  · rintro ⟨hX' | hY', hn⟩
    · exact ⟨.inl ⟨.inl hX', fun h => hn (.inl h)⟩, fun h => hn (.inr h)⟩
    · exact ⟨.inr hY', fun h => hn (.inr h)⟩

/-- **At a site of the left context**, the wired cut has the rays of the left member. -/
theorem hasSiteRay_wiredCut_left (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ)))
    {X Y : RawConstellation signature} (hX : placed ((A, w) :: Γ) X)
    (hY : placed ((A.dual, w') :: Δ) Y) (hℓ : placedSites Γ ℓ) :
    HasSiteRay (wiredCut hMGU A w w' X Y) s ℓ ↔ HasSiteRay X s ℓ := by
  have aΓ : Apart (formulaSites A w) (placedSites Γ) := formulaSites_apart_placed fun d hd =>
    hap.head d (List.mem_cons_of_mem _ (List.mem_append_left _ hd))
  have bΓ : Apart (formulaSites A w') (placedSites Γ) := formulaSites_apart_placed fun d hd =>
    hap.tail.head d (List.mem_append_left _ hd)
  have ΓΔ : Apart (placedSites Γ) (placedSites Δ) := placedSites_append_apart hap.tail.tail
  rw [hasSiteRay_wiredCut hMGU hap hX hY]
  refine ⟨fun h => h.1.resolve_right fun hY' => ?_,
    fun h => ⟨.inl h, fun h' => h'.elim (fun h' => aΓ ℓ h' hℓ) (fun h' => bΓ ℓ h' hℓ)⟩⟩
  have := hY'.mem hY.1.2
  rw [placedSites_cons, formulaSites_dual] at this
  exact this.elim (fun h' => bΓ ℓ h' hℓ) (fun h' => ΓΔ ℓ hℓ h')

/-- **At a site of the right context**, the wired cut has the rays of the right member. -/
theorem hasSiteRay_wiredCut_right (hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ)))
    {X Y : RawConstellation signature} (hX : placed ((A, w) :: Γ) X)
    (hY : placed ((A.dual, w') :: Δ) Y) (hℓ : placedSites Δ ℓ) :
    HasSiteRay (wiredCut hMGU A w w' X Y) s ℓ ↔ HasSiteRay Y s ℓ := by
  have aΔ : Apart (formulaSites A w) (placedSites Δ) := formulaSites_apart_placed fun d hd =>
    hap.head d (List.mem_cons_of_mem _ (List.mem_append_right _ hd))
  have bΔ : Apart (formulaSites A w') (placedSites Δ) := formulaSites_apart_placed fun d hd =>
    hap.tail.head d (List.mem_append_right _ hd)
  have ΓΔ : Apart (placedSites Γ) (placedSites Δ) := placedSites_append_apart hap.tail.tail
  rw [hasSiteRay_wiredCut hMGU hap hX hY]
  refine ⟨fun h => h.1.resolve_left fun hX' => ?_,
    fun h => ⟨.inr h, fun h' => h'.elim (fun h' => aΔ ℓ h' hℓ) (fun h' => bΔ ℓ h' hℓ)⟩⟩
  have := hX'.mem hX.1.2
  rw [placedSites_cons] at this
  exact this.elim (fun h' => aΔ ℓ h' hℓ) (fun h' => ΓΔ ℓ h' hℓ)

end Members

/-! ## Coverage -/

section Coverage

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {a b b' c : SequentVertex} {f g : RawConstellation signature}

/-- **The coverage** of the formula `C` at `w` by `Φ`: the leaf routes `π` of `C` at whose leaf
`(w, π)` the constellation has a *designated* ray, of the members' sign of the leaf. A set of leaf
routes, so independent of the address. -/
def leafCoverage (C : Formula) (w : SequentVertex) (Φ : RawConstellation signature) :
    List Branch → Prop :=
  fun π => π ∈ C.leafRoutes ∧ HasSiteRay Φ (!isNegativeRoute C π) (.address (w.1, w.2 ++ π))

/-- **The output**: the composite `A → C` of `f : A → B` and `g : B → C` covers the same leaves of
`C` as `g`, an equality of sets of routes. -/
theorem leafCoverage_output (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) :
    leafCoverage C c (wiredCut hMGU B b b' f g) = leafCoverage C c g := by
  have hap' : PlacedApart ((B, b) :: (B, b') :: ([(A.dual, a)] ++ [(C, c)])) :=
    placedApart_of_addresses hap
  have hf' : placed ((B, b) :: [(A.dual, a)]) f := placed_perm (List.Perm.swap _ _ _) hf.mem
  exact funext fun π => propext (and_congr_right fun hπ =>
    hasSiteRay_wiredCut_right hMGU hap' hf' hg.mem
      ⟨(C, c), List.mem_singleton.mpr rfl, formulaSites_of_route C c hπ⟩)

/-- **The input**: it covers the same leaves of `A^⊥` as `f`. -/
theorem leafCoverage_input (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) :
    leafCoverage A.dual a (wiredCut hMGU B b b' f g) = leafCoverage A.dual a f := by
  have hap' : PlacedApart ((B, b) :: (B, b') :: ([(A.dual, a)] ++ [(C, c)])) :=
    placedApart_of_addresses hap
  have hf' : placed ((B, b) :: [(A.dual, a)]) f := placed_perm (List.Perm.swap _ _ _) hf.mem
  exact funext fun π => propext (and_congr_right fun hπ =>
    hasSiteRay_wiredCut_left hMGU hap' hf' hg.mem
      ⟨(A.dual, a), List.mem_singleton.mpr rfl, formulaSites_of_route A.dual a hπ⟩)

end Coverage

/-! ## What does not see presentations or relocations -/

section Invariance

variable {Φ Φ' : RawConstellation signature} {S : StableSite → Prop} {s : Bool} {ℓ : StableSite}

/-- **The equality up to the sites of plain rays keeps the active rays**: their sites and signs. -/
theorem hasSiteRay_plainSite (h : PlainSiteEquivalent Φ Φ') :
    HasSiteRay Φ s ℓ ↔ HasSiteRay Φ' s ℓ :=
  ⟨HasSiteRay.of_plainSite h, HasSiteRay.of_plainSite h.symm⟩

/-- **A relocation moves the active rays with their sites**, and keeps their signs. -/
theorem hasSiteRay_relocate (ρ : SiteRelocation) (hΦ : Located S Φ) :
    HasSiteRay (ρ.relocate Φ) s (ρ.map ℓ) ↔ HasSiteRay Φ s ℓ := by
  constructor
  · rintro ⟨k, p, t, h⟩
    have h' : (Φ.rayRef k p).map ρ.ray = some (siteRay s (ρ.map ℓ) t) :=
      (RawConstellation.rayRef_mapRays _ _ _ _).symm.trans h
    obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h'
    rcases hΦ k p x hx with ⟨b, ℓ', t', -, -, rfl⟩ | hp
    · rw [relocate_siteRay] at he
      obtain ⟨rfl, hℓ, -⟩ := siteRay_inj he
      rw [ρ.injective hℓ] at hx
      exact ⟨k, p, t', hx⟩
    · rw [ρ.ray_plain hp] at he
      exact (siteRay_not_plain (he ▸ hp)).elim
  · rintro ⟨k, p, t, h⟩
    refine ⟨k, p, t, ?_⟩
    have h' : (ρ.relocate Φ).rayRef k p = (Φ.rayRef k p).map ρ.ray :=
      RawConstellation.rayRef_mapRays _ _ _ _
    rw [h', h]
    exact congrArg some (relocate_siteRay ρ s ℓ t)

end Invariance

/-! ## The canonical identity covers every leaf -/

section Canonical

variable {C : Formula} {v v' : SequentVertex} {π : List Branch} {s : Bool} {ℓ : StableSite}

/-- **The wires of a formula** are one for each leaf route, from the positive literal to the
negative one. -/
theorem mem_wires_iff_route : ∀ (C : Formula) (v v' : SequentVertex)
    {e : SequentVertex × SequentVertex}, e ∈ wires C v v' ↔ ∃ π ∈ C.leafRoutes,
      e = if isNegativeRoute C π then ((v'.1, v'.2 ++ π), (v.1, v.2 ++ π))
        else ((v.1, v.2 ++ π), (v'.1, v'.2 ++ π))
  | .atom _, v, v', e => by simp [wires, Formula.leafRoutes, isNegativeRoute]
  | .negAtom _, v, v', e => by simp [wires, Formula.leafRoutes, isNegativeRoute]
  | .tensor a b, v, v', e => by
      simp only [wires, List.mem_append, mem_wires_iff_route a, mem_wires_iff_route b,
        Formula.leafRoutes, List.mem_map]
      constructor
      · rintro (⟨π, hπ, he⟩ | ⟨π, hπ, he⟩) <;>
          simp only [child, List.append_assoc, List.cons_append, List.nil_append] at he
        · exact ⟨.left :: π, .inl ⟨π, hπ, rfl⟩, he⟩
        · exact ⟨.right :: π, .inr ⟨π, hπ, rfl⟩, he⟩
      · rintro ⟨π, ⟨π', hπ', rfl⟩ | ⟨π', hπ', rfl⟩, he⟩
        · refine .inl ⟨π', hπ', ?_⟩
          simp only [child, List.append_assoc, List.cons_append, List.nil_append]
          exact he
        · refine .inr ⟨π', hπ', ?_⟩
          simp only [child, List.append_assoc, List.cons_append, List.nil_append]
          exact he
  | .par a b, v, v', e => by
      simp only [wires, List.mem_append, mem_wires_iff_route a, mem_wires_iff_route b,
        Formula.leafRoutes, List.mem_map]
      constructor
      · rintro (⟨π, hπ, he⟩ | ⟨π, hπ, he⟩) <;>
          simp only [child, List.append_assoc, List.cons_append, List.nil_append] at he
        · exact ⟨.left :: π, .inl ⟨π, hπ, rfl⟩, he⟩
        · exact ⟨.right :: π, .inr ⟨π, hπ, rfl⟩, he⟩
      · rintro ⟨π, ⟨π', hπ', rfl⟩ | ⟨π', hπ', rfl⟩, he⟩
        · refine .inl ⟨π', hπ', ?_⟩
          simp only [child, List.append_assoc, List.cons_append, List.nil_append]
          exact he
        · refine .inr ⟨π', hπ', ?_⟩
          simp only [child, List.append_assoc, List.cons_append, List.nil_append]
          exact he

/-- **The rays of a list of binary stars.** -/
theorem hasSiteRay_ofPairs {l : List (SignedSite × SignedSite)} {x : SignedSite}
    (h : x ∈ pairEnds l) : HasSiteRay (ofPairs l) x.1 x.2 := by
  obtain ⟨p, hp⟩ := List.getElem?_of_mem h
  exact ⟨p / 2, p % 2, X, rayRef_ofPairs_of_getElem? hp⟩

/-- **The two rays of a link of the polarised vehicle.** -/
theorem hasSiteRay_oneLinkingVehicle {L : Links} {e : SequentVertex × SequentVertex} (h : e ∈ L) :
    HasSiteRay (oneLinkingVehicle L) true (.address e.1) ∧
      HasSiteRay (oneLinkingVehicle L) false (.address e.2) := by
  rw [oneLinkingVehicle_eq_ofPairs]
  have hm : oneLinkPair e ∈ L.map oneLinkPair := List.mem_map_of_mem h
  exact ⟨hasSiteRay_ofPairs (mem_pairEnds.mpr ⟨_, hm, .inl rfl⟩),
    hasSiteRay_ofPairs (mem_pairEnds.mpr ⟨_, hm, .inr rfl⟩)⟩

/-- **The canonical identity of `⊢ C, C^⊥` covers every leaf of `C`.** -/
theorem leafCoverage_etaWires_left (hπ : π ∈ C.leafRoutes) :
    leafCoverage C v (etaWires C v v') π := by
  refine ⟨hπ, ?_⟩
  obtain ⟨h₁, h₂⟩ := hasSiteRay_oneLinkingVehicle
    ((mem_wires_iff_route C v v').mpr ⟨π, hπ, rfl⟩)
  cases h : isNegativeRoute C π
  · simp only [h] at h₁
    exact h₁
  · simp only [h] at h₂
    exact h₂

/-- **And every leaf of `C^⊥`.** -/
theorem leafCoverage_etaWires_right (hπ : π ∈ C.dual.leafRoutes) :
    leafCoverage C.dual v' (etaWires C v v') π := by
  refine ⟨hπ, ?_⟩
  have hπ' : π ∈ C.leafRoutes := by rwa [Formula.leafRoutes_dual] at hπ
  rw [isNegativeRoute_dual C hπ', Bool.not_not]
  obtain ⟨h₁, h₂⟩ := hasSiteRay_oneLinkingVehicle
    ((mem_wires_iff_route C v v').mpr ⟨π, hπ', rfl⟩)
  cases h : isNegativeRoute C π
  · simp only [h] at h₂
    exact h₂
  · simp only [h] at h₁
    exact h₁

/-- **The active rays of the canonical identity of `⊢ C, C^⊥`**: at the leaf of a route of `C`, one
of the members' sign at `C`'s address and one of the members' sign at `C^⊥`'s, and no other. -/
theorem hasSiteRay_etaWires : HasSiteRay (etaWires C v v') s ℓ ↔ ∃ π ∈ C.leafRoutes,
    (s = (!isNegativeRoute C π) ∧ ℓ = .address (v.1, v.2 ++ π)) ∨
      (s = isNegativeRoute C π ∧ ℓ = .address (v'.1, v'.2 ++ π)) := by
  constructor
  · rintro ⟨k, p, t, h⟩
    rw [etaWires_eq_ofPairs] at h
    obtain ⟨-, y, hy, e⟩ := rayRef_ofPairs_lt h
    obtain ⟨rfl, rfl, -⟩ := siteRay_inj (e : siteRay s ℓ t = siteRay y.1 y.2 X)
    obtain ⟨e₁, he₁, hye⟩ := mem_pairEnds.mp (List.mem_of_getElem? hy)
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp he₁
    obtain ⟨π, hπ, rfl⟩ := (mem_wires_iff_route C v v').mp he₂
    refine ⟨π, hπ, ?_⟩
    cases hl : isNegativeRoute C π <;> simp only [hl] at hye <;> rcases hye with rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
  · rintro ⟨π, hπ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (leafCoverage_etaWires_left hπ).2
    · have hπ' : π ∈ C.dual.leafRoutes := by rwa [Formula.leafRoutes_dual]
      have h := (leafCoverage_etaWires_right (C := C) (v := v) (v' := v') hπ').2
      rwa [isNegativeRoute_dual C hπ, Bool.not_not] at h

end Canonical

end TranscendentalSyntax.MLL.LocalisedStellar
