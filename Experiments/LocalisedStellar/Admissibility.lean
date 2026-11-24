import Experiments.LocalisedStellar.CutArrows
import Experiments.LocalisedStellar.ExternalCoverage

/-!
# The localised stellar model: admissible morphisms and arrows

Admissibility at a formula, admissible morphisms and admissible arrows, in the localised stellar
model ((V0) in #58, C3), under the library's assumption on unification (`hMGU`) wherever a composite
appears. A composite is admissible at an entry that is not cut if and only if the operand that has
the entry is, so the admissible morphisms and arrows are closed under the wired cut, and the
canonical identity is admissible. Like the rest of the model, this is an experimental alternative in
the blueprint's sense (role X), not ES2022 as printed; (c) stays the established reconstruction in
the main library.

**What it defines and proves.**
- *Admissibility at a formula* (`AdmissibleAt C w Φ`): at every leaf of `C` at `w`, `Φ` has the
  designated ray, of the members' sign, and no active ray of the other sign, the tests'. Plain rays
  are allowed. Equivalently, the sign profile of `C` in `Φ`, its leaf routes with the signs of the
  active rays there (`signProfile`), is the designated one (`designatedProfile`,
  `admissibleAt_iff_signProfile`); and at each leaf site of `C`, `Φ` has active rays of the leaf's
  sign and of no other (`admissibleAt_iff_leafSign`). The profile, so admissibility, does not see
  the equality up to the sites of plain rays or a relocation of the formula's subtree
  (`signProfile_plainSite`, `signProfile_relocate`, `admissibleAt_plainSite`,
  `admissibleAt_relocate`).
- *At the two premises of a connective* (`admissibleAt_children_iff`): admissibility at a tensor or
  a par is admissibility at its two premises, at the children, for the same constellation; the signs
  of the leaves are those of the premises (`leafSign_left`, `leafSign_right`). Admissibility sees
  only the active rays at the formula's sites (`admissibleAt_congr`), and a member of a placement
  has none below an address apart from its own (`no_siteRay_of_apart`).
- *At the entries that are not cut* (`admissibleAt_wiredCut_left`, `admissibleAt_wiredCut_right`):
  the wired cut of two members is admissible at an entry of one of them if and only if that member
  is. Every statement below on the admissibility of composites follows.
  ```lean
  theorem admissibleAt_wiredCut_right
      (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
      {A : Formula} {w v : SequentVertex} {Γ Δ : Placement} {f g : RawConstellation signature}
      (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ))) (hf : placed ((A, w) :: Γ) f)
      (hg : placed ((A.dual, v) :: Δ) g) {c : Formula × SequentVertex} (hc : c ∈ Δ) :
      AdmissibleAt c.1 c.2 (wiredCut hMGU A w v f g) ↔ AdmissibleAt c.1 c.2 g
  ```
- *Admissible morphisms* (`IsAdmissible`): morphisms `A → B` admissible at their input `A^⊥` and at
  their output `B`. The composite of two morphisms is admissible if and only if the first is
  admissible at its input and the second at its output, nothing being asked at the interface
  (`isAdmissible_wiredCut_iff`, from `admissibleAt_input` and `admissibleAt_output`), so the
  admissible morphisms are closed under composition (`IsAdmissible.comp`). At its output the
  composite has active rays of the signs that the second morphism has there, and at its input of
  those that the first has (`signProfile_output`, `signProfile_input`).
- *Admissible arrows* (`IsAdmissibleArrow`): arrows admissible at every entry. The composite of two
  arrows is one if and only if the two are admissible at the entries that are not cut
  (`isAdmissibleArrow_comp_iff`), so admissible arrows compose (`IsAdmissibleArrow.comp`); they do
  not see the order of their entries (`IsAdmissibleArrow.perm`).
- *Equality and relocation.* Admissible arrows respect the equality up to the sites of plain rays,
  and a relocation that moves the entries moves them (`IsAdmissibleArrow.congr`,
  `IsAdmissibleArrow.relocate`). With two entries they are the admissible morphisms
  (`isAdmissible_iff_isAdmissibleArrow`), and the same holds of these (`IsAdmissible.congr`,
  `IsAdmissible.relocate`).
- *The canonical identity* (`LocalisedStellar.CanonicalIdentity`) is admissible at both its formulas
  (`admissibleAt_etaWires_left`, `admissibleAt_etaWires_right`), so an admissible morphism `B → B`
  (`canonicalIdentity_isAdmissible`) and an admissible arrow (`etaWires_isAdmissibleArrow`), at any
  two apart addresses: the admissible morphisms have one at every object.
The equalities are `↔` of propositions.

**What it does not say.** Admissibility is a condition on the signs of the active rays at the
leaves: not on their number, their payloads or their stars, and not provability. Nothing is asked at
the cut entries. No category is claimed here: the canonical identity is not an identity for all
morphisms (`identity_law_fails_morphism`, `LocalisedStellar.IdentityFailures`), and no identity law
is stated here; the category of the admissible morphisms, at the root addresses, is in
`LocalisedStellar.AdmissibleCategory`. It is not the `Admissible` of the composites of the main
library's `LocatedComposition`.

**The proof** (#58 issuecomment-7134282713 and issuecomment-7135824748). The rays at the sites that
a cut does not consume are those of the operand that holds the site, for each sign
(`hasSiteRay_wiredCut_left`, `hasSiteRay_wiredCut_right`, `LocalisedStellar.ExternalCoverage`), with
no further argument on the execution. The canonical identity's rays are those of its wires, one of
the members' sign at each leaf (`hasSiteRay_etaWires`), and two leaves below apart addresses are
distinct (`address_ne_of_apart`, `route_eq_of_address`).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.ExternalCoverage`, through its theorems on the wired cut and the canonical
identity.

**Changes from the research proofs.** The probe proves `admissibleAt_output` and
`admissibleAt_input` through the sign profiles of a composite (its `signProfile_output` and
`signProfile_input`); here they are the cases of `admissibleAt_wiredCut_right` and
`admissibleAt_wiredCut_left` at one entry, so that the admissibility of composites is stated once,
and the profiles of composites are cases of `hasSiteRay_wiredCut_right` and `_left` too. Otherwise
the statements are the probes', with
`hMGU` first in those on morphisms (`admissibleAt_output`, `admissibleAt_input`,
`isAdmissible_wiredCut_iff`, `IsAdmissible.comp`). `IsAdmissible.congr` and `IsAdmissible.relocate`
are the two-entry cases of `IsAdmissibleArrow.congr` and `IsAdmissibleArrow.relocate`, where the
probe proves them on their own. `admissibleAt_children_iff` states once the probes'
`admissibleAt_par_iff` and `admissibleAt_tensor_iff`, and `admissibleAt_congr` and
`no_siteRay_of_apart` are those of the probe of derivations; `leafSign_left` and `leafSign_right`
are the multiplicative probe's.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.

**Not here.** The unit laws, which the canonical identity satisfies exactly at the admissible
entries, are in `LocalisedStellar.UnitLaws`, and which objects have identities in
`LocalisedStellar.IdentityCriterion`, and the category of the admissible morphisms in
`LocalisedStellar.AdmissibleCategory`. `isAdmissible_iff_placedSign` stays on the research branch.
Statements of the research probes `Probe/AdmissibleMorphisms.lean`,
`Probe/AdmissibleFixedPoints.lean` (the canonical identity), `Probe/PolycategoryArrows.lean`
(admissible arrows), `Probe/MultiplicativeTensor.lean` (the signs of the leaves) and
`Probe/CutDerivations.lean` (`admissibleAt_congr`, `no_siteRay_of_apart`), of branch
`research/c3-v0-formula-associativity`, unchanged.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Admissibility at a formula -/

section At

variable {C : Formula} {w w' : SequentVertex} {Φ Φ' : RawConstellation signature}

/-- **The sign profile** of the formula `C` at `w` in `Φ`: the leaf routes of `C`, each with the
signs of the active rays of `Φ` at the leaf. A relation between routes of `C` and signs, so
independent of the address. -/
def signProfile (C : Formula) (w : SequentVertex) (Φ : RawConstellation signature) :
    List Branch → Bool → Prop :=
  fun π s => π ∈ C.leafRoutes ∧ HasSiteRay Φ s (.address (w.1, w.2 ++ π))

/-- **The designated profile** of `C`: at each leaf, the members' sign, and it only. -/
def designatedProfile (C : Formula) : List Branch → Bool → Prop :=
  fun π s => π ∈ C.leafRoutes ∧ s = !isNegativeRoute C π

/-- **`Φ` is admissible at the formula `C` at `w`**: it has the designated ray, of the members'
sign, at every leaf of `C`, and no active ray of the other sign, the tests', at any. Plain rays are
allowed, and nothing is said about the number of rays. -/
structure AdmissibleAt (C : Formula) (w : SequentVertex) (Φ : RawConstellation signature) :
    Prop where
  /-- Every leaf has its designated ray. -/
  complete : ∀ π ∈ C.leafRoutes, leafCoverage C w Φ π
  /-- No leaf has an active ray of the tests' sign. -/
  rightSigns : ∀ π ∈ C.leafRoutes, ¬ HasSiteRay Φ (isNegativeRoute C π) (.address (w.1, w.2 ++ π))

/-- **Admissible means that the sign profile is the designated one.** -/
theorem admissibleAt_iff_signProfile :
    AdmissibleAt C w Φ ↔ signProfile C w Φ = designatedProfile C := by
  constructor
  · intro h
    refine funext fun π => funext fun s => propext (and_congr_right fun hπ => ⟨fun hs => ?_, ?_⟩)
    · exact Bool.eq_not.mpr fun e => h.rightSigns π hπ (e ▸ hs)
    · rintro rfl
      exact (h.complete π hπ).2
  · intro h
    have key : ∀ π s, signProfile C w Φ π s ↔ designatedProfile C π s := fun π s => by rw [h]
    exact ⟨fun π hπ => (key π _).mpr ⟨hπ, rfl⟩,
      fun π hπ hs => Bool.eq_not.mp ((key π _).mp ⟨hπ, hs⟩).2 rfl⟩

/-- **In terms of the sites**: at each leaf site of `C`, `Φ` has active rays of the leaf's sign, and
of no other. -/
theorem admissibleAt_iff_leafSign :
    AdmissibleAt C w Φ ↔
      ∀ ℓ, formulaSites C w ℓ → ∀ s, (HasSiteRay Φ s ℓ ↔ s = leafSign C w ℓ) := by
  rw [admissibleAt_iff_signProfile]
  constructor
  · intro h ℓ hℓ s
    obtain ⟨π, hπ, rfl⟩ := (formulaSites_iff_route C w).mp hℓ
    rw [leafSign_route C w hπ]
    have key : signProfile C w Φ π s ↔ designatedProfile C π s := by rw [h]
    exact ⟨fun hs => (key.mp ⟨hπ, hs⟩).2, fun hs => (key.mpr ⟨hπ, hs⟩).2⟩
  · intro h
    refine funext fun π => funext fun s => propext (and_congr_right fun hπ => ?_)
    rw [h _ (formulaSites_of_route C w hπ) s, leafSign_route C w hπ]

/-- **The sign profile respects the equality up to the sites of plain rays.** -/
theorem signProfile_plainSite (h : PlainSiteEquivalent Φ Φ') :
    signProfile C w Φ = signProfile C w Φ' :=
  funext fun _ => funext fun _ => propext (and_congr_right fun _ => hasSiteRay_plainSite h)

/-- **The sign profile does not see a relocation of the formula's subtree.** -/
theorem signProfile_relocate {ρ : SiteRelocation} {S : StableSite → Prop} (hΦ : Located S Φ)
    (hρ : ρ.MovesBelow w w') : signProfile C w' (ρ.relocate Φ) = signProfile C w Φ :=
  funext fun π => funext fun _ => propext (and_congr_right fun _ => by
    rw [← hρ π]
    exact hasSiteRay_relocate ρ hΦ)

/-- **Admissibility respects the equality up to the sites of plain rays.** -/
theorem admissibleAt_plainSite (h : PlainSiteEquivalent Φ Φ') :
    AdmissibleAt C w Φ ↔ AdmissibleAt C w Φ' := by
  rw [admissibleAt_iff_signProfile, admissibleAt_iff_signProfile, signProfile_plainSite h]

/-- **Admissibility does not see a relocation of the formula's subtree.** -/
theorem admissibleAt_relocate {ρ : SiteRelocation} {S : StableSite → Prop} (hΦ : Located S Φ)
    (hρ : ρ.MovesBelow w w') : AdmissibleAt C w' (ρ.relocate Φ) ↔ AdmissibleAt C w Φ := by
  rw [admissibleAt_iff_signProfile, admissibleAt_iff_signProfile, signProfile_relocate hΦ hρ]

end At

/-! ## At the two children of a connective -/

section Children

variable {C D : Formula} {w : SequentVertex} {Φ Ψ : RawConstellation signature}

/-- **Admissibility sees only the active rays at the formula's sites.** -/
theorem admissibleAt_congr
    (h : ∀ s ℓ, formulaSites C w ℓ → (HasSiteRay Φ s ℓ ↔ HasSiteRay Ψ s ℓ)) :
    AdmissibleAt C w Φ ↔ AdmissibleAt C w Ψ := by
  rw [admissibleAt_iff_leafSign, admissibleAt_iff_leafSign]
  exact forall_congr' fun ℓ => forall_congr' fun hℓ => forall_congr' fun s => by rw [h s ℓ hℓ]

/-- **A member of a placement apart from an address has no active ray below it.** -/
theorem no_siteRay_of_apart {Θ : Placement} (hΦ : placed Θ Φ)
    (hap : ∀ c ∈ Θ, Apart (Below w) (Below c.2)) (s : Bool) (ℓ : StableSite)
    (hℓ : formulaSites C w ℓ) : ¬ HasSiteRay Φ s ℓ := fun h => by
  obtain ⟨c, hc, h'⟩ := h.mem hΦ.1.2
  exact hap c hc ℓ (formulaSites_below _ _ hℓ) (formulaSites_below _ _ h')

/-- **The sign of a leaf of the left premise**, at a tensor and at a par. -/
theorem leafSign_left {ℓ : StableSite} (h : formulaSites C (child w .left) ℓ) :
    leafSign (.tensor C D) w ℓ = leafSign C (child w .left) ℓ ∧
      leafSign (.par C D) w ℓ = leafSign C (child w .left) ℓ := by
  have hD : isNegativeLeaf D (child w .right) ℓ = false :=
    isNegativeLeaf_of_not_formulaSites _ _ _ fun h' => formulaSites_apart C D w ℓ h h'
  constructor <;> simp only [leafSign, isNegativeLeaf, hD, Bool.or_false]

/-- **And of the right one.** -/
theorem leafSign_right {ℓ : StableSite} (h : formulaSites D (child w .right) ℓ) :
    leafSign (.tensor C D) w ℓ = leafSign D (child w .right) ℓ ∧
      leafSign (.par C D) w ℓ = leafSign D (child w .right) ℓ := by
  have hC : isNegativeLeaf C (child w .left) ℓ = false :=
    isNegativeLeaf_of_not_formulaSites _ _ _ fun h' => formulaSites_apart C D w ℓ h' h
  constructor <;> simp only [leafSign, isNegativeLeaf, hC, Bool.false_or]

/-- **Admissibility at a connective is admissibility at its two premises**, at the children, for a
tensor and for a par alike. -/
theorem admissibleAt_children_iff {E : Formula} (hE : E = .par C D ∨ E = .tensor C D) :
    AdmissibleAt E w Φ ↔ AdmissibleAt C (child w .left) Φ ∧ AdmissibleAt D (child w .right) Φ := by
  have hl : ∀ ℓ, formulaSites C (child w .left) ℓ → leafSign E w ℓ = leafSign C (child w .left) ℓ :=
    fun ℓ h => by rcases hE with rfl | rfl <;> simp only [(leafSign_left h).1, (leafSign_left h).2]
  have hr : ∀ ℓ, formulaSites D (child w .right) ℓ →
      leafSign E w ℓ = leafSign D (child w .right) ℓ :=
    fun ℓ h => by
      rcases hE with rfl | rfl <;> simp only [(leafSign_right h).1, (leafSign_right h).2]
  have hs : ∀ ℓ, formulaSites E w ℓ ↔
      formulaSites C (child w .left) ℓ ∨ formulaSites D (child w .right) ℓ := fun _ => by
    rcases hE with rfl | rfl <;> exact Iff.rfl
  rw [admissibleAt_iff_leafSign, admissibleAt_iff_leafSign, admissibleAt_iff_leafSign]
  constructor
  · intro h
    exact ⟨fun ℓ hℓ s => by rw [← hl ℓ hℓ]; exact h ℓ ((hs ℓ).mpr (.inl hℓ)) s,
      fun ℓ hℓ s => by rw [← hr ℓ hℓ]; exact h ℓ ((hs ℓ).mpr (.inr hℓ)) s⟩
  · rintro ⟨h₁, h₂⟩ ℓ hℓ s
    rcases (hs ℓ).mp hℓ with hℓ | hℓ
    · rw [hl ℓ hℓ]
      exact h₁ ℓ hℓ s
    · rw [hr ℓ hℓ]
      exact h₂ ℓ hℓ s

end Children

/-! ## Admissibility of a composite, at the entries that are not cut -/

section Composite

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w v : SequentVertex} {Γ Δ : Placement} {f g : RawConstellation signature}

/-- **At an entry of `f` that is not cut**, the composite is admissible exactly when `f` is. -/
theorem admissibleAt_wiredCut_left (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : placed ((A, w) :: Γ) f) (hg : placed ((A.dual, v) :: Δ) g)
    {c : Formula × SequentVertex} (hc : c ∈ Γ) :
    AdmissibleAt c.1 c.2 (wiredCut hMGU A w v f g) ↔ AdmissibleAt c.1 c.2 f := by
  have key : ∀ ℓ, formulaSites c.1 c.2 ℓ → ∀ s,
      HasSiteRay (wiredCut hMGU A w v f g) s ℓ ↔ HasSiteRay f s ℓ := fun ℓ hℓ s =>
    hasSiteRay_wiredCut_left hMGU hap hf hg ⟨c, hc, hℓ⟩
  rw [admissibleAt_iff_leafSign, admissibleAt_iff_leafSign]
  exact ⟨fun h ℓ hℓ s => (key ℓ hℓ s).symm.trans (h ℓ hℓ s),
    fun h ℓ hℓ s => (key ℓ hℓ s).trans (h ℓ hℓ s)⟩

/-- **At an entry of `g` that is not cut**, the composite is admissible exactly when `g` is. -/
theorem admissibleAt_wiredCut_right (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : placed ((A, w) :: Γ) f) (hg : placed ((A.dual, v) :: Δ) g)
    {c : Formula × SequentVertex} (hc : c ∈ Δ) :
    AdmissibleAt c.1 c.2 (wiredCut hMGU A w v f g) ↔ AdmissibleAt c.1 c.2 g := by
  have key : ∀ ℓ, formulaSites c.1 c.2 ℓ → ∀ s,
      HasSiteRay (wiredCut hMGU A w v f g) s ℓ ↔ HasSiteRay g s ℓ := fun ℓ hℓ s =>
    hasSiteRay_wiredCut_right hMGU hap hf hg ⟨c, hc, hℓ⟩
  rw [admissibleAt_iff_leafSign, admissibleAt_iff_leafSign]
  exact ⟨fun h ℓ hℓ s => (key ℓ hℓ s).symm.trans (h ℓ hℓ s),
    fun h ℓ hℓ s => (key ℓ hℓ s).trans (h ℓ hℓ s)⟩

end Composite

/-! ## The canonical identity is admissible at both ends -/

section Canonical

variable {C : Formula} {v v' : SequentVertex}

/-- **Two routes below apart addresses are not at one address.** -/
theorem address_ne_of_apart (hap : Apart (Below v) (Below v')) (π π' : List Branch) :
    StableSite.address (v.1, v.2 ++ π) ≠ .address (v'.1, v'.2 ++ π') :=
  fun e => hap _ ⟨π, rfl⟩ ⟨π', e⟩

/-- **Below one address, the address determines the route.** -/
theorem route_eq_of_address {π π' : List Branch}
    (e : StableSite.address (v.1, v.2 ++ π) = .address (v.1, v.2 ++ π')) : π = π' :=
  List.append_cancel_left (congrArg Prod.snd (StableSite.address.inj e))

/-- **The canonical identity of `⊢ C, C^⊥` is admissible at `C`.** -/
theorem admissibleAt_etaWires_left (hap : Apart (Below v) (Below v')) :
    AdmissibleAt C v (etaWires C v v') where
  complete _ hπ := leafCoverage_etaWires_left hπ
  rightSigns π hπ h := by
    obtain ⟨π', -, ⟨hs, e⟩ | ⟨-, e⟩⟩ := hasSiteRay_etaWires.mp h
    · rw [← route_eq_of_address e] at hs
      exact Bool.eq_not.mp hs rfl
    · exact address_ne_of_apart hap _ _ e

/-- **And at `C^⊥`.** -/
theorem admissibleAt_etaWires_right (hap : Apart (Below v) (Below v')) :
    AdmissibleAt C.dual v' (etaWires C v v') where
  complete _ hπ := leafCoverage_etaWires_right hπ
  rightSigns π hπ h := by
    have hπ' : π ∈ C.leafRoutes := by rwa [Formula.leafRoutes_dual] at hπ
    rw [isNegativeRoute_dual C hπ'] at h
    obtain ⟨π', -, ⟨-, e⟩ | ⟨hs, e⟩⟩ := hasSiteRay_etaWires.mp h
    · exact address_ne_of_apart hap _ _ e.symm
    · rw [← route_eq_of_address e] at hs
      exact Bool.eq_not.mp hs.symm rfl

end Canonical

/-! ## Admissible morphisms -/

section Morphisms

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {a b b' c : SequentVertex} {f g : RawConstellation signature}

/-- **An admissible morphism** `A → B`: a morphism that is admissible at its input `A^⊥` and at its
output `B`. -/
structure IsAdmissible (A B : Formula) (a b : SequentVertex)
    (f : RawConstellation signature) : Prop where
  morphism : IsMorphism A B a b f
  input : AdmissibleAt A.dual a f
  output : AdmissibleAt B b f

/-- **The output's sign profile**: at the leaves of `C`, the composite `A → C` of `f : A → B` and
`g : B → C` has active rays of the signs that `g` has. -/
theorem signProfile_output (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) :
    signProfile C c (wiredCut hMGU B b b' f g) = signProfile C c g :=
  funext fun π => funext fun _ => propext (and_congr_right fun hπ =>
    hasSiteRay_wiredCut_right hMGU (Γ := [(A.dual, a)]) (Δ := [(C, c)])
      (placedApart_of_addresses hap) (placed_perm (List.Perm.swap _ _ _) hf.mem) hg.mem
      ⟨(C, c), List.mem_singleton.mpr rfl, formulaSites_of_route C c hπ⟩)

/-- **The input's sign profile**: at the leaves of `A^⊥`, it has active rays of the signs that `f`
has. -/
theorem signProfile_input (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) :
    signProfile A.dual a (wiredCut hMGU B b b' f g) = signProfile A.dual a f :=
  funext fun π => funext fun _ => propext (and_congr_right fun hπ =>
    hasSiteRay_wiredCut_left hMGU (Γ := [(A.dual, a)]) (Δ := [(C, c)])
      (placedApart_of_addresses hap) (placed_perm (List.Perm.swap _ _ _) hf.mem) hg.mem
      ⟨(A.dual, a), List.mem_singleton.mpr rfl, formulaSites_of_route A.dual a hπ⟩)

/-- **The composite is admissible at its output exactly when the second morphism is**: the case of
`admissibleAt_wiredCut_right` at the entry `C`. -/
theorem admissibleAt_output (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) :
    AdmissibleAt C c (wiredCut hMGU B b b' f g) ↔ AdmissibleAt C c g :=
  admissibleAt_wiredCut_right hMGU (Γ := [(A.dual, a)]) (Δ := [(C, c)])
    (placedApart_of_addresses hap) (placed_perm (List.Perm.swap _ _ _) hf.mem) hg.mem
    (c := (C, c)) (List.mem_singleton.mpr rfl)

/-- **And at its input exactly when the first is**: the case of `admissibleAt_wiredCut_left` at the
entry `A^⊥`. -/
theorem admissibleAt_input (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) :
    AdmissibleAt A.dual a (wiredCut hMGU B b b' f g) ↔ AdmissibleAt A.dual a f :=
  admissibleAt_wiredCut_left hMGU (Γ := [(A.dual, a)]) (Δ := [(C, c)])
    (placedApart_of_addresses hap) (placed_perm (List.Perm.swap _ _ _) hf.mem) hg.mem
    (c := (A.dual, a)) (List.mem_singleton.mpr rfl)

/-- **The composite of two morphisms is admissible exactly when the first is admissible at its
input and the second at its output.** Nothing is needed at the interface `B`. -/
theorem isAdmissible_wiredCut_iff (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsMorphism A B a b f) (hg : IsMorphism B C b' c g) :
    IsAdmissible A C a c (wiredCut hMGU B b b' f g) ↔
      AdmissibleAt A.dual a f ∧ AdmissibleAt C c g :=
  ⟨fun h => ⟨(admissibleAt_input hMGU hap hf hg).mp h.input,
      (admissibleAt_output hMGU hap hf hg).mp h.output⟩,
    fun h => ⟨comp_closure hMGU hap hf hg, (admissibleAt_input hMGU hap hf hg).mpr h.1,
      (admissibleAt_output hMGU hap hf hg).mpr h.2⟩⟩

/-- **The admissible morphisms are closed under composition.** -/
theorem IsAdmissible.comp (hap : PlacedApart [(A.dual, a), (B, b), (B.dual, b'), (C, c)])
    (hf : IsAdmissible A B a b f) (hg : IsAdmissible B C b' c g) :
    IsAdmissible A C a c (wiredCut hMGU B b b' f g) :=
  (isAdmissible_wiredCut_iff hMGU hap hf.morphism hg.morphism).mpr ⟨hf.input, hg.output⟩

/-- **The canonical identity of `B` is an admissible morphism `B → B`**, at any two apart
addresses. -/
theorem canonicalIdentity_isAdmissible (B : Formula) {b' c : SequentVertex}
    (hap : Apart (Below b') (Below c)) : IsAdmissible B B b' c (etaWires B.dual b' c) where
  morphism := canonicalIdentity_isMorphism B hap
  input := admissibleAt_etaWires_left hap
  output := by
    have h := admissibleAt_etaWires_right (C := B.dual) hap
    rwa [Formula.dual_dual] at h

end Morphisms

/-! ## Admissible arrows -/

section Arrows

/-- **An admissible arrow**: an arrow that is admissible at each of its entries. -/
structure IsAdmissibleArrow (Θ : Placement) (Φ : RawConstellation signature) : Prop where
  arrow : IsArrow Θ Φ
  admissible : ∀ c ∈ Θ, AdmissibleAt c.1 c.2 Φ

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {w v x y : SequentVertex} {Γ Δ : Placement} {f g : RawConstellation signature}

/-- **The composite is an admissible arrow exactly when the two arrows are admissible at the entries
that are not cut.** Nothing is asked of the cut entries. -/
theorem isAdmissibleArrow_comp_iff (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : IsArrow ((A, w) :: Γ) f) (hg : IsArrow ((A.dual, v) :: Δ) g) :
    IsAdmissibleArrow (Γ ++ Δ) (wiredCut hMGU A w v f g) ↔
      (∀ c ∈ Γ, AdmissibleAt c.1 c.2 f) ∧ ∀ c ∈ Δ, AdmissibleAt c.1 c.2 g := by
  constructor
  · intro h
    exact ⟨fun c hc => (admissibleAt_wiredCut_left hMGU hap hf.mem hg.mem hc).mp
        (h.admissible c (List.mem_append_left _ hc)),
      fun c hc => (admissibleAt_wiredCut_right hMGU hap hf.mem hg.mem hc).mp
        (h.admissible c (List.mem_append_right _ hc))⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨hf.comp hMGU hap hg, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact (admissibleAt_wiredCut_left hMGU hap hf.mem hg.mem hc).mpr (h₁ c hc)
    · exact (admissibleAt_wiredCut_right hMGU hap hf.mem hg.mem hc).mpr (h₂ c hc)

/-- **Admissible arrows compose.** -/
theorem IsAdmissibleArrow.comp (hap : PlacedApart ((A, w) :: (A, v) :: (Γ ++ Δ)))
    (hf : IsAdmissibleArrow ((A, w) :: Γ) f) (hg : IsAdmissibleArrow ((A.dual, v) :: Δ) g) :
    IsAdmissibleArrow (Γ ++ Δ) (wiredCut hMGU A w v f g) :=
  (isAdmissibleArrow_comp_iff hMGU hap hf.arrow hg.arrow).mpr
    ⟨fun c hc => hf.admissible c (List.mem_cons_of_mem _ hc),
      fun c hc => hg.admissible c (List.mem_cons_of_mem _ hc)⟩

/-- **The canonical identity is an admissible arrow** over `(A^⊥, x), (A, y)`, for apart
addresses. -/
theorem etaWires_isAdmissibleArrow (A : Formula) (hap : Apart (Below x) (Below y)) :
    IsAdmissibleArrow [(A.dual, x), (A, y)] (etaWires A.dual x y) := by
  refine ⟨⟨placedApart_pair hap, ?_⟩, fun c hc => ?_⟩
  · have h := placed_etaWires A.dual hap
    rwa [Formula.dual_dual] at h
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact admissibleAt_etaWires_left hap
    · rw [List.mem_singleton.mp hc]
      have h := admissibleAt_etaWires_right (C := A.dual) hap
      rwa [Formula.dual_dual] at h

end Arrows

/-! ## Equality and relocation -/

section Equality

variable {Θ Θ' : Placement} {Φ Φ' : RawConstellation signature} {ρ : SiteRelocation}

/-- **An admissible morphism is an admissible arrow over two entries.** -/
theorem isAdmissible_iff_isAdmissibleArrow {A B : Formula} {a b : SequentVertex} :
    IsAdmissible A B a b Φ ↔ IsAdmissibleArrow [(A.dual, a), (B, b)] Φ := by
  constructor
  · intro h
    refine ⟨isMorphism_iff_isArrow.mp h.morphism, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.input
    · rw [List.mem_singleton.mp hc]
      exact h.output
  · intro h
    exact ⟨isMorphism_iff_isArrow.mpr h.arrow, h.admissible _ List.mem_cons_self,
      h.admissible _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- **Being an admissible arrow respects the equality**, up to the sites of plain rays. -/
theorem IsAdmissibleArrow.congr (h : PlainSiteEquivalent Φ Φ') :
    IsAdmissibleArrow Θ Φ ↔ IsAdmissibleArrow Θ Φ' :=
  ⟨fun hf => ⟨(IsArrow.congr h).mp hf.arrow, fun c hc =>
      (admissibleAt_plainSite h).mp (hf.admissible c hc)⟩,
    fun hf => ⟨(IsArrow.congr h).mpr hf.arrow, fun c hc =>
      (admissibleAt_plainSite h).mpr (hf.admissible c hc)⟩⟩

/-- **Exchange**, for the admissible arrows. -/
theorem IsAdmissibleArrow.perm (p : Θ.Perm Θ') (h : IsAdmissibleArrow Θ Φ) :
    IsAdmissibleArrow Θ' Φ :=
  ⟨h.arrow.perm p, fun c hc => h.admissible c (p.mem_iff.mpr hc)⟩

/-- **A relocation that moves the entries moves the admissible arrows.** -/
theorem IsAdmissibleArrow.relocate (h : MovesPlacement ρ Θ Θ') (hf : IsAdmissibleArrow Θ Φ) :
    IsAdmissibleArrow Θ' (ρ.relocate Φ) := by
  refine ⟨hf.arrow.relocate h, fun c hc => ?_⟩
  obtain ⟨v, hv, hm⟩ := h.exists_entry c hc
  exact (admissibleAt_relocate hf.arrow.mem.1.2 hm).mpr (hf.admissible _ hv)

end Equality

section MorphismEquality

variable {A B : Formula} {a b a₁ b₁ : SequentVertex} {f f' : RawConstellation signature}
  {ρ : SiteRelocation}

/-- **Admissible morphisms respect the equality**, up to the sites of plain rays: the two-entry case
of `IsAdmissibleArrow.congr`. -/
theorem IsAdmissible.congr (h : PlainSiteEquivalent f f') :
    IsAdmissible A B a b f ↔ IsAdmissible A B a b f' :=
  isAdmissible_iff_isAdmissibleArrow.trans
    ((IsAdmissibleArrow.congr h).trans isAdmissible_iff_isAdmissibleArrow.symm)

/-- **A relocation that moves the two addresses moves the admissible morphisms**: the two-entry case
of `IsAdmissibleArrow.relocate`. -/
theorem IsAdmissible.relocate (h : MovesPlacement ρ [(A.dual, a), (B, b)] [(A.dual, a₁), (B, b₁)])
    (hf : IsAdmissible A B a b f) : IsAdmissible A B a₁ b₁ (ρ.relocate f) :=
  isAdmissible_iff_isAdmissibleArrow.mpr ((isAdmissible_iff_isAdmissibleArrow.mp hf).relocate h)

end MorphismEquality

end TranscendentalSyntax.MLL.LocalisedStellar
