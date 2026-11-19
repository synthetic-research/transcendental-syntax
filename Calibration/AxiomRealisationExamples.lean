import Calibration.LocatedBasisExamples
import Calibration.SequentTestsExamples
import TranscendentalSyntax.AxiomRealisation

/-!
# The atomic axiom over located bases: which bases realise it

A calibration of `AxiomRealisation` (#58, C3), in #292's linear base at the stable sites, for the
axiom `⊢ X₀, X₀^⊥` and its vehicle `ξ = [+s₀(X), +s₁(X)]`, `sᵢ` the address site of `(i, ε)`.

- **The vehicle, matched** (`axiom_typed`, `axiom_addresses`, `axiom_stableVehicle`). #136's
  `axiomStructure` (the axiom `(0, 1)`, both ends conclusions), labelled `0 : X₀` and `1 : X₀^⊥`,
  is well typed with the conclusions `X₀, X₀^⊥`; its atoms have the addresses `(0, ε)` and `(1, ε)`,
  and #294's stable vehicle is `ξ` (`axiomVehicle`), computed. So `ξ` is the library's encoding,
  not a new one. The reading: `X₀` at index `0`, as `LocatedBasis.sequent_axiom` has it.
- **#302's `top` basis fails** (`top_double`, `top_not_mem`). `top` gives `𝒰` at every address
  site, so `Ω₁` holds `[−s₁(X)] + [−s₁(X)]`, against which `+s₁(X)` has two partners (with the test
  `∅` of `Ω₀`): `ξ ∉ ⟦⊢ X₀, X₀^⊥⟧`. This is #302's by-hand warning, now a theorem
  (`LocatedBasis.not_axiomVehicle_mem_of_right`).
- **The negative one-ray behaviour fails** (`negOne`, `negOne_not_adequate`, `negOne_not_mem`).
  With `{∅, [−s(X)]}^⊥⊥` at both sites, `ξ ∉ Ω₀ ⅋ Ω₁^⊥`: `Ω₀^⊥ = {∅, [−s₀(X)]}^⊥` holds
  `[−s₀(X)] + [−s₀(X)]`, against which `+s₀(X)` has two partners (with `∅ ∈ Ω₁`).
- **An adequate basis** (`positive`, `positive_iff`, `posBasis`, `posBasis_adequate`,
  `posBasis_axiom`). `P_s = {[+s(X)] + [+s(X)]}^⊥` at `s` is the members of `𝒰_s` with no negative
  ray (`Signed true`): a negative ray would have two partners in the test; and a constellation
  whose rays of a site colour all have one polarity has no link, so it is linear
  (`linear_of_signed`). `P` at every address is a located basis: relocation keeps polarities and
  sends `[+s(X)] + [+s(X)]` to its copy at the image (`image_positive`), so #302's adapter holds.
  `ξ` lies in its axiom: a test of `P_{s₀}` and a member of `P_{s₁}` have no negative ray, so with
  `ξ` they have no link. So connector adequacy and #302's relocation condition hold together.
- **Adequacy does not force one ray at a site** (`positive_double`): `P_s` holds
  `[+s(X)] + [+s(X)]`. The obstruction is two rays opposite to the vehicle's, not two rays.
- **`P` is a very weak witness: it does not tell atoms apart** (`posBasis_mismatched`). `posBasis`
  ignores the atom index, so `ξ` lies in `⟦⊢ Xᵢ, Xⱼ^⊥⟧` for every `i` and `j`, mismatched atoms
  included, though a binary star linking `Xᵢ` to `Xⱼ^⊥` with `i ≠ j` is not the axiom vehicle of a
  well-typed MLL proof-net. Its success comes from having no selected link at all: tests of
  `P_{s₀}`, members of `P_{s₁}` and `ξ` carry only positive selected rays. By hand, `P_s^⊥ = P_s`,
  so atomic duality collapses too. So `P` settles existence for the isolated atomic axiom, and is
  not a basis for any completeness or discrimination claim (Def 6.9, Thm 6.11, the Lemma 6.8
  bridge, which need wrong linkings rejected).

**By hand, not in Lean: the adequate behaviours at one site, and relocation.** At a single address
site `s` of the linear base, every ray of a site colour is `±s(y)`, and any two of opposite signs
are linked. So a member of `𝒰_s` is described, for orthogonality, by its numbers `(p, n)` of
positive and negative rays at `s`, with `(p, n)` either `(p, 0)`, `(0, n)` or `(1, 1)` in two
stars (one star with both would link to itself), and `X ⊥ Y` exactly when the sum of their pairs
is again such a pair. The behaviours at `s` are then the closed sets of pairs. In
`(a ⊎ b) ⊎ ξ` the vehicle adds one positive ray at each site and joins two parts with no link
between them, so no cycle passes through it, and the condition is on pairs: `a ∈ Ω₀^⊥` must have
`(p, 0)` or `(0, 1)`, and so must `b ∈ Ω₁`. That is, **connector adequacy is `[+s₀(X)] ∈ Ω₀` and
`[+s₁(X)] ∈ Ω₁^⊥`**, a membership of two one-ray stars; with #302's adapter, `[+s(X)] ∈ Ω ∩ Ω^⊥`.
The behaviours with it are exactly four: `{∅, [+s(X)]}^⊥⊥` (pairs `(0, 0)`, `(1, 0)`),
`{∅, [+s(X)], [−s(X)]}^⊥⊥` (also `(0, 1)`; it is self-dual, the behaviour of the one-ray stars),
`P_s` (all `(p, 0)`; self-dual) and `{[+s(X)]}^⊥` (both). So adequacy with relocation does not pin
the basis down, and the polarity matters: `{∅, [−s(X)]}^⊥⊥` and `{[−s(X)]}^⊥` are not adequate,
`𝒰_s` and `{∅}` are not either. Adequacy is relocation-invariant: a relocation keeps polarities
and links (`SiteRelocation.dual_ray_iff`) and sends `[+s(X)]` to `[+ρ(s)(X)]`, so it carries
`[+s(X)] ∈ Ω ∩ Ω^⊥` to the image. This counting-pairs analysis abstracts from the
actual `RawConstellation` structure (selected rays in one or several stars, unselected rays,
saturation and acyclicity), and is not a library theorem. Only the sufficiency for `P` and the
failures above are in Lean; the general sufficiency needs that joining two linear constellations through one star with one
ray in each keeps them acyclic, which `AtomSeparation`'s `linearBase_glued` (#304) now states.

Scope: the linear base, counting classes, on the library's ray-injective execution, which ES2022
Def 2.16 does not ask for; the readings named in `AxiomRealisation` (connector adequacy by tests,
no execution) and in `LocatedBasis`. A reconstruction (#58's evidence label 6). Not ES2022's Thm 6.7
axiom case: its premise is the printed Def 6.1, which has no instance here (`not_printedAdapter`).
Connector adequacy is a local test criterion at the two fixed sites `(0, [])` and `(1, [])`: it
gives one axiom's denotation, not identity in arbitrary contexts, jointly relocated connectors at
any pair of leaf addresses, η-expansion, composition of identity realisers, or compatibility with
cut and execution, none of which #301's associativity discharges.
-/

namespace TranscendentalSyntax.MLL.AxiomRealisationExamples

open SourceStellar ProofStructure ContextualFresheningExamples RelocationNaturalityExamples
  SequentTestsExamples

/-! ## The vehicle, matched -/

/-- The labels `X₀` and `X₀^⊥`. -/
def label (v : Fin 2) : Formula := if v.val = 0 then .atom 0 else .negAtom 0

/-- **`axiomStructure` is the axiom `⊢ X₀, X₀^⊥`.** -/
theorem axiom_typed :
    axiomStructure.WellTyped label = true ∧
      axiomStructure.conclusions.map label = [.atom 0, .negAtom 0] := by
  decide

/-- **Its atoms are at `(0, ε)` and `(1, ε)`.** -/
theorem axiom_addresses :
    axiomStructure.address? 0 = some (0, []) ∧ axiomStructure.address? 1 = some (1, []) := by
  decide

/-- **Its stable vehicle is `ξ`.** -/
theorem axiom_stableVehicle : axiomStructure.stableVehicle? = some axiomVehicle := by
  have e : axiomStructure.stableAxiomStar? (0, 1) = some axiomStar := by
    simp only [stableAxiomStar?, axiom_addresses.1, axiom_addresses.2]
    rfl
  simp only [stableVehicle?, show axiomStructure.axioms = [(0, 1)] from rfl, List.mapM_cons,
    List.mapM_nil, e]
  rfl

/-! ## Constellations of one polarity -/

/-- **Every ray of `Φ` with a site colour has the polarity `b`**, over a variable. -/
def Signed (b : Bool) (Φ : RawConstellation signature) : Prop :=
  ∀ (i : Nat) (r : IndexedRay Φ i), HasSelectedColour selectStable r.value →
    ∃ (f : Nat) (hf : signature.colourable f) (y : Nat), r.value = colouredBy f hf b (.var y)

variable {b : Bool} {Φ Ψ : RawConstellation signature}

/-- **Rays of one polarity are not linked.** -/
theorem Signed.not_dual (hΦ : Signed b Φ) (hΨ : Signed b Ψ) {i j : Nat} (r : IndexedRay Φ i)
    (s : IndexedRay Ψ j) : ¬ Dual selectStable r.value s.value := fun hd => by
  obtain ⟨f, hf, y, e⟩ := hΦ i r hd.1
  obtain ⟨g, hg, z, e'⟩ := hΨ j s hd.2.1
  rw [e, e'] at hd
  have hb := ((dual_colouredBy_iff (.var y) (.var z)).mp hd).2.2.1
  cases b <;> cases hb

theorem Signed.disjointUnion (hΦ : Signed b Φ) (hΨ : Signed b Ψ) :
    Signed b (Φ.disjointUnion Ψ) := by
  intro k r hs
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · exact hΦ _ (r.relabel (RawConstellation.disjointUnion_of_even Φ Ψ h).symm) hs
  · exact hΨ _ (r.relabel (RawConstellation.disjointUnion_of_odd Φ Ψ h).symm) hs

theorem signed_single (ℓ : StableSite) : Signed b (single b ℓ) := fun _ r _ =>
  ⟨_, _, 0, single_ray r⟩

theorem signed_axiomVehicle : Signed true axiomVehicle := fun _ r _ => by
  rcases (axiomVehicle_ray r).2 with e | e <;> exact ⟨_, _, 0, e⟩

/-- **A located constellation of one polarity is linear**: it has no link, so at most one partner
and no cycle. -/
theorem linear_of_signed {L : StableSite → Prop} {N : Nat}
    (hl : stableLocations.LocatedAt L selectStable Φ) (hN : Φ.SupportBelow N) (hs : Signed b Φ) :
    linearBase Φ :=
  have hone : Φ.AtMostOnePartner selectStable := fun r s _ hd _ => (hs.not_dual hs r s hd).elim
  ⟨⟨N, hN⟩, hone,
    (RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hN hone
      hl.renamingLinked).mpr fun t _ _ _ => hs.not_dual hs t.link.left t.link.right t.link.dual⟩

/-- **Two copies of `[±ℓ(X)]`.** -/
def double (b : Bool) (ℓ : StableSite) : RawConstellation signature :=
  (single b ℓ).disjointUnion (single b ℓ)

theorem double_locatedAt {L : StableSite → Prop} {ℓ : StableSite} (h : L ℓ) :
    stableLocations.LocatedAt L selectStable (double b ℓ) :=
  Locations.LocatedAt.disjointUnion (single_locatedAt h) (single_locatedAt h)

theorem double_support {ℓ : StableSite} : (double b ℓ).SupportBelow 4 :=
  ProofStructure.supportBelow_disjointUnion single_support single_support

theorem double_mem {L : StableSite → Prop} {ℓ : StableSite} (h : L ℓ) :
    stableLocations.UniverseAt selectStable linearBase L (double b ℓ) :=
  ⟨linear_of_signed (double_locatedAt h) double_support
    (Signed.disjointUnion (signed_single ℓ) (signed_single ℓ)), double_locatedAt h⟩

/-- **Two rays linked to `±ℓ(X)`**: the two stars of `double (!b) ℓ`. -/
theorem double_twoPartners (ℓ : StableSite) : TwoPartners (double (!b) ℓ) (stableRay b ℓ) :=
  ⟨0, 1, ⟨1, (starAt (!b) ℓ).2, rfl, 0⟩, ⟨1, (starAt (!b) ℓ).2, rfl, 0⟩,
    fun h => Nat.zero_ne_one (congrArg Prod.fst h),
    dual_stableRay_iff.mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, by cases b <;> rfl, rfl⟩,
    dual_stableRay_iff.mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, by cases b <;> rfl, rfl⟩⟩

/-- **A constellation at `s` that `[+s(X)] + [+s(X)]` sees with at most one partner has no negative
ray there**: a negative ray would be linked to both. -/
theorem signed_of_double {w : SequentVertex}
    (hl : stableLocations.LocatedAt (addressSite w) selectStable Φ)
    (h : ((double true (.address w)).disjointUnion Φ).AtMostOnePartner selectStable) :
    Signed true Φ := by
  intro i r hsel
  obtain ⟨ℓ, hℓ, hat⟩ := hl r hsel
  obtain ⟨c, hf, y, e⟩ := eq_colouredBy_of_at hat hsel
  cases c with
  | true => exact ⟨_, hf, y, e⟩
  | false =>
    exfalso
    have hℓ' : ℓ = .address w := hℓ
    subst hℓ'
    have hd : Dual selectStable r.value (stableRay true (.address w)) := by
      rw [e]
      exact (dual_colouredBy_iff (.var y) plainTerm_X).mpr
        ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl, fun _ => X, rfl⟩
    have e₀ : ((double true (.address w)).disjointUnion Φ) (2 * i + 1) = Φ i :=
      RawConstellation.disjointUnion_odd _ _ i
    have := (h (r.relabel e₀)
      (⟨1, (starAt true (.address w)).2, rfl, 0⟩ :
        IndexedRay ((double true (.address w)).disjointUnion Φ) 0)
      (⟨1, (starAt true (.address w)).2, rfl, 0⟩ :
        IndexedRay ((double true (.address w)).disjointUnion Φ) 2) hd hd).1
    omega

/-! ## #302's `top` basis -/

/-- **`top` holds `[−s₁(X)] + [−s₁(X)]` at `(1, ε)`.** -/
theorem top_double (i : Nat) :
    (LocatedBasisExamples.Ω.behaviour i (1, [])).carrier (double false (axiomSite 1)) := by
  rw [LocatedBasisExamples.behaviour_carrier]
  exact ⟨double_mem rfl, fun _ h => h.elim⟩

/-- **The vehicle is not in `top`'s axiom.** -/
theorem top_not_mem (i : Nat) :
    ¬ (LocatedBasisExamples.Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle :=
  LocatedBasisExamples.Ω.not_axiomVehicle_mem_of_right i (top_double i)
    (double_twoPartners (b := true) _)

/-! ## The negative one-ray behaviour -/

/-- **`{∅, [−s(X)]}`** at the address site of `w`. -/
def negOneTests (w : SequentVertex) : PreBehaviour signature :=
  fun Φ => Φ = emptyConstellation signature ∨ Φ = single false (.address w)

/-- **`{∅, [−s(X)]}^⊥⊥`** at the address site of `w`. -/
def negOne (w : SequentVertex) : PreBehaviour signature :=
  negAt linearBase (addressSite w) (negAt linearBase (addressSite w) (negOneTests w))

theorem negOneTests_mem {w : SequentVertex} :
    ∀ Φ, negOneTests w Φ → stableLocations.UniverseAt selectStable linearBase (addressSite w) Φ
  | _, .inl rfl => (Locations.isPole_universeAt baseUniverse_linearBase _).hasEmptyTest.1
  | _, .inr rfl => ⟨single_linear, single_locatedAt (L' := addressSite w) rfl⟩

theorem isBehaviourAt_negOne (w : SequentVertex) :
    IsBehaviourAt linearBase (addressSite w) (negOne w) :=
  isBehaviourAt_negAt fun _ h => h.1

/-- **`[−s(X)] + [−s(X)]` is a test of `{∅, [−s(X)]}^⊥⊥`**: with either test it has no link. -/
theorem double_negOne (w : SequentVertex) :
    negAt linearBase (addressSite w) (negOne w) (double false (.address w)) := by
  unfold negOne
  rw [negAt_negAt baseUniverse_linearBase (isBehaviourAt_negAt negOneTests_mem)]
  refine ⟨double_mem rfl, ?_⟩
  rintro _ (rfl | rfl)
  · have hs : Signed false (emptyConstellation signature) := fun _ r _ => by
      have h := r.found
      simp [emptyConstellation] at h
    have hl : stableLocations.LocatedAt (addressSite w) selectStable
        ((emptyConstellation signature).disjointUnion (double false (.address w))) :=
      Locations.LocatedAt.disjointUnion Locations.locatedAt_empty
        (double_locatedAt (L := addressSite w) rfl)
    exact ⟨linear_of_signed hl (ProofStructure.supportBelow_disjointUnion (N := 0)
        (fun _ h => by simp [emptyConstellation] at h) double_support)
      (Signed.disjointUnion hs (Signed.disjointUnion (signed_single _) (signed_single _))), hl⟩
  · have hl : stableLocations.LocatedAt (addressSite w) selectStable
        ((single false (.address w)).disjointUnion (double false (.address w))) :=
      Locations.LocatedAt.disjointUnion (single_locatedAt (L' := addressSite w) rfl)
        (double_locatedAt (L := addressSite w) rfl)
    exact ⟨linear_of_signed hl (ProofStructure.supportBelow_disjointUnion single_support
        double_support)
      (Signed.disjointUnion (signed_single _)
        (Signed.disjointUnion (signed_single _) (signed_single _))), hl⟩

/-- **`{∅, [−s(X)]}^⊥⊥` at both sites is not connector-adequate.** -/
theorem negOne_not_adequate : ¬ ConnectorAdequate (negOne (0, [])) (negOne (1, [])) :=
  not_adequate_of_left (isBehaviourAt_negOne _) (double_negOne _)
    (double_twoPartners (b := true) _)

/-- **So `ξ ∉ Ω₀ ⅋ Ω₁^⊥` for it.** -/
theorem negOne_not_mem :
    ¬ parAt linearBase (addressSite (0, [])) (addressSite (1, [])) (negOne (0, []))
      (negAt linearBase (addressSite (1, [])) (negOne (1, []))) axiomVehicle := fun h =>
  negOne_not_adequate ((mem_parAt_iff (isBehaviourAt_negOne _)).mp h)

/-! ## An adequate basis: no negative ray -/

/-- **`P_w = {[+s(X)] + [+s(X)]}^⊥`** at the address site `s` of `w`. -/
def positive (w : SequentVertex) : IndexedBehaviour linearBase :=
  ⟨addressSite w, negAt linearBase (addressSite w) (fun Φ => Φ = double true (.address w)),
    isBehaviourAt_negAt fun _ e => e ▸ double_mem rfl⟩

/-- **Its members are those of `𝒰_s` with no negative ray.** -/
theorem positive_iff {w : SequentVertex} {Φ : RawConstellation signature} :
    (positive w).carrier Φ ↔
      stableLocations.UniverseAt selectStable linearBase (addressSite w) Φ ∧ Signed true Φ := by
  constructor
  · intro h
    exact ⟨h.1, signed_of_double h.1.2 (h.2 _ rfl).1.2.1⟩
  · rintro ⟨hU, hs⟩
    obtain ⟨N, hN⟩ := hU.1.1
    refine ⟨hU, fun _ e => e ▸ ?_⟩
    have hl : stableLocations.LocatedAt (addressSite w) selectStable
        ((double true (.address w)).disjointUnion Φ) :=
      Locations.LocatedAt.disjointUnion (double_locatedAt (L := addressSite w) rfl) hU.2
    exact ⟨linear_of_signed hl (ProofStructure.supportBelow_disjointUnion double_support hN)
      (Signed.disjointUnion (Signed.disjointUnion (signed_single _) (signed_single _)) hs), hl⟩

/-- **It holds two positive rays at its site**: adequacy does not force one ray. -/
theorem positive_double (w : SequentVertex) : (positive w).carrier (double true (.address w)) :=
  positive_iff.mpr ⟨double_mem rfl, Signed.disjointUnion (signed_single _) (signed_single _)⟩

/-- **A star `[±ℓ(X)]`, relocated, is `[±ρ(ℓ)(X)]`**, for any relocation. -/
theorem relocate_single' (ρ : SiteRelocation) (c : Bool) (ℓ : StableSite) :
    ρ.relocate (single c ℓ) = single c (ρ.map ℓ) := by
  show (RawConstellation.ofList [starAt c ℓ]).mapRays ρ.ray = _
  rw [RawConstellation.mapRays_ofList]
  show RawConstellation.ofList [⟨1, fun _ => ρ.ray (stableRay c ℓ)⟩] = _
  rw [ρ.ray_stableRay]
  rfl

/-- **Relocation sends `P` at `w` to `P` at `w'`** when it sends the one site to the other. -/
theorem image_positive (ρ : SiteRelocation) {w w' : SequentVertex}
    (h : ρ.map (.address w) = .address w') :
    PreBehaviour.image ρ.relocate (positive w).carrier = (positive w').carrier := by
  show PreBehaviour.image ρ.relocate (negAt linearBase (addressSite w) _) =
    negAt linearBase (addressSite w') _
  rw [SiteRelocation.image_negAt ρ (fun _ hZ => SiteRelocation.linearConstellations_relocate_iff hZ)
      (fun Φ (e : Φ = double true (.address w)) =>
        e ▸ SitePrefixed.of_locatedAt (double_locatedAt (L := addressSite w) rfl)),
    imageSites_addressSite h]
  have hd : ρ.relocate (double true (.address w)) = double true (.address w') := by
    unfold double
    rw [SiteRelocation.relocate_disjointUnion, relocate_single', h]
  congr 1
  funext Φ
  exact propext ⟨fun ⟨_, e, e'⟩ => by rw [← e', e, hd], fun e => ⟨_, rfl, by rw [e, hd]⟩⟩

/-- **The basis `P` at every address**: a located basis, #302's adapter by transpositions. -/
def posBasis : LocatedBasis linearBase where
  behaviour _ w := positive w
  sites_eq _ _ := rfl
  adapter _ w w' := ⟨SiteRelocation.swap (.address w) (.address w'),
    SiteRelocation.swap_map_left _ _,
    (image_positive _ (SiteRelocation.swap_map_left _ _)).symm⟩

/-- **`P` is connector-adequate**: a test of `P_{s₀}` and a member of `P_{s₁}` have no negative
ray, so with `ξ` they have no link. -/
theorem posBasis_adequate :
    ConnectorAdequate (positive (0, [])).carrier (positive (1, [])).carrier := by
  intro a ha b hb
  have hsa : Signed true a := signed_of_double ha.1.2 (ha.2 _ (positive_double _)).1.2.1
  obtain ⟨hbU, hsb⟩ := positive_iff.mp hb
  obtain ⟨Na, hNa⟩ := ha.1.1.1
  obtain ⟨Nb, hNb⟩ := hbU.1.1
  exact linear_of_signed (L := axiomSites)
    (Locations.LocatedAt.disjointUnion (Locations.LocatedAt.disjointUnion
      (Locations.LocatedAt.mono (fun _ => Or.inl) ha.1.2)
      (Locations.LocatedAt.mono (fun _ => Or.inr) hbU.2)) axiomVehicle_locatedAt)
    (ProofStructure.supportBelow_disjointUnion (ProofStructure.supportBelow_disjointUnion hNa hNb)
      axiomVehicle_support)
    (Signed.disjointUnion (Signed.disjointUnion hsa hsb) signed_axiomVehicle)

/-- **The vehicle lies in `P`'s axiom**, for every atom. -/
theorem posBasis_axiom (i : Nat) : (posBasis.sequent [.atom i, .negAtom i]).carrier axiomVehicle :=
  (posBasis.axiomVehicle_mem_iff i).mpr posBasis_adequate

/-- **`P` does not tell atoms apart**: `posBasis` ignores the atom index, so the vehicle lies in
`⟦⊢ Xᵢ, Xⱼ^⊥⟧` for every `i` and `j`, mismatched atoms included. A binary star linking `Xᵢ` to
`Xⱼ^⊥` with `i ≠ j` is not the axiom vehicle of a well-typed MLL proof-net, so `P` is an adequacy
witness for the isolated axiom, not a basis for any completeness or discrimination claim. -/
theorem posBasis_mismatched (i j : Nat) :
    (posBasis.sequent [.atom i, .negAtom j]).carrier axiomVehicle := by
  have e : posBasis.sequent [.atom i, .negAtom j] =
      (posBasis.behaviour i (0, [])).par (posBasis.behaviour j (1, [])).neg
        (posBasis.apart (by decide) i j) :=
    (posBasis.conclusions_cons (.atom i) 0 [(.negAtom j, 1)]
      (LocatedBasis.nodup_indexed [.atom i, .negAtom j] 0)).trans
      (IndexedBehaviour.par_congr rfl ((posBasis.conclusions_cons (.negAtom j) 1 [] _).trans
        (IndexedBehaviour.par_one baseUniverse_linearBase _)) _ _)
  rw [e]
  exact (mem_parAt_iff (positive (1, [])).isBehaviour).mpr posBasis_adequate

end TranscendentalSyntax.MLL.AxiomRealisationExamples
