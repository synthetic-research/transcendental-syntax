import TranscendentalSyntax.AtomSeparation
import TranscendentalSyntax.EtaExpansion

/-!
# Leaf adequacy from root adequacy, over a located basis of the linear base

The step of #58's C3 programme after #305, its review's section 1: does adequacy of the atomic
axiom at the two conclusions, with the axioms of a located basis, give adequacy at every pair of
leaf addresses, so that #305's η-expansion holds without its leafwise hypothesis? It does. This
module is a reconstruction (#58's evidence label 6), on the library's ray-injective execution,
which ES2022 Def 2.16 does not ask for, at the stable sites (`stableLocations`, `selectStable`),
in #292's linear base (`linearBase`: finite support, at most one partner for each ray, finitely
many correct saturated classes; the counting-classes reading), over #302's located bases with
#302's readings (`LocatedBasis`, its adapter read as relocation).

**Equivariance** (`LinkAdequate.relocate`). Link adequacy (#305's `LinkAdequate`) is carried by
any relocation `σ` (#294's `SiteRelocation`, #296's transport): if `A` at `s_w` and `B` at
`s_{w'}` are link-adequate at `w`, `w'`, and `σ` sends `s_w` to `s_v` and `s_{w'}` to `s_{v'}`,
then `σ A` and `σ B` are link-adequate at `v`, `v'`. The linear base does not see relocations of
site-prefixed constellations (#296's `linearConstellations_relocate_iff`), relocation commutes
with the negation (#299's `SiteRelocation.image_negAt`), and it sends the link star at `w`, `w'`
to the one at `v`, `v'` (`SiteRelocation.relocate_linkVehicle`).

**Locality** (`SiteRelocation.image_congr`, `LocatedBasis.behaviour_eq_image`). Two relocations
that agree on `L` move a pre-behaviour located at `L` alike: #299's `relocate_congr`, lifted to
images. So in a located basis, where `Ω i w` is at the one site `s_w`, *every* relocation sending
`s_w` to `s_{w'}` sends `Ω i w` onto `Ω i w'`, not only the adapter's: the adapter's relocation
matters only through where it sends `s_w`. This is what makes a joint relocation available.

**Joint relocation** (`SiteRelocation.exists_pair`). For `a ≠ b` and `c ≠ d` some relocation sends
`a` to `c` and `b` to `d`: a composite of two transpositions (#302's `SiteRelocation.swap`).

**Transfer, and root to leaf** (`LocatedBasis.linkAdequate_transfer`,
`LocatedBasis.linkAdequate_of_root`, `LocatedBasis.leafAdequate_of_root`). For any atoms `i`, `j`
and any two pairs of distinct addresses, adequacy of `Ω i u`, `Ω j u'` at `u`, `u'` gives that of
`Ω i v`, `Ω j v'` at `v`, `v'`: one relocation sends `s_u`, `s_{u'}` to `s_v`, `s_{v'}`, it sends
both behaviours onto the targets by locality, and adequacy follows by equivariance. At the root,
#303's `ConnectorAdequate` is `LinkAdequate (0, ε) (1, ε)` (#305's `linkAdequate_root`), so root
adequacy for every atom gives `LeafAdequate A A` at any two addresses of distinct conclusions,
for every formula `A`. Nothing beyond #302's basis axioms is assumed; the hypothesis #305's review
asks about needs no further coherence condition.

**The unconditional corollary** (`LocatedBasis.etaVehicle_mem_of_root`,
`LocatedBasis.etaVehicle_mem_iff_axioms`). For a located basis of the linear base: if the axiom
vehicle lies in `⟦⊢ Xᵢ, Xᵢ^⊥⟧` for every atom (#303's `axiomVehicle_mem_iff`), then
`ξ_A ∈ ⟦⊢ A, A^⊥⟧` for every formula `A`; and conversely, the atoms being formulas with
`ξ_{Xᵢ}` the axiom vehicle. So #305's η-expansion is unconditional relative to the atomic axioms:
its only remaining hypothesis is that the basis realises the atomic axiom, which #303 shows can
fail (`AxiomRealisationExamples`), and which holds for #303's `posBasis`
(`LeafAdequacyExamples.posBasis_eta_of_root`, from `posBasis_axiom` alone, without #305's uniform
hypothesis). "Unconditional" is relative to the atomic axioms *and* to #302's basis axioms: it is
about `LocatedBasis linearBase`, whose adapter at every pair of addresses for each atom and whose
one-site carriers (`sites_eq`) are a strong uniformity assumption of the reconstruction, not
derived from local biorthogonality or from ES2022 Def 6.1. Not every family of located behaviours
need admit such an adapter, and not every located basis realises η-expansion (#303's `top` and
`negOne`). It is about the recursively defined raw vehicles `etaVehicle A`; nothing here is said
of the normalising bases or of the printed adapter equality.

**Mismatched atoms at the leaves** (`LocatedBasis.linkAdequate_mix_of_root`). #304's
`ConnectorAdequate.mix`, at the root, moves to any two distinct addresses the same way: if the
atoms `i` and `j` are root-adequate, `Ω i u` and `Ω j u'` are link-adequate at `u`, `u'`. This is
#304's no-go at the leaves; it is not discrimination of atoms. **For compound formulas**
(`LocatedBasis.SameShape`, `LocatedBasis.leafAdequate_mismatched_of_root`,
`LocatedBasis.etaVehicle_mem_mismatched_of_root`): if every atomic axiom is realised, `ξ_A` lies in
`⟦⊢ A, B^⊥⟧` for every `B` of the same connective tree and leaf polarities as `A`, whatever its
atoms. So atom matching must be the typing layer's for compound identities too, as #58's decision
has it.

**By hand and in Lean.** Everything named above is in Lean. By hand only, as in #305: that
`etaVehicle A` is #294's stable vehicle of the η-expanded proof structure for every `A`, up to
presentation (Lean for `X₀ ⊗ X₁`). So "η-expanded vehicle membership" is unconditional relative to
the atomic axioms, in Lean; "the identity proof structure of `⊢ A, A^⊥` is interpreted" rests on
that by-hand match.

**What is not claimed.** Lemma 6.8, cut, Thm 6.7 in full, the normalising bases (where
relocation-invariance of the base is #296's, but #301's associativity and #305's distributivity
are not proved), typed completeness, discrimination of atoms (#304), and the general syntactic
bridge from `etaVehicle` to `stableVehicle?`. Not an instance of a printed result: ES2022 states no
η-expansion lemma, and Def 6.1's printed condition has no instance on this reconstruction (#302's
`not_printedAdapter`); the relocation reading is #302's.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

namespace SiteRelocation

/-- **Locality**: two relocations that agree on `L` move a pre-behaviour located at `L` alike
(#299's `relocate_congr`, for images). -/
theorem image_congr {ρ ρ' : SiteRelocation} {L : StableSite → Prop} {A : PreBehaviour signature}
    (hA : ∀ Φ, A Φ → stableLocations.LocatedAt L selectStable Φ)
    (h : ∀ ℓ, L ℓ → ρ.map ℓ = ρ'.map ℓ) :
    PreBehaviour.image ρ.relocate A = PreBehaviour.image ρ'.relocate A :=
  funext fun _ => propext
    ⟨fun ⟨Φ, hΦ, e⟩ => ⟨Φ, hΦ, (relocate_congr (hA Φ hΦ) h).symm.trans e⟩,
      fun ⟨Φ, hΦ, e⟩ => ⟨Φ, hΦ, (relocate_congr (hA Φ hΦ) h).trans e⟩⟩

/-- **A relocation with two prescribed values**: for `a ≠ b` and `c ≠ d`, one relocation sends
`a` to `c` and `b` to `d`, a composite of two transpositions. -/
theorem exists_pair {a b c d : StableSite} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : SiteRelocation, σ.map a = c ∧ σ.map b = d := by
  refine ⟨(swap ((swap a c).map b) d).comp (swap a c), ?_, swap_map_left _ _⟩
  show (swap ((swap a c).map b) d).map ((swap a c).map a) = c
  rw [swap_map_left]
  have h₁ : c ≠ (swap a c).map b := fun e =>
    hab ((swap a c).injective ((swap_map_left a c).trans e))
  show (if c = (swap a c).map b then d else if c = d then (swap a c).map b else c) = c
  rw [ite_eq_right h₁, ite_eq_right hcd]

/-- **The link star, relocated**, is the link star at the image addresses. -/
theorem relocate_linkVehicle (σ : SiteRelocation) {w w' v v' : SequentVertex}
    (hw : σ.map (.address w) = .address v) (hw' : σ.map (.address w') = .address v') :
    σ.relocate (linkVehicle w w') = linkVehicle v v' := by
  show (RawConstellation.ofList [linkStar w w']).mapRays σ.ray = _
  rw [RawConstellation.mapRays_ofList]
  show RawConstellation.ofList [⟨2, fun k => σ.ray (if k.val = 0 then stableRay true (.address w)
      else stableRay true (.address w'))⟩] =
    RawConstellation.ofList [⟨2, fun k => if k.val = 0 then stableRay true (.address v)
      else stableRay true (.address v')⟩]
  congr
  funext k
  by_cases hk : k.val = 0
  · rw [ite_eq_left hk, ite_eq_left hk, ray_stableRay, hw]
  · rw [ite_eq_right hk, ite_eq_right hk, ray_stableRay, hw']

end SiteRelocation

/-- **Link adequacy is equivariant under relocation**, in the linear base: if `A` and `B` are
link-adequate at `w`, `w'` and `σ` sends `s_w` to `s_v` and `s_{w'}` to `s_{v'}`, their images
are link-adequate at `v`, `v'`. `A` and `B` are site-prefixed (for instance, located). -/
theorem LinkAdequate.relocate {w w' v v' : SequentVertex} {A B : PreBehaviour signature}
    (σ : SiteRelocation) (hw : σ.map (.address w) = .address v)
    (hw' : σ.map (.address w') = .address v') (hA : ∀ Φ, A Φ → SitePrefixed Φ)
    (hB : ∀ Φ, B Φ → SitePrefixed Φ) (h : LinkAdequate w w' A B) :
    LinkAdequate v v' (PreBehaviour.image σ.relocate A) (PreBehaviour.image σ.relocate B) := by
  intro a ha b hb
  rw [← imageSites_addressSite hw,
    ← SiteRelocation.image_negAt σ (fun _ hZ => SiteRelocation.linearConstellations_relocate_iff hZ)
      hA] at ha
  obtain ⟨a₀, ha₀, rfl⟩ := ha
  obtain ⟨b₀, hb₀, rfl⟩ := hb
  rw [← SiteRelocation.relocate_linkVehicle σ hw hw', ← SiteRelocation.relocate_disjointUnion,
    ← SiteRelocation.relocate_disjointUnion]
  exact (SiteRelocation.linearConstellations_relocate_iff
    (SitePrefixed.disjointUnion (SitePrefixed.disjointUnion (SitePrefixed.of_locatedAt ha₀.1.2)
      (hB b₀ hb₀)) (SitePrefixed.of_locatedAt linkVehicle_locatedAt))).mpr (h a₀ ha₀ b₀ hb₀)

namespace LocatedBasis

section Any

variable {U : PreBehaviour signature} (Ω : LocatedBasis U)

/-- **The members of `Ω i w` are located at `w`'s address site.** -/
theorem locatedAt (i : Nat) (w : SequentVertex) :
    ∀ Φ, (Ω.behaviour i w).carrier Φ → stableLocations.LocatedAt (addressSite w) selectStable Φ :=
  fun Φ h => Ω.sites_eq i w ▸ ((Ω.behaviour i w).isBehaviour.subset Φ h).2

/-- **Locality in a basis**: every relocation sending `s_w` to `s_{w'}` sends `Ω i w` onto
`Ω i w'`, not only the adapter's. -/
theorem behaviour_eq_image (i : Nat) {w w' : SequentVertex} {σ : SiteRelocation}
    (h : σ.map (.address w) = .address w') :
    (Ω.behaviour i w').carrier = PreBehaviour.image σ.relocate (Ω.behaviour i w).carrier := by
  obtain ⟨ρ, hρ, e⟩ := Ω.adapter i w w'
  rw [e]
  exact SiteRelocation.image_congr (Ω.locatedAt i w) fun ℓ hℓ => by rw [hℓ, hρ, h]

end Any

variable (Ω : LocatedBasis linearBase)

/-- **Adequacy transfers between pairs of addresses**: for atoms `i`, `j`, distinct `u`, `u'` and
distinct `v`, `v'`, link adequacy of `Ω i u`, `Ω j u'` at `u`, `u'` gives that of `Ω i v`,
`Ω j v'` at `v`, `v'`. From the basis axioms alone: one joint relocation, locality, and
equivariance. -/
theorem linkAdequate_transfer {i j : Nat} {u u' v v' : SequentVertex} (hu : u ≠ u')
    (hv : v ≠ v') (h : LinkAdequate u u' (Ω.behaviour i u).carrier (Ω.behaviour j u').carrier) :
    LinkAdequate v v' (Ω.behaviour i v).carrier (Ω.behaviour j v').carrier := by
  obtain ⟨σ, h₁, h₂⟩ := SiteRelocation.exists_pair (a := .address u) (b := .address u')
    (c := .address v) (d := .address v') (fun e => hu (StableSite.address.inj e))
    (fun e => hv (StableSite.address.inj e))
  rw [Ω.behaviour_eq_image i h₁, Ω.behaviour_eq_image j h₂]
  exact h.relocate σ h₁ h₂ (fun Φ hΦ => SitePrefixed.of_locatedAt (Ω.locatedAt i u Φ hΦ))
    (fun Φ hΦ => SitePrefixed.of_locatedAt (Ω.locatedAt j u' Φ hΦ))

/-- **Root adequacy gives adequacy at every pair of distinct addresses**: #303's connector
adequacy of `Ω i (0, ε)`, `Ω j (1, ε)` gives link adequacy of `Ω i u`, `Ω j u'` at `u`, `u'`. -/
theorem linkAdequate_of_root {i j : Nat}
    (h : ConnectorAdequate (Ω.behaviour i (0, [])).carrier (Ω.behaviour j (1, [])).carrier)
    {u u' : SequentVertex} (hu : u ≠ u') :
    LinkAdequate u u' (Ω.behaviour i u).carrier (Ω.behaviour j u').carrier :=
  Ω.linkAdequate_transfer (u := (0, [])) (u' := (1, [])) (by decide) hu h

/-- **Root adequacy gives leaf adequacy**: if every atom is connector-adequate at the root, every
identity link of every formula's η-expansion is adequate, at any two addresses of distinct
conclusions. Unconditional relative to root adequacy: no hypothesis beyond the basis axioms. -/
theorem leafAdequate_of_root
    (h : ∀ i, ConnectorAdequate (Ω.behaviour i (0, [])).carrier (Ω.behaviour i (1, [])).carrier) :
    ∀ (A : Formula) (w w' : SequentVertex), w.1 ≠ w'.1 → Ω.LeafAdequate A A w w'
  | .atom i, _, _, hw => Ω.linkAdequate_of_root (h i) fun e => hw (congrArg Prod.fst e)
  | .negAtom i, _, _, hw => Ω.linkAdequate_of_root (h i) fun e => hw (congrArg Prod.fst e).symm
  | .tensor a b, _, _, hw => ⟨leafAdequate_of_root h a _ _ hw, leafAdequate_of_root h b _ _ hw⟩
  | .par a b, _, _, hw => ⟨leafAdequate_of_root h a _ _ hw, leafAdequate_of_root h b _ _ hw⟩

/-- **η-expansion from the atomic axioms**: if the axiom vehicle lies in `⟦⊢ Xᵢ, Xᵢ^⊥⟧` for every
atom, the η-expanded vehicle `ξ_A` lies in `⟦⊢ A, A^⊥⟧` for every formula `A`. #305's
`etaVehicle_mem` with its leafwise hypothesis discharged. -/
theorem etaVehicle_mem_of_root
    (h : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) (A : Formula) :
    (Ω.sequent [A, A.dual]).carrier (etaVehicle A (0, []) (1, [])) :=
  Ω.etaVehicle_mem A
    (Ω.leafAdequate_of_root (fun i => (Ω.axiomVehicle_mem_iff i).mp (h i)) A _ _ (by decide))

/-- **And conversely**: a basis realises every η-expansion exactly when it realises every atomic
axiom, `ξ_{Xᵢ}` being the axiom vehicle. -/
theorem etaVehicle_mem_iff_axioms :
    (∀ A : Formula, (Ω.sequent [A, A.dual]).carrier (etaVehicle A (0, []) (1, []))) ↔
      ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle :=
  ⟨fun h i => h (.atom i), Ω.etaVehicle_mem_of_root⟩

/-- **Mismatched atoms at the leaves**: #304's `ConnectorAdequate.mix` moved to any two distinct
addresses. If the atoms `i` and `j` are root-adequate, `Ω i u` and `Ω j u'` are link-adequate at
`u`, `u'`. -/
theorem linkAdequate_mix_of_root {i j : Nat}
    (hi : ConnectorAdequate (Ω.behaviour i (0, [])).carrier (Ω.behaviour i (1, [])).carrier)
    (hj : ConnectorAdequate (Ω.behaviour j (0, [])).carrier (Ω.behaviour j (1, [])).carrier)
    {u u' : SequentVertex} (hu : u ≠ u') :
    LinkAdequate u u' (Ω.behaviour i u).carrier (Ω.behaviour j u').carrier := by
  have hB := (Ω.behaviour i (1, [])).isBehaviour
  have hA' := (Ω.behaviour j (0, [])).isBehaviour
  have hB' := (Ω.behaviour j (1, [])).isBehaviour
  rw [Ω.sites_eq] at hB hA' hB'
  exact Ω.linkAdequate_of_root (hi.mix hB hA' hB' hj) hu

/-- **Same shape**: the same connective tree and leaf polarities, whatever the atom indices. -/
def SameShape : Formula → Formula → Prop
  | .atom _, .atom _ => True
  | .negAtom _, .negAtom _ => True
  | .tensor a b, .tensor c d => SameShape a c ∧ SameShape b d
  | .par a b, .par c d => SameShape a c ∧ SameShape b d
  | _, _ => False

/-- **Mismatched atoms in compound formulas**: if every atom is connector-adequate at the root, the
identity links of `A`'s η-expansion are adequate against any `B` of the same shape, whatever its
atoms. #304's no-go lifted to compound formulas: atom matching is the syntax's. -/
theorem leafAdequate_mismatched_of_root
    (h : ∀ i, ConnectorAdequate (Ω.behaviour i (0, [])).carrier (Ω.behaviour i (1, [])).carrier) :
    ∀ (A B : Formula) (w w' : SequentVertex), w.1 ≠ w'.1 → SameShape A B →
      Ω.LeafAdequate A B w w'
  | .atom i, .atom j, _, _, hw, _ =>
      Ω.linkAdequate_mix_of_root (h i) (h j) fun e => hw (congrArg Prod.fst e)
  | .negAtom i, .negAtom j, _, _, hw, _ =>
      Ω.linkAdequate_mix_of_root (h j) (h i) fun e => hw (congrArg Prod.fst e).symm
  | .tensor a b, .tensor c d, _, _, hw, hs =>
      ⟨leafAdequate_mismatched_of_root h a c _ _ hw hs.1,
        leafAdequate_mismatched_of_root h b d _ _ hw hs.2⟩
  | .par a b, .par c d, _, _, hw, hs =>
      ⟨leafAdequate_mismatched_of_root h a c _ _ hw hs.1,
        leafAdequate_mismatched_of_root h b d _ _ hw hs.2⟩
  | .atom _, .negAtom _, _, _, _, hs => nomatch hs
  | .atom _, .tensor _ _, _, _, _, hs => nomatch hs
  | .atom _, .par _ _, _, _, _, hs => nomatch hs
  | .negAtom _, .atom _, _, _, _, hs => nomatch hs
  | .negAtom _, .tensor _ _, _, _, _, hs => nomatch hs
  | .negAtom _, .par _ _, _, _, _, hs => nomatch hs
  | .tensor _ _, .atom _, _, _, _, hs => nomatch hs
  | .tensor _ _, .negAtom _, _, _, _, hs => nomatch hs
  | .tensor _ _, .par _ _, _, _, _, hs => nomatch hs
  | .par _ _, .atom _, _, _, _, hs => nomatch hs
  | .par _ _, .negAtom _, _, _, _, hs => nomatch hs
  | .par _ _, .tensor _ _, _, _, _, hs => nomatch hs

/-- **η-expansion accepts mismatched compound sequents**: if every atomic axiom is realised, `ξ_A`
lies in `⟦⊢ A, B^⊥⟧` for every `B` of the same shape as `A`, whatever its atoms. So the semantics
does not enforce atom matching for compound identities either; that is the typing layer's. -/
theorem etaVehicle_mem_mismatched_of_root
    (h : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) (A B : Formula)
    (hs : SameShape A B) :
    (Ω.sequent [A, B.dual]).carrier (etaVehicle A (0, []) (1, [])) :=
  Ω.etaVehicle_mem_mismatched A B
    (Ω.leafAdequate_mismatched_of_root (fun i => (Ω.axiomVehicle_mem_iff i).mp (h i)) A B _ _
      (by decide) hs)

end LocatedBasis

end TranscendentalSyntax.MLL
