import Calibration.LocatedCompositionExamples
import Calibration.LocatedStructuralCompletenessExamples
import TranscendentalSyntax.LocatedCut
import TranscendentalSyntax.LocatedDenotationalCut

/-!
# The denotational cut fails under pairwise consumption, in Lean, and flip-closed bases

A calibration of `LocatedDenotationalCut` and `LocatedPolarityFlip` (#58, C3), the gate #312's
review set (sections 3 and 5). A reconstruction (#58's evidence label 6), in #292's linear base at
the stable sites (counting classes), on the library's ray-injective execution, which ES2022
Def 2.16 does not ask for, under `hMGU`. `(k, π)` is the address site of the leaf `π` of the
conclusion at index `k`; `l`, `r` are the two branches.

**The basis** (`cutBasis`): `E_w = {∅, [+s(X)]}^⊥⊥` for the atom `Z₀` (index `0`) at every
address, #303's `P_w = {[+s(X)] + [+s(X)]}^⊥` (`posBasis`'s behaviour, no negative ray) for every
other atom, #302's adapter by transpositions. It realises every atomic axiom (`cutBasis_axiom`):
`[+s₀(X)] ∈ E₀` and `[+s₁(X)] ∈ E₁^⊥` (`connectorAdequate_of_siteStars`), and #303 for `P`.

**The counterexample** (`denotational_counterexample`). Its scope: a failure of denotational cut
for arbitrary semantic members under pairwise consumption, over an atomic-axiom-adequate basis.
`P` is accepted only because of #304/#306's atom-blindness and is not a proof-net well typed for
`Γ, A`; `Q` is not a translation of a derivable sequent. And `cutBasis` mixes atom 0's
`{∅,[+s]}^⊥⊥` with #303's `posBasis` behaviour, which fails #307's atomic test condition; it is not
shown to meet that condition and is not flip-closed. So this does not refute denotational cut
over `oneRayBasis`, over bases with both identity and switching adequacy, over flip-closed bases,
or for typed proof-net translations; nor ES2022 Thm 4.19 or 6.12, nor source-level cut, since
`cutWiring` is not identified with Def 4.17's cut constellation. #312's by-hand example with `A` a
tensor's dual: `Γ = Z₀ ⊗ Z₀` at `0`, `A = X₁^⊥ ⅋ X₁^⊥` at `1`, `A^⊥ = X₁ ⊗ X₁`, `Δ` empty.
- `P = [+(0,l), +(1,l)] + [+(0,r), +(1,r)] ∈ ⟦⊢ Γ, A⟧` (`P_mem`): `P` is #305's η-expanded vehicle
  `ξ_Γ`, and #306's no-go (`etaVehicle_mem_mismatched_of_root`) puts it in `⟦⊢ Γ, B^⊥⟧` for
  `B = X₁ ⊗ X₁` of the same shape. It is a vehicle of mismatched atoms, not a translation of a
  well-typed proof-net.
- `Q = [+(0,l), +(0,r)] ∈ ⟦⊢ A^⊥⟧ = P_{(0,l)} ⊗ P_{(0,r)}` (`Q_mem`): a test of the tensor is
  orthogonal to `[+(0,l)] + [+(0,l)]` and `[+(0,r)] + [+(0,r)]`, so has no negative ray, and has no
  link with `Q`. `Q` is a semantic element: `⊢ X₁ ⊗ X₁` has no proof. It is relocated to the
  index `2` (`Q'_eq`, #312's `SiteRelocation.reindex`).
- **Admissible** (`composite_admissible`): `P ⊎ K_A ⊎ Q′`, with #312's `K_A = [−(1,l), −(2,l)] +
  [−(1,r), −(2,r)]` (`K_eq`), is, up to presentation (`composite_equiv`), a path of five stars in
  the linear base at `Γ`'s sites and the interface, consuming the interface. So #312's
  `composition_linearAt` puts its execution in `𝒰_L` at `Γ`'s sites.
- **Not in `⟦⊢ Γ⟧`** (`composite_not_mem`): `T = [−(0,l), −(0,r)] ∈ ⟦⊢ Γ⟧^⊥` (`T_mem`: joined
  through `T`'s star, members of `E_{(0,l)}` and `E_{(0,r)}` stay linear, `universeAt_joined`), and
  the composite with `T` is a six-star cycle (`l₆_cyclic`), with at most one partner for each ray,
  so it has infinitely many classes. #292's execution invariance for the linear pair
  (`seesExecution_orthogonalFinClasses`) carries this to `Ex(P ⊎ K_A ⊎ Q′) ⊎ T`, which is
  therefore not in `𝒰`. The execution itself is not computed: by hand it is `[+(0,l), +(0,r)]`.

**Why no smaller variant** (by hand). `A` needs two leaves: with `A` atomic and `Δ` empty, an
admissible `Q` has one selected ray, `+m(X)`, and `Ex(P ⊎ K_A ⊎ Q)` is `P` with its one interface
ray erased; for every test `T_Γ`, `∅ ∈ ⟦A⟧^⊥` makes `T_Γ ⊎ ∅` a test of `⟦⊢ Γ, A⟧`, and erasing a ray
that no link reaches keeps `P ⊎ T_Γ` linear, so the cut holds, whatever the basis. `Γ` needs two
sites joined by a tensor: at one site, a test with a negative ray gives it two partners against two
positive rays, whether in one star or two, so `[+s, +s]` and `[+s] + [+s]` are not told apart; and
`[+g₁, +g₂] ∈ E ⅋ E`, so `Γ` must be a tensor for `[−g₁, −g₂]` to be a test. Over `posBasis` at
`Z₀` the test `[−g₁, −g₂]` fails: `P_s` holds `[+s] + [+s]`. #312's note had `A = X₁ ⅋ X₁` and
`Q ∈ X₁^⊥ ⊗ X₁^⊥`; this module takes `A = X₁^⊥ ⅋ X₁^⊥` so that `P` is an η-expanded vehicle and
#306's no-go gives its membership. The polarity point is the same: by hand, `Ex(K_A ⊎ Q′)` is
`[−(1,l), −(1,r)]`, `Q` flipped and relocated, which `[+(1,l)] + [+(1,l)] ⊎ ∅`, a test of
`⟦A^⊥⟧ = P ⊗ P` at `1`, gives two partners.

**Flip-closed bases** (Lean): `oneRayBasis` is flip-closed (`oneRayBasis_flipClosed`) and
`posBasis` is not (`posBasis_not_flipClosed`). The transport condition cannot hold for every member
of an interpretation, over any basis (`transport_empty_not_mem`): `∅ ∈ ⟦⊢ A^⊥⟧`, and
`Ex(K_A ⊎ ∅)` keeps `K_A`'s rays at `A^⊥`'s index, so it is not in `⟦A^⊥⟧` at `A`'s address.

**What is not claimed.** No semantic cut rule over any basis; the sufficiency of the transport
condition, and its holding for admissible premises over flip-closed bases, are by hand
(`LocatedDenotationalCut`). `E` is not flip-closed, and the counterexample says nothing about
flip-closed bases. Not ES2022 Thm 6.12.
-/

namespace TranscendentalSyntax.MLL.LocatedDenotationalCutExamples

open SourceStellar ProofStructure RelocationNaturalityExamples AxiomRealisationExamples
  LocatedStructuralCompletenessExamples SequentTestsExamples

/-! ## Binary stars at the stable sites, as data -/

/-- **An end**: a polarity and a site, the ray `±ℓ(X)`. -/
abbrev End := Bool × StableSite

/-- The ray of an end. -/
abbrev endRay (e : End) : Term signature := stableRay e.1 e.2

/-- The binary star of two ends. -/
abbrev endsStar (e : End × End) : RawStar signature := binaryStar (endRay e.1) (endRay e.2)

/-- **The ends of a list of binary stars**, star by star. -/
def ends : List (End × End) → List End
  | [] => []
  | e :: l => e.1 :: e.2 :: ends l

/-- **The constellation of a list of binary stars.** -/
def ofEnds (l : List (End × End)) : RawConstellation signature :=
  RawConstellation.ofList (l.map endsStar)

theorem length_ends : ∀ l : List (End × End), (ends l).length = 2 * l.length
  | [] => rfl
  | _ :: l => by simp [ends, length_ends l]; omega

/-- **The ray at a reference** is the ray of the end at `2 i + m`. -/
theorem rayRef_ofEnds : ∀ (l : List (End × End)) (i m : Nat),
    (ofEnds l).rayRef i m = if m < 2 then ((ends l)[2 * i + m]?).map endRay else none
  | [], i, m => by
      by_cases hm : m < 2 <;>
        simp [hm, RawConstellation.rayRef, ofEnds, RawConstellation.ofList, ends]
  | e :: l, 0, m => by
      by_cases hm : m < 2
      · have hm' : m = 0 ∨ m = 1 := by omega
        rcases hm' with rfl | rfl <;>
          simp [RawConstellation.rayRef, ofEnds, RawConstellation.ofList, ends, binaryStar]
      · simp [hm, RawConstellation.rayRef, ofEnds, RawConstellation.ofList, binaryStar]
  | e :: l, i + 1, m => by
      have ih := rayRef_ofEnds l i m
      unfold ofEnds RawConstellation.rayRef at ih ⊢
      simp only [RawConstellation.ofList, List.map_cons, List.getElem?_cons_succ] at ih ⊢
      rw [ih]
      by_cases hm : m < 2
      · simp only [hm, ↓reduceIte, ends]
        rw [show 2 * (i + 1) + m = (2 * i + m) + 1 + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_cons_succ]
      · simp [hm]

/-- **An indexed ray is the ray of its end.** -/
theorem ray_ofEnds {l : List (End × End)} {i : Nat} (r : IndexedRay (ofEnds l) i) :
    ∃ e, (ends l)[2 * i + r.index.val]? = some e ∧ r.index.val < 2 ∧ r.value = endRay e := by
  have h := r.rayRef_eq
  rw [rayRef_ofEnds] at h
  by_cases hm : r.index.val < 2
  · rw [ite_eq_left_iff.mpr fun h' => absurd hm h'] at h
    obtain ⟨e, he, hv⟩ := Option.map_eq_some_iff.mp h
    exact ⟨e, he, hm, hv.symm⟩
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' hm] at h
    cases h

/-- **Ends are their rays**: `±ℓ(X)` determines its sign and site. -/
theorem endRay_injective {e e' : End} (h : endRay e = endRay e') : e = e' := by
  obtain ⟨b, ℓ⟩ := e
  obtain ⟨b', ℓ'⟩ := e'
  unfold endRay stableRay colouredBy at h
  injection h with hh
  injection hh with hb hf
  exact Prod.ext hb (StableSite.colour_injective hf)

/-- **Two ends are linked exactly when they are at one site with opposite signs.** -/
theorem dual_endRay_iff {e e' : End} :
    Dual selectStable (endRay e) (endRay e') ↔ e' = (!e.1, e.2) := by
  obtain ⟨b, ℓ⟩ := e
  obtain ⟨b', ℓ'⟩ := e'
  show Dual selectStable (stableRay b ℓ) (stableRay b' ℓ') ↔ (b', ℓ') = (!b, ℓ)
  rw [dual_stableRay_iff]
  constructor
  · rintro ⟨-, -, rfl, rfl⟩
    simp
  · intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, by simp, rfl⟩

private theorem getElem?_inj {l : List End} (h : l.Nodup) {p q : Nat} {e : End}
    (hp : l[p]? = some e) (hq : l[q]? = some e) : p = q := by
  obtain ⟨hp', -⟩ := List.getElem?_eq_some_iff.mp hp
  exact h.eq_of_getElem?_eq hp' (hp.trans hq.symm)

/-- **Distinct ends give at most one partner for each ray.** -/
theorem atMostOnePartner_ofEnds {l : List (End × End)} (h : (ends l).Nodup) :
    (ofEnds l).AtMostOnePartner selectStable := by
  rw [RawConstellation.atMostOnePartner_iff_refs]
  intro a b c v w w' ha hb hc hw hw'
  rw [rayRef_ofEnds] at ha hb hc
  by_cases h₁ : a.2 < 2 <;> by_cases h₂ : b.2 < 2 <;> by_cases h₃ : c.2 < 2 <;>
    simp only [h₁, h₂, h₃, ↓reduceIte, reduceCtorEq] at ha hb hc
  obtain ⟨ea, hea, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨eb, heb, rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨ec, hec, rfl⟩ := Option.map_eq_some_iff.mp hc
  rw [dual_endRay_iff] at hw hw'
  subst hw hw'
  have := getElem?_inj h heb hec
  exact Prod.ext (by omega) (by omega)

theorem ends_getElem?_even : ∀ (l : List (End × End)) (i : Nat),
    (ends l)[2 * i]? = (l[i]?).map Prod.fst
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | e :: l, i + 1 => by
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
      exact ends_getElem?_even l i

theorem ends_getElem?_odd : ∀ (l : List (End × End)) (i : Nat),
    (ends l)[2 * i + 1]? = (l[i]?).map Prod.snd
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | e :: l, i + 1 => by
      rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by omega]
      exact ends_getElem?_odd l i

/-- **Every end is the end of a ray.** -/
theorem ray_of_mem_ends {l : List (End × End)} {e : End} (h : e ∈ ends l) :
    ∃ (j : Nat) (s : IndexedRay (ofEnds l) j), s.value = endRay e := by
  obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem h
  have hr : (ofEnds l).rayRef (p / 2) (p % 2) = some (endRay e) := by
    rw [rayRef_ofEnds, ite_eq_left_iff.mpr fun h' => absurd (Nat.mod_lt _ (by decide)) h',
      show 2 * (p / 2) + p % 2 = p by omega, List.getElem?_eq_getElem hp, hpe]
    rfl
  obtain ⟨s, -, hs⟩ := RawConstellation.exists_ray_of_rayRef hr
  exact ⟨_, s, hs⟩

theorem site_of_endRay {ℓ : StableSite} {e : End} (h : stableLocations.At ℓ (endRay e)) :
    ℓ = e.2 :=
  stableLocations_colourSeparated h (stableRay_at e.1 e.2) (f := e.2.colour) rfl rfl

/-- **Located at the sites of its ends.** -/
theorem locatedAt_ofEnds {l : List (End × End)} {L : StableSite → Prop}
    (h : ∀ e ∈ ends l, L e.2) : stableLocations.LocatedAt L selectStable (ofEnds l) := by
  intro i r _
  obtain ⟨e, he, -, hv⟩ := ray_ofEnds r
  exact ⟨e.2, h e (List.mem_of_getElem? he), hv ▸ stableRay_at _ _⟩

theorem objective_ofEnds (l : List (End × End)) : (ofEnds l).Objective := by
  intro i r
  obtain ⟨e, -, -, hv⟩ := ray_ofEnds r
  rw [hv]
  exact objectiveRay_colouredBy plainTerm_X

theorem supportBelow_ofEnds (l : List (End × End)) : (ofEnds l).SupportBelow l.length :=
  fun i hi => by
    have := RawConstellation.ofList_isSome_iff.mp hi
    simpa using this

/-- **Every ray at a site of `C` has its partner**: `C`'s ends come in opposite pairs. -/
theorem consumes_ofEnds {l : List (End × End)} {C : StableSite → Prop}
    (h : ∀ e ∈ ends l, C e.2 → (!e.1, e.2) ∈ ends l) : Consumes (ofEnds l) C := by
  intro i r _ ⟨ℓ, hℓ, hat⟩
  obtain ⟨e, he, -, hv⟩ := ray_ofEnds r
  rw [hv] at hat
  obtain rfl := site_of_endRay hat
  obtain ⟨j, s, hs⟩ := ray_of_mem_ends (h e (List.mem_of_getElem? he) hℓ)
  exact ⟨j, s, by rw [hv, hs]; exact dual_endRay_iff.mpr rfl⟩

/-! ### Acyclicity through an orientation -/

/-- **The colours of the sites in `Is`.** -/
def sitesSel (Is : List StableSite) : Bool → Nat → Prop := fun _ f => ∃ ℓ ∈ Is, f = ℓ.colour

theorem dual_endRay_sitesSel_iff {Is : List StableSite} {e e' : End} :
    Dual (sitesSel Is) (endRay e) (endRay e') ↔ e.2 ∈ Is ∧ e' = (!e.1, e.2) := by
  obtain ⟨b, ℓ⟩ := e
  obtain ⟨b', ℓ'⟩ := e'
  show Dual _ (stableRay b ℓ) (stableRay b' ℓ') ↔ ℓ ∈ Is ∧ (b', ℓ') = (!b, ℓ)
  rw [dual_stableRay_iff]
  constructor
  · rintro ⟨⟨ℓ₀, h₀, e₀⟩, -, rfl, rfl⟩
    exact ⟨StableSite.colour_injective e₀ ▸ h₀, by simp⟩
  · rintro ⟨hℓ, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨_, hℓ, rfl⟩, ⟨_, hℓ, rfl⟩, by simp, rfl⟩

theorem hasSelectedColour_endRay_sitesSel {Is : List StableSite} {e : End} :
    HasSelectedColour (sitesSel Is) (endRay e) ↔ e.2 ∈ Is := by
  constructor
  · rintro (⟨ℓ₀, h₀, e₀⟩ | ⟨_, h⟩)
    · exact StableSite.colour_injective e₀ ▸ h₀
    · exact h.elim
  · exact fun h => Or.inl ⟨_, h, rfl⟩

/-- **The site colours and the colours of `Is` select the same links** when every link is at a
site of `Is`. -/
theorem sameLinks_ofEnds {l : List (End × End)} {Is : List StableSite}
    (h : ∀ e ∈ ends l, (!e.1, e.2) ∈ ends l → e.2 ∈ Is) :
    (ofEnds l).SameLinks selectStable (sitesSel Is) := by
  intro i j r s
  obtain ⟨e, he, -, hv⟩ := ray_ofEnds r
  obtain ⟨e', he', -, hv'⟩ := ray_ofEnds s
  rw [hv, hv', dual_endRay_iff, dual_endRay_sitesSel_iff]
  constructor
  · intro hd
    refine ⟨h e (List.mem_of_getElem? he) ?_, hd⟩
    rw [← hd]
    exact List.mem_of_getElem? he'
  · exact And.right

/-- **Unique partners for the colours of `Is`.** -/
theorem uniquePartners_ofEnds {l : List (End × End)} {Is : List StableSite}
    (hnd : (ends l).Nodup) (h : ∀ e ∈ ends l, e.2 ∈ Is → (!e.1, e.2) ∈ ends l) :
    (ofEnds l).UniquePartners (sitesSel Is) := by
  intro i r hr
  obtain ⟨e, he, -, hv⟩ := ray_ofEnds r
  rw [hv, hasSelectedColour_endRay_sitesSel] at hr
  obtain ⟨j, s, hs⟩ := ray_of_mem_ends (h e (List.mem_of_getElem? he) hr)
  refine ⟨j, s, by rw [hv, hs]; exact dual_endRay_sitesSel_iff.mpr ⟨hr, rfl⟩, fun j' s' hd => ?_⟩
  have hone : (ofEnds l).AtMostOnePartner (sitesSel Is) :=
    RawConstellation.AtMostOnePartner.mono (fun _ _ ⟨ℓ, _, e⟩ => ⟨ℓ, e⟩) (atMostOnePartner_ofEnds hnd)
  exact hone r s' s hd (by rw [hv, hs]; exact dual_endRay_sitesSel_iff.mpr ⟨hr, rfl⟩)

/-- **The rank check**: a link from an end of `ups` climbs, by `rank`, from its star to its
partner's. -/
def rankCheck (E ups : List End) (rank : Nat → Nat) : Bool :=
  (List.range E.length).all fun p => (List.range E.length).all fun q =>
    match E[p]?, E[q]? with
    | some e, some e' =>
        !(decide (e ∈ ups) && decide (e' = (!e.1, e.2))) || decide (rank (p / 2) < rank (q / 2))
    | _, _ => true

theorem rankCheck_spec {E ups : List End} {rank : Nat → Nat} (h : rankCheck E ups rank = true)
    {p q : Nat} {e : End} (hp : E[p]? = some e) (hu : e ∈ ups) (hq : E[q]? = some (!e.1, e.2)) :
    rank (p / 2) < rank (q / 2) := by
  have hp' := (List.getElem?_eq_some_iff.mp hp).1
  have hq' := (List.getElem?_eq_some_iff.mp hq).1
  unfold rankCheck at h
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h p (List.mem_range.mpr hp'))
    q (List.mem_range.mpr hq')
  rw [hp, hq] at h'
  simpa [hu] using h'

/-- **Acyclicity by an orientation of the links towards a root**: unique partners for the
colours of `Is`, which select every link; each link has one end in `ups`; each star has at most
one end in `ups`; and the links from `ups` climb by `rank` (#207's `dependencyAcyclic_of_oriented`). -/
theorem dependencyAcyclic_ofEnds {l : List (End × End)} (Is : List StableSite) (ups : List End)
    (rank : Nat → Nat) (hnd : (ends l).Nodup)
    (hpart : ∀ e ∈ ends l, e.2 ∈ Is → (!e.1, e.2) ∈ ends l)
    (hsame : ∀ e ∈ ends l, (!e.1, e.2) ∈ ends l → e.2 ∈ Is)
    (hor : ∀ e ∈ ends l, e.2 ∈ Is → (e ∈ ups ↔ (!e.1, e.2) ∉ ups))
    (hone : ∀ e ∈ l, ¬ (e.1 ∈ ups ∧ e.2 ∈ ups))
    (hrank : rankCheck (ends l) ups rank = true) :
    DependencyAcyclic (ofEnds l) selectStable := by
  let pos : Term signature → Prop := fun t => ∃ e ∈ ups, t = endRay e
  have hpos : ∀ e, pos (endRay e) ↔ e ∈ ups := fun e =>
    ⟨fun ⟨e', h', he⟩ => endRay_injective he ▸ h', fun h => ⟨e, h, rfl⟩⟩
  have hup : (ofEnds l).UniquePartners (sitesSel Is) := uniquePartners_ofEnds hnd hpart
  have hor' : (ofEnds l).Oriented (sitesSel Is) pos := by
    intro i j r s hd
    obtain ⟨e, he, -, hv⟩ := ray_ofEnds r
    obtain ⟨e', -, -, hv'⟩ := ray_ofEnds s
    rw [hv, hv'] at hd ⊢
    obtain ⟨hI, rfl⟩ := dual_endRay_sitesSel_iff.mp hd
    rw [hpos, hpos]
    exact hor e (List.mem_of_getElem? he) hI
  have hone' : (ofEnds l).AtMostOnePositive (sitesSel Is) pos := by
    intro i r s _ _ hr hs
    obtain ⟨e, he, hm, hv⟩ := ray_ofEnds r
    obtain ⟨e', he', hm', hv'⟩ := ray_ofEnds s
    rw [hv, hpos] at hr
    rw [hv', hpos] at hs
    refine Classical.byContradiction fun hne => ?_
    have hi : i < l.length := by
      have := (List.getElem?_eq_some_iff.mp he).1
      rw [length_ends] at this
      omega
    have h0 : ∀ m : Nat, m < 2 → (m = 0 ∨ m = 1) := fun m hm => by omega
    refine hone l[i] (List.getElem_mem hi) ?_
    have e0 := ends_getElem?_even l i
    have e1 := ends_getElem?_odd l i
    rw [List.getElem?_eq_getElem hi] at e0 e1
    rcases h0 _ hm with h₁ | h₁ <;> rcases h0 _ hm' with h₂ | h₂
    · exact absurd (h₁.trans h₂.symm) hne
    · rw [h₁, Nat.add_zero, e0] at he
      rw [h₂, e1] at he'
      exact ⟨(Option.some.inj he) ▸ hr, (Option.some.inj he') ▸ hs⟩
    · rw [h₂, Nat.add_zero, e0] at he'
      rw [h₁, e1] at he
      exact ⟨(Option.some.inj he') ▸ hs, (Option.some.inj he) ▸ hr⟩
    · exact absurd (h₁.trans h₂.symm) hne
  have step : ∀ {x y : Nat} {k : Nat × Nat}, (ofEnds l).UpStep (sitesSel Is) pos x y k →
      rank x < rank y := by
    rintro x y k ⟨r, s, hr, hd, -⟩
    obtain ⟨e, he, hm, hv⟩ := ray_ofEnds r
    obtain ⟨e', he', hm', hv'⟩ := ray_ofEnds s
    rw [hv, hpos] at hr
    rw [hv, hv'] at hd
    obtain ⟨-, rfl⟩ := dual_endRay_sitesSel_iff.mp hd
    have := rankCheck_spec hrank he hr he'
    rwa [show (2 * x + r.index.val) / 2 = x by omega,
      show (2 * y + s.index.val) / 2 = y by omega] at this
  have path : ∀ {x m y : Nat} {k : Nat × Nat}, (ofEnds l).UpPath (sitesSel Is) pos x m y k →
      rank x + m ≤ rank y := by
    intro x m y k hp
    induction hp with
    | nil => omega
    | snoc _ hs ih => have := step hs; omega
  have hac : (ofEnds l).UpAcyclic (sitesSel Is) pos := fun x m k hp => by
    have := path hp
    omega
  have hB := hup.dependencyAcyclic_of_oriented hor' hone' hac
  exact DependencyAcyclic.of_linkCorrespondence
    (RawConstellation.SameLinks.recolouring (sameLinks_ofEnds hsame)).toLinkCorrespondence hB

/-! ## The basis: `{∅, [+s(X)]}^⊥⊥` for `Z₀`, #303's `P` for the other atoms -/

/-- **`{∅, [+s(X)]}`** at the address site of `w`. -/
def posOneTests (w : SequentVertex) : PreBehaviour signature :=
  fun Φ => Φ = emptyConstellation signature ∨ Φ = single true (.address w)

theorem posOneTests_mem {w : SequentVertex} :
    ∀ Φ, posOneTests w Φ → stableLocations.UniverseAt selectStable linearBase (addressSite w) Φ
  | _, .inl rfl => (Locations.isPole_universeAt baseUniverse_linearBase _).hasEmptyTest.1
  | _, .inr rfl => single_mem true w

/-- **`E_w = {∅, [+s(X)]}^⊥⊥`** at the address site of `w`. -/
def posOne (w : SequentVertex) : IndexedBehaviour linearBase :=
  ⟨addressSite w, negAt linearBase (addressSite w) (negAt linearBase (addressSite w)
    (posOneTests w)), isBehaviourAt_negAt fun _ h => h.1⟩

/-- **Its negation is `{∅, [+s(X)]}^⊥`.** -/
theorem posOne_neg (w : SequentVertex) :
    negAt linearBase (addressSite w) (posOne w).carrier =
      negAt linearBase (addressSite w) (posOneTests w) :=
  negAt_negAt baseUniverse_linearBase (isBehaviourAt_negAt posOneTests_mem)

/-- **`[+s(X)] ∈ E_w`.** -/
theorem single_posOne (w : SequentVertex) : (posOne w).carrier (single true (.address w)) := by
  have hP := Locations.isPole_universeAt (Λ := stableLocations) baseUniverse_linearBase
    (addressSite w)
  exact ⟨single_mem true w, fun t ht => (hP.congr (RawConstellation.disjointUnion_comm _ _)).mp
    (ht.2 _ (.inr rfl))⟩

/-- **Both one-ray stars are tests of `E_w`**: `[±s(X)] ∈ E_w^⊥`. -/
theorem single_neg_posOne (b : Bool) (w : SequentVertex) :
    negAt linearBase (addressSite w) (posOne w).carrier (single b (.address w)) := by
  rw [posOne_neg]
  have hP := Locations.isPole_universeAt (Λ := stableLocations) baseUniverse_linearBase
    (addressSite w)
  refine ⟨single_mem b w, ?_⟩
  rintro _ (rfl | rfl)
  · exact (hP.congr (RawConstellation.disjointUnion_empty_left _).symm).mp (single_mem b w)
  · cases b
    · exact pair_mem true w
    · exact double_mem rfl

/-- **Relocation sends `E` at `w` to `E` at `w'`.** -/
theorem image_posOne (ρ : SiteRelocation) {w w' : SequentVertex}
    (h : ρ.map (.address w) = .address w') :
    PreBehaviour.image ρ.relocate (posOne w).carrier = (posOne w').carrier := by
  show PreBehaviour.image ρ.relocate (negAt linearBase (addressSite w)
      (negAt linearBase (addressSite w) (posOneTests w))) = negAt linearBase (addressSite w')
      (negAt linearBase (addressSite w') (posOneTests w'))
  rw [SiteRelocation.image_negAt ρ (fun _ hZ => SiteRelocation.linearConstellations_relocate_iff hZ)
      (fun Φ hΦ => SitePrefixed.of_locatedAt hΦ.1.2),
    SiteRelocation.image_negAt ρ (fun _ hZ => SiteRelocation.linearConstellations_relocate_iff hZ)
      (fun Φ hΦ => SitePrefixed.of_locatedAt (posOneTests_mem Φ hΦ).2),
    imageSites_addressSite h]
  have hT : PreBehaviour.image ρ.relocate (posOneTests w) = posOneTests w' := by
    funext Φ
    apply propext
    constructor
    · rintro ⟨_, (rfl | rfl), rfl⟩
      · exact .inl (relocate_empty ρ)
      · exact .inr (by rw [relocate_single', h])
    · rintro (rfl | rfl)
      · exact ⟨_, .inl rfl, relocate_empty ρ⟩
      · exact ⟨_, .inr rfl, by rw [relocate_single', h]⟩
  rw [hT]

/-- **The basis of the counterexample**: `E` for the atom `Z₀`, #303's `P` for every other atom,
#302's adapter by transpositions. -/
def cutBasis : LocatedBasis linearBase where
  behaviour
    | 0, w => posOne w
    | _ + 1, w => positive w
  sites_eq
    | 0, _ => rfl
    | _ + 1, _ => rfl
  adapter
    | 0, w, w' => ⟨SiteRelocation.swap (.address w) (.address w'),
        SiteRelocation.swap_map_left _ _,
        (image_posOne _ (SiteRelocation.swap_map_left _ _)).symm⟩
    | _ + 1, w, w' => ⟨SiteRelocation.swap (.address w) (.address w'),
        SiteRelocation.swap_map_left _ _,
        (image_positive _ (SiteRelocation.swap_map_left _ _)).symm⟩

/-- **It realises every atomic axiom**: `E` by `[+s₀(X)] ∈ E₀` and `[+s₁(X)] ∈ E₁^⊥`
(`connectorAdequate_of_siteStars`), `P` by #303. -/
theorem cutBasis_axiom : ∀ i, (cutBasis.sequent [.atom i, .negAtom i]).carrier axiomVehicle
  | 0 => (cutBasis.axiomVehicle_mem_iff 0).mpr
      (connectorAdequate_of_siteStars (single_posOne (0, [])) (single_neg_posOne true (1, [])))
  | _ + 1 => (cutBasis.axiomVehicle_mem_iff _).mpr posBasis_adequate

/-! ## The sequents, the premises and the cut -/

/-- `Γ = Z₀ ⊗ Z₀`. -/
abbrev Γ : Formula := .tensor (.atom 0) (.atom 0)

/-- `A = X₁^⊥ ⅋ X₁^⊥`, so `A^⊥ = X₁ ⊗ X₁`. -/
abbrev A : Formula := .par (.negAtom 1) (.negAtom 1)

theorem A_dual : A.dual = .tensor (.atom 1) (.atom 1) := rfl

/-- The address site `(k, [b])`. -/
abbrev site (k : Nat) (b : Branch) : StableSite := .address (k, [b])

/-- **`P = ξ_Γ`**, #305's η-expanded vehicle of `Γ` at `0` and `1`:
`[+(0,l)(X), +(1,l)(X)] + [+(0,r)(X), +(1,r)(X)]`. -/
def P : RawConstellation signature := etaVehicle Γ (0, []) (1, [])

/-- **`P ∈ ⟦⊢ Γ, A⟧`** over `cutBasis`: #306's no-go, `ξ_Γ ∈ ⟦⊢ Γ, B^⊥⟧` for `B = X₁ ⊗ X₁` of
the same shape, as every atomic axiom is realised. -/
theorem P_mem : (cutBasis.sequent [Γ, A]).carrier P :=
  cutBasis.etaVehicle_mem_mismatched_of_root cutBasis_axiom Γ (.tensor (.atom 1) (.atom 1))
    ⟨trivial, trivial⟩

/-- **`Q = [+(0,l)(X), +(0,r)(X)]`**, at the index `0`. -/
def Q : RawConstellation signature := ofEnds [((true, site 0 .left), (true, site 0 .right))]

/-- **A member of `𝒰_L` that a pre-tensor member with two positive rays at each site of `L` sees
with at most one partner has no negative ray**: a negative ray would have two partners. -/
theorem signed_of_twoPositive {L : StableSite → Prop} {m : RawConstellation signature}
    (hl : stableLocations.LocatedAt L selectStable m)
    (h : ∀ ℓ, L ℓ → ∃ X : RawConstellation signature,
      (X.disjointUnion m).AtMostOnePartner selectStable ∧ ∃ a b : Nat × Nat, a ≠ b ∧
        X.rayRef a.1 a.2 = some (stableRay true ℓ) ∧ X.rayRef b.1 b.2 = some (stableRay true ℓ)) :
    Signed true m := by
  intro i r hsel
  obtain ⟨ℓ, hℓ, hat⟩ := hl r hsel
  obtain ⟨c, hf, y, e⟩ := eq_colouredBy_of_at hat hsel
  cases c with
  | true => exact ⟨_, hf, y, e⟩
  | false =>
    exfalso
    obtain ⟨Y, hY, a, b, hab, ha, hb⟩ := h ℓ hℓ
    have hd : Dual selectStable r.value (stableRay true ℓ) := by
      rw [e]
      exact (dual_colouredBy_iff (.var y) plainTerm_X).mpr
        ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl, fun _ => X, rfl⟩
    rw [RawConstellation.atMostOnePartner_iff_refs] at hY
    have hr : (Y.disjointUnion m).rayRef (2 * i + 1) r.index.val = some r.value := by
      rw [RawConstellation.rayRef_disjointUnion, ite_eq_right_iff.mpr fun h' => absurd h' (by omega),
        show (2 * i + 1) / 2 = i by omega]
      exact r.rayRef_eq
    have href : ∀ c : Nat × Nat, Y.rayRef c.1 c.2 = some (stableRay true ℓ) →
        (Y.disjointUnion m).rayRef (2 * c.1) c.2 = some (stableRay true ℓ) := fun c hc => by
      rw [RawConstellation.rayRef_disjointUnion, ite_eq_left_iff.mpr fun h' => absurd (by omega) h',
        show 2 * c.1 / 2 = c.1 by omega]
      exact hc
    have := hY (2 * i + 1, r.index.val) (2 * a.1, a.2) (2 * b.1, b.2) _ _ _ hr (href a ha)
      (href b hb) hd hd
    simp only [Prod.mk.injEq] at this
    exact hab (Prod.ext (by omega) this.2)

theorem signed_ofEnds {l : List (End × End)} (h : ∀ e ∈ ends l, e.1 = true) :
    Signed true (ofEnds l) := by
  intro i r _
  obtain ⟨e, he, -, hv⟩ := ray_ofEnds r
  refine ⟨_, e.2.colour_colourable, 0, ?_⟩
  rw [hv, ← h e (List.mem_of_getElem? he)]
  rfl

/-- **`Q ∈ ⟦⊢ A^⊥⟧`**, the tensor `P_{(0,l)} ⊗ P_{(0,r)}`: a test of it is orthogonal to
`[+(0,l)(X)] + [+(0,l)(X)]` and to `[+(0,r)(X)] + [+(0,r)(X)]`, so has no negative ray, and with
`Q` it has no link. -/
theorem Q_mem : (cutBasis.sequent [A.dual]).carrier Q := by
  rw [cutBasis.sequent_singleton]
  show tensorAt linearBase (addressSite (0, [.left])) (addressSite (0, [.right]))
    (positive (0, [.left])).carrier (positive (0, [.right])).carrier Q
  have hQloc : stableLocations.LocatedAt
      (sitesUnion (addressSite (0, [.left])) (addressSite (0, [.right]))) selectStable Q :=
    locatedAt_ofEnds fun e he => by
      simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hQs : Signed true Q := signed_ofEnds fun e he => by
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl
  refine ⟨⟨linear_of_signed hQloc (supportBelow_ofEnds _) hQs, hQloc⟩, fun m hm => ?_⟩
  have hsm : Signed true m := signed_of_twoPositive hm.1.2 fun ℓ hℓ => by
    rcases hℓ with rfl | rfl
    · exact ⟨(double true (.address (0, [.left]))).disjointUnion (emptyConstellation signature),
        (hm.2 _ ⟨_, _, positive_double _,
          IndexedBehaviour.empty_mem baseUniverse_linearBase _, rfl⟩).1.2.1,
        (0, 0), (2, 0), by decide, rfl, rfl⟩
    · exact ⟨(emptyConstellation signature).disjointUnion (double true (.address (0, [.right]))),
        (hm.2 _ ⟨_, _, IndexedBehaviour.empty_mem baseUniverse_linearBase _,
          positive_double _, rfl⟩).1.2.1,
        (1, 0), (3, 0), by decide, rfl, rfl⟩
  obtain ⟨N, hN⟩ := hm.1.1.1
  have hloc : stableLocations.LocatedAt
      (sitesUnion (addressSite (0, [.left])) (addressSite (0, [.right]))) selectStable
      (m.disjointUnion Q) := Locations.LocatedAt.disjointUnion hm.1.2 hQloc
  exact ⟨linear_of_signed hloc (ProofStructure.supportBelow_disjointUnion hN (supportBelow_ofEnds _))
    (Signed.disjointUnion hsm hQs), hloc⟩

/-- **`Q` relocated to the index `2`**, past `⊢ Γ`'s index `0` and `A`'s `1`:
`Q′ = [+(2,l)(X), +(2,r)(X)]`. -/
def Q' : RawConstellation signature := ofEnds [((true, site 2 .left), (true, site 2 .right))]

/-- **`Q′` is `Q` with its index `0` moved to `2`** (`SiteRelocation.reindex`). -/
theorem Q'_eq :
    (SiteRelocation.reindex (LocatedCompositionExamples.swapIndex 0 2)
      LocatedCompositionExamples.swapIndex_injective).relocate Q = Q' := by
  show (RawConstellation.ofList [binaryStar (stableRay true (site 0 .left))
    (stableRay true (site 0 .right))]).mapRays _ = _
  rw [RawConstellation.mapRays_ofList]
  show RawConstellation.ofList [⟨2, fun k => SiteRelocation.ray _
    (if k.val = 0 then stableRay true (site 0 .left) else stableRay true (site 0 .right))⟩] = _
  unfold Q' ofEnds
  congr
  funext k
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceIte, SiteRelocation.ray_stableRay]
    rfl
  · simp only [hk, ↓reduceIte, SiteRelocation.ray_stableRay]
    rfl

/-- **The cut wiring `K_A`** between `1` and `2`: `[−(1,l)(X), −(2,l)(X)] + [−(1,r)(X), −(2,r)(X)]`. -/
theorem K_eq : cutWiring A 1 2 =
    ofEnds [((false, site 1 .left), (false, site 2 .left)),
      ((false, site 1 .right), (false, site 2 .right))] := rfl

/-- **The composite's five stars**, in order: `P`'s two, `K_A`'s two, `Q′`. -/
def l₅ : List (End × End) :=
  [((true, site 0 .left), (true, site 1 .left)), ((true, site 0 .right), (true, site 1 .right)),
    ((false, site 1 .left), (false, site 2 .left)), ((false, site 1 .right), (false, site 2 .right)),
    ((true, site 2 .left), (true, site 2 .right))]

/-- **`P ⊎ K_A ⊎ Q′` is the path of `l₅`**, up to equivalence of presentations. -/
noncomputable def composite_equiv :
    (compose P (cutWiring A 1 2) Q').PresentationEquiv (ofEnds l₅) :=
  ((((RawConstellation.ofListAppend [endsStar ((true, site 0 .left), (true, site 1 .left))]
      [endsStar ((true, site 0 .right), (true, site 1 .right))]).symm.disjointUnion
    (RawConstellation.PresentationEquiv.refl (cutWiring A 1 2))).trans
    (RawConstellation.ofListAppend _ _).symm).disjointUnion
    (RawConstellation.PresentationEquiv.refl Q')).trans (RawConstellation.ofListAppend _ _).symm

/-- `Γ`'s sites, the residual sites. -/
abbrev residual : StableSite → Prop := fun ℓ => ℓ = site 0 .left ∨ ℓ = site 0 .right

theorem mem_ends_l₅ {e : End} (h : e ∈ ends l₅) :
    e = (true, site 0 .left) ∨ e = (true, site 1 .left) ∨ e = (true, site 0 .right) ∨
      e = (true, site 1 .right) ∨ e = (false, site 1 .left) ∨ e = (false, site 2 .left) ∨
      e = (false, site 1 .right) ∨ e = (false, site 2 .right) ∨ e = (true, site 2 .left) ∨
      e = (true, site 2 .right) := by
  simpa [ends, l₅] using h

theorem ends_l₅_nodup : (ends l₅).Nodup := by decide

/-- **The path is acyclic**: its links point to `Q′`, `P`'s stars up to `K_A`'s and `K_A`'s up to
`Q′`. -/
theorem l₅_acyclic : DependencyAcyclic (ofEnds l₅) selectStable :=
  dependencyAcyclic_ofEnds [site 1 .left, site 1 .right, site 2 .left, site 2 .right]
    [(true, site 1 .left), (true, site 1 .right), (false, site 2 .left), (false, site 2 .right)]
    (fun i => if i < 2 then 0 else if i < 4 then 1 else 2) ends_l₅_nodup
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **The composite is admissible** (#312's `Admissible`): in the linear base at `Γ`'s sites and
the interface, and consuming the interface. -/
theorem composite_admissible :
    Admissible residual (interfaceSites A 1 2) P (cutWiring A 1 2) Q' := by
  have hloc : stableLocations.LocatedAt (sitesUnion residual (interfaceSites A 1 2)) selectStable
      (ofEnds l₅) := locatedAt_ofEnds fun e he => by
    rcases mem_ends_l₅ he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (.inl rfl)
    · exact .inr ⟨[.left], .head _, .inl rfl⟩
    · exact .inl (.inr rfl)
    · exact .inr ⟨[.right], .tail _ (.head _), .inl rfl⟩
    · exact .inr ⟨[.left], .head _, .inl rfl⟩
    · exact .inr ⟨[.left], .head _, .inr rfl⟩
    · exact .inr ⟨[.right], .tail _ (.head _), .inl rfl⟩
    · exact .inr ⟨[.right], .tail _ (.head _), .inr rfl⟩
    · exact .inr ⟨[.left], .head _, .inr rfl⟩
    · exact .inr ⟨[.right], .tail _ (.head _), .inr rfl⟩
  have hone : (ofEnds l₅).AtMostOnePartner selectStable := atMostOnePartner_ofEnds ends_l₅_nodup
  have hW : stableLocations.LinearAt selectStable (sitesUnion residual (interfaceSites A 1 2))
      (ofEnds l₅) :=
    ⟨⟨⟨_, supportBelow_ofEnds _⟩, hone,
      (RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic (supportBelow_ofEnds _)
        hone hloc.renamingLinked).mpr l₅_acyclic⟩, hloc⟩
  refine ⟨((Locations.isPole_universeAt baseUniverse_linearBase _).congr composite_equiv.symm).mp hW,
    Consumes.of_presentationEquiv composite_equiv.symm (consumes_ofEnds fun e he hC => ?_)⟩
  obtain ⟨π, hπ, hπ'⟩ := hC
  simp only [Formula.leafRoutes, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hπ
  rcases mem_ends_l₅ he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hπ with rfl | rfl <;> simp_all [ends, l₅]

/-! ## The test `[−(0,l)(X), −(0,r)(X)]` -/

/-- **`T = [−(0,l)(X), −(0,r)(X)]`.** -/
def T : RawConstellation signature := ofEnds [((false, site 0 .left), (false, site 0 .right))]

/-- **`T ∈ ⟦⊢ Γ⟧^⊥`**, the par `E_{(0,l)}^⊥ ⅋ E_{(0,r)}^⊥`: joined through `T`'s one star, a member
`e₁` of `E_{(0,l)}` with `[−(0,l)(X)]` and a member `e₂` of `E_{(0,r)}` with `[−(0,r)(X)]` stay
linear (`universeAt_joined`), as `[−s(X)] ∈ E_s^⊥`. -/
theorem T_mem : (cutBasis.sequent [Γ]).neg.carrier T := by
  rw [cutBasis.sequent_singleton]
  have hP₁ := Locations.isPole_universeAt (Λ := stableLocations) baseUniverse_linearBase
    (addressSite (0, [.left]))
  have hP₂ := Locations.isPole_universeAt (Λ := stableLocations) baseUniverse_linearBase
    (addressSite (0, [.right]))
  have hP := Locations.isPole_universeAt (Λ := stableLocations) baseUniverse_linearBase
    (sitesUnion (addressSite (0, [.left])) (addressSite (0, [.right])))
  have join : ∀ e₁ e₂, (posOne (0, [.left])).carrier e₁ → (posOne (0, [.right])).carrier e₂ →
      stableLocations.UniverseAt selectStable linearBase
        (sitesUnion (addressSite (0, [.left])) (addressSite (0, [.right])))
        ((e₁.disjointUnion e₂).disjointUnion T) := fun e₁ e₂ h₁ h₂ => by
    have j₁ : stableLocations.UniverseAt selectStable linearBase (addressSite (0, [.left]))
        (joined e₁ (emptyConstellation signature) [stableRay false (site 0 .left)]) := by
      refine (hP₁.congr ?_).mp ((single_neg_posOne false (0, [.left])).2 e₁ h₁)
      unfold joined
      rw [listStar_singleton]
      exact (RawConstellation.disjointUnion_empty_right e₁).symm.disjointUnion
        (RawConstellation.PresentationEquiv.refl _)
    have j₂ : stableLocations.UniverseAt selectStable linearBase (addressSite (0, [.right]))
        (joined (emptyConstellation signature) e₂ [stableRay false (site 0 .right)]) := by
      refine (hP₂.congr ?_).mp ((single_neg_posOne false (0, [.right])).2 e₂ h₂)
      unfold joined
      rw [listStar_singleton]
      exact (RawConstellation.disjointUnion_empty_left e₂).symm.disjointUnion
        (RawConstellation.PresentationEquiv.refl _)
    have hj := universeAt_joined (fun ℓ h₁ h₂ => by
      rw [h₁] at h₂
      exact absurd (StableSite.address.inj h₂) (by decide)) j₁ j₂
    unfold joined at hj
    rw [show [stableRay false (site 0 .left)] ++ [stableRay false (site 0 .right)] =
      [stableRay false (site 0 .left), stableRay false (site 0 .right)] from rfl,
      listStar_pair] at hj
    exact hj
  have hT : stableLocations.UniverseAt selectStable linearBase
      (sitesUnion (addressSite (0, [.left])) (addressSite (0, [.right]))) T := by
    have h := join _ _ (IndexedBehaviour.empty_mem baseUniverse_linearBase _)
      (IndexedBehaviour.empty_mem baseUniverse_linearBase _)
    exact (hP.congr ((RawConstellation.disjointUnion_empty_left _).disjointUnion
      (RawConstellation.PresentationEquiv.refl T) |>.trans
        (RawConstellation.disjointUnion_empty_left T))).mp h
  refine ⟨hT, fun Φ hΦ => (hP.congr (RawConstellation.disjointUnion_comm _ _)).mp
    (hΦ.2 T ⟨hT, ?_⟩)⟩
  rintro _ ⟨e₁, e₂, h₁, h₂, rfl⟩
  exact join e₁ e₂ h₁ h₂

/-! ## The composite against the test: a cycle -/

/-- **The composite with the test**, six stars: `l₅` and `T`. -/
def l₆ : List (End × End) := l₅ ++ [((false, site 0 .left), (false, site 0 .right))]

/-- **`(P ⊎ K_A ⊎ Q′) ⊎ T` is `l₆`**, up to equivalence of presentations. -/
noncomputable def compositeTest_equiv :
    ((compose P (cutWiring A 1 2) Q').disjointUnion T).PresentationEquiv (ofEnds l₆) :=
  (composite_equiv.disjointUnion (RawConstellation.PresentationEquiv.refl T)).trans
    (RawConstellation.ofListAppend _ _).symm

theorem ends_l₆_nodup : (ends l₆).Nodup := by decide

private theorem ref₆ (i m : Nat) (e : End) (h : (ends l₆)[2 * i + m]? = some e) (hm : m < 2) :
    (ofEnds l₆).rayRef i m = some (endRay e) := by
  rw [rayRef_ofEnds, ite_eq_left_iff.mpr fun h' => absurd hm h', h]
  rfl

/-- **`l₆` has a cycle** of six links: `T`, `P`'s first star, `K_A`'s first, `Q′`, `K_A`'s second,
`P`'s second, and back to `T`. -/
theorem l₆_cyclic : ¬ DependencyAcyclic (ofEnds l₆) selectStable := by
  intro hac
  have link : ∀ {a b : Nat × Nat} {e : End}, (ends l₆)[2 * a.1 + a.2]? = some e → a.2 < 2 →
      (ends l₆)[2 * b.1 + b.2]? = some (!e.1, e.2) → b.2 < 2 →
      ∃ d : DependencyDart (ofEnds l₆) selectStable, d.tailRef = a ∧ d.headRef = b :=
    fun ha ham hb hbm => DependencyDart.exists_of_linked (ref₆ _ _ _ ha ham) (ref₆ _ _ _ hb hbm)
      (dual_endRay_iff.mpr rfl)
  obtain ⟨d₁, t₁, h₁⟩ := link (a := (5, 0)) (b := (0, 0)) rfl (by decide) rfl (by decide)
  obtain ⟨d₂, t₂, h₂⟩ := link (a := (0, 1)) (b := (2, 0)) rfl (by decide) rfl (by decide)
  obtain ⟨d₃, t₃, h₃⟩ := link (a := (2, 1)) (b := (4, 0)) rfl (by decide) rfl (by decide)
  obtain ⟨d₄, t₄, h₄⟩ := link (a := (4, 1)) (b := (3, 1)) rfl (by decide) rfl (by decide)
  obtain ⟨d₅, t₅, h₅⟩ := link (a := (3, 0)) (b := (1, 1)) rfl (by decide) rfl (by decide)
  obtain ⟨d₆, t₆, h₆⟩ := link (a := (1, 0)) (b := (5, 1)) rfl (by decide) rfl (by decide)
  have tl : ∀ {d : DependencyDart (ofEnds l₆) selectStable} {a : Nat × Nat}, d.tailRef = a →
      d.tail = a.1 := fun h => congrArg Prod.fst h
  have hd : ∀ {d : DependencyDart (ofEnds l₆) selectStable} {a : Nat × Nat}, d.headRef = a →
      d.head = a.1 := fun h => congrArg Prod.fst h
  have fw : ∀ {d d' : DependencyDart (ofEnds l₆) selectStable} {a b : Nat × Nat},
      d.headRef = a → d'.tailRef = b → a ≠ b → ¬ d.Reverses d' := fun h h' hne hr =>
    hne (h.symm.trans ((DependencyDart.reverses_iff.mp hr).1.symm.trans h'))
  refine hac d₁ d₆ (.cons (by rw [tl t₂, hd h₁]) (fw h₁ t₂ (by decide))
    (.cons (by rw [tl t₃, hd h₂]) (fw h₂ t₃ (by decide))
    (.cons (by rw [tl t₄, hd h₃]) (fw h₃ t₄ (by decide))
    (.cons (by rw [tl t₅, hd h₄]) (fw h₄ t₅ (by decide))
    (.cons (by rw [tl t₆, hd h₅]) (fw h₅ t₆ (by decide)) (.single d₆)))))) ?_
  rw [hd h₆, tl t₁]

/-- **So `(P ⊎ K_A ⊎ Q′) ⊎ T` has infinitely many classes**: at most one partner for each ray,
and a cycle (#292's `finiteClasses_iff_dependencyAcyclic`). -/
theorem compositeTest_not_finiteClasses :
    ¬ ((compose P (cutWiring A 1 2) Q').disjointUnion T).FiniteClasses selectStable := fun h =>
  l₆_cyclic ((RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic
    (supportBelow_ofEnds _) (atMostOnePartner_ofEnds ends_l₆_nodup)
    (Locations.LocatedAt.renamingLinked (Λ := stableLocations) (L := fun _ => True)
      (locatedAt_ofEnds (l := l₆) fun _ _ => trivial))).mp
    (h.of_presentationEquiv compositeTest_equiv))

/-- **`(P ⊎ K_A ⊎ Q′, T)` is a colour-separated linear pair** (#292's `LinearPair`): it does not
ask for finitely many classes. -/
theorem compositeTest_linearPair :
    stableLocations.LinearPair selectStable (fun _ => True) (compose P (cutWiring A 1 2) Q') T where
  opClosed := selectStable_opClosed
  separated := stableLocations_colourSeparated
  objective_left := RawConstellation.Objective.of_presentationEquiv composite_equiv.symm
    (objective_ofEnds _)
  objective_right := objective_ofEnds _
  support := RawConstellation.SupportBelow.exists_of_presentationEquiv compositeTest_equiv.symm
    (supportBelow_ofEnds _)
  linear := RawConstellation.AtMostOnePartner.of_presentationEquiv compositeTest_equiv.symm
    (atMostOnePartner_ofEnds ends_l₆_nodup)
  located := Locations.LocatedAt.of_presentationEquiv compositeTest_equiv.symm
    (locatedAt_ofEnds fun _ _ => trivial)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The executed composite is not in `⟦⊢ Γ⟧`**: with the test `T`, it has infinitely many
classes, as the composite does (#292's execution invariance for the linear pair,
`seesExecution_orthogonalFinClasses`), so their union is not in `𝒰`. -/
theorem composite_not_mem :
    ¬ (cutBasis.sequent [Γ]).carrier
      (rayInjectiveExecutionRaw hMGU (compose P (cutWiring A 1 2) Q') selectStable) := fun h =>
  compositeTest_not_finiteClasses
    ((compositeTest_linearPair.seesExecution_orthogonalFinClasses hMGU).mpr (T_mem.2 _ h).1.2.2)

/-- **The denotational counterexample**, in one statement: over `cutBasis`, `P ∈ ⟦⊢ Γ, A⟧`,
`Q ∈ ⟦⊢ A^⊥⟧`, `Q′` is `Q` relocated to the index `2`, the composite `P ⊎ K_A ⊎ Q′` is
admissible, and its execution is not in `⟦⊢ Γ⟧`. -/
theorem denotational_counterexample :
    (cutBasis.sequent [Γ, A]).carrier P ∧ (cutBasis.sequent [A.dual]).carrier Q ∧
      (SiteRelocation.reindex (LocatedCompositionExamples.swapIndex 0 2)
        LocatedCompositionExamples.swapIndex_injective).relocate Q = Q' ∧
      Admissible residual (interfaceSites A 1 2) P (cutWiring A 1 2) Q' ∧
      ¬ (cutBasis.sequent [Γ]).carrier
        (rayInjectiveExecutionRaw hMGU (compose P (cutWiring A 1 2) Q') selectStable) :=
  ⟨P_mem, Q_mem, Q'_eq, composite_admissible, composite_not_mem hMGU⟩

/-! ## Flip-closed bases -/

/-- **The flip of `[±ℓ(X)]` is `[∓ℓ(X)]`.** -/
theorem flip_single (b : Bool) (ℓ : StableSite) :
    flipAt (fun _ => True) (single b ℓ) = single (!b) ℓ := by
  show (RawConstellation.ofList [starAt b ℓ]).mapRays _ = _
  rw [RawConstellation.mapRays_ofList]
  show RawConstellation.ofList [⟨1, fun _ => flipRay _ (stableRay b ℓ)⟩] = _
  rw [flipRay_stableRay_of_mem (M := fun _ => True) trivial]
  rfl

theorem flip_double (b : Bool) (ℓ : StableSite) :
    flipAt (fun _ => True) (double b ℓ) = double (!b) ℓ := by
  unfold double
  exact (flipAt_disjointUnion _ _).trans (by rw [flip_single])

/-- **`oneRayBasis` is flip-closed**: its tests `{∅, [+s(X)], [−s(X)]}` are, so is their
bi-orthogonal (`FlipClosed.negAt`). -/
theorem oneRayBasis_flipClosed : oneRayBasis.FlipClosed := by
  intro _ w
  have hT : FlipClosed (fun _ => True) (oneRayTests w) := by
    rintro _ (rfl | rfl | rfl)
    · exact .inl flipAt_empty
    · exact .inr (.inr (flip_single true _))
    · exact .inr (.inl (flip_single false _))
  exact hT.negAt.negAt

/-- **`posBasis` is not**: `[+s(X)] + [+s(X)] ∈ P_s`, and its flip has negative rays. -/
theorem posBasis_not_flipClosed : ¬ posBasis.FlipClosed := by
  intro h
  have hm := h 0 (0, []) _ (positive_double (0, []))
  have e : flipAt (fun _ => True) (double true (.address (0, []))) = double false (.address (0, [])) :=
    flip_double true _
  rw [e] at hm
  obtain ⟨-, hs⟩ := positive_iff.mp hm
  obtain ⟨f, hf, y, e⟩ := hs 0 ⟨1, (starAt false (.address (0, []))).2, rfl, 0⟩ (Or.inl ⟨_, rfl⟩)
  injection e with hh
  injection hh with hb
  cases hb

/-! ## The transport condition fails for some members, over every basis -/

/-- **`K_A` has no link**: its rays are negative. -/
theorem cutWiring_unlinked : DependencyEdge (cutWiring A 1 2) selectStable → False := fun d => by
  rw [K_eq] at d
  obtain ⟨e, he, -, hv⟩ := ray_ofEnds d.left
  obtain ⟨e', he', -, hv'⟩ := ray_ofEnds d.right
  have hd := d.dual
  rw [hv, hv', dual_endRay_iff] at hd
  have h₁ : e.1 = false := by
    have := List.mem_of_getElem? he
    simp [ends] at this
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  have h₂ : e'.1 = false := by
    have := List.mem_of_getElem? he'
    simp [ends] at this
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  rw [hd] at h₂
  simp [h₁] at h₂

/-- **The transport condition fails for `∅`, over every basis**: `∅ ∈ ⟦⊢ A^⊥⟧` (as in every
located behaviour), but `Ex(K_A ⊎ ∅)` is `K_A` again (it has no link), which keeps rays at `A^⊥`'s
index `2`, so it is not in `⟦A^⊥⟧` at `A`'s address `(1, ε)`. So the condition cannot hold for
every member of an interpretation, even over a flip-closed basis such as `oneRayBasis`; it can
hold at most for the admissible ones. -/
theorem transport_empty_not_mem (Ω : LocatedBasis linearBase) :
    (Ω.sequent [A.dual]).carrier (emptyConstellation signature) ∧
      ¬ (Ω.interp A.dual (1, [])).carrier (rayInjectiveExecutionRaw hMGU
        ((cutWiring A 1 2).disjointUnion (emptyConstellation signature)) selectStable) := by
  refine ⟨IndexedBehaviour.empty_mem baseUniverse_linearBase _, fun h => ?_⟩
  have hU := (universeAt_executionRaw_iff_of_unlinked hMGU baseUniverse_linearBase
    (unlinked_disjointUnion_empty_right cutWiring_unlinked) _).mp
    ((Ω.interp A.dual (1, [])).isBehaviour.subset _ h)
  let r : IndexedRay ((cutWiring A 1 2).disjointUnion (emptyConstellation signature)) 0 :=
    { count := 2, star := (endsStar ((false, site 1 .left), (false, site 2 .left))).2,
      found := rfl, index := ⟨1, by decide⟩ }
  obtain ⟨ℓ, hℓ, hat⟩ := hU.2 r (Or.inl ⟨_, rfl⟩)
  have e : ℓ = site 2 .left := site_of_endRay (e := (false, site 2 .left)) hat
  have := index_of_below (Ω.interp_below A.dual (1, []) hℓ)
  rw [e] at this
  exact absurd this (by decide)

end TranscendentalSyntax.MLL.LocatedDenotationalCutExamples
