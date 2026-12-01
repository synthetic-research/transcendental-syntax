import Experiments.CaseTyped.Examples
import Experiments.CaseTyped.Roles
import Experiments.CaseTyped.ErasureInvariance
import Experiments.CaseTyped.TreeCalibration

/-!
# R_c⁺: `~E ⇒ ≃_c`, calibrated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module calibrates F2's corollary `~E ⇒ ≃_c` between typed
constellations (`equivC_of_erasedEquivalent`, in `CaseTyped.ErasureInvariance`), as the review of
#483 asks (P2): two regressions which together show that both of its typing hypotheses are needed.

**What it proves.**
- *Pad-only stars, with blank multiplicity* (`Fixtures.erasure_padOnly_regression`): R00's erasure
  keeps a star whose rays are all pads, as a blank star. At `{o : 1}`, one star of a pad `l` and one
  blank star are `~E` and both pass the empty test; two such stars and two blank stars are `~E` and
  all fail every test (`fixtureBlankPair`), so the multiplicity of blank stars is kept. A star of
  one pad `⋆`, ill-sorted since a generated constructor sits at an R00 position, is `~E` to the
  typed blank star, and the empty test separates them: the first typing hypothesis is needed.
- *An ill-sorted pad sharing a typed variable* (`Fixtures.erasure_sharedPad_regression`): at
  `{o : 1}`, `[+o(x), x]` erases to `ε = [+o(x)]`; `ε` is typed and passes the point `[−o(⋆)]`,
  while `[+o(x), x]`, whose `x` is sorted at `o` and occurs in a pad, is ill-sorted and fails every
  test: the second typing hypothesis is needed.
- *Support*: the erasure of a constellation given by lists (`Fixtures.erasePlain_stars`), and a pair
  of the universe whose rays are all plain and which has one star passes (`psh_of_plain_single`).

**Source contract.** VH's repair 6 (VH report l. 281: "≃_c ⊇ ~E: holds between typed
constellations, or with plain rays exempt from sorting"); the plain-ray gap (VH report l. 31, row
7b); the review of #483, P2.

**What is not claimed.** That `~E ⇒ ≃_c` fails for typed constellations: it holds
(`equivC_of_erasedEquivalent`). The other form of repair 6, with plain rays exempt from sorting.

**Axioms.** R00's erasure decides by excluded middle whether a ray is plain, so every theorem that
mentions `ErasedEquivalent` or `erasePlain` uses `Classical.choice` through those definitions; the
others use none.

**Ledger** (plan §4). Scope: base. Calibration: the regressions and their data (S0.interface,
S0.universe, S0.psh). Support: the erasure of lists and the plain pairs. Supplied here: nothing.
Generated here: nothing.

**Imports.** `CaseTyped.ErasureInvariance`, for `~E ⇒ ≃_c` between typed pairs and `keepB`;
`CaseTyped.Examples`, for `fixtureBlankPair`; `CaseTyped.Roles`, for `ε` passing every point
(`psh_point_discardStar`, through `pshSymm_holds`); `CaseTyped.TreeCalibration`, for constellations
given by lists (`Fixtures.typed_stars`, `Fixtures.rayRef_stars`).
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Constellations whose rays are all plain -/

section Plain

variable {L : Location S} {M T : RawConstellation signature}

/-- **No ray of a pair whose rays are all plain is linked** (support; ledger S0.duality): `D_c`
links site rays, which are not plain. -/
theorem noLink_of_plain (h : ∀ k p x, (pairUnion M T).rayRef k p = some x → PlainTerm x)
    (d : LinkEdge (pairUnion M T) (DualC L)) : False := by
  obtain ⟨b, ℓ, t, u, hx, -, -⟩ := d.link
  have := h _ _ _ d.left.rayRef_eq
  rw [hx] at this
  exact LocalisedStellar.siteRay_not_plain this

/-- **H3_c holds on a pair whose rays are all plain** (support; ledger S0.H3c): there is no
alternative and no partner. -/
theorem h3c_of_plain (h : ∀ k p x, (pairUnion M T).rayRef k p = some x → PlainTerm x) :
    H3c L M T := by
  have noPartner : ∀ k p j q, ¬ PartnerC L (pairUnion M T) k p j q := by
    rintro k p j q ⟨x, y, hx, -, b, ℓ, t, u, rfl, -⟩
    exact LocalisedStellar.siteRay_not_plain (h _ _ _ hx)
  refine ⟨splitsWellShaped_of_noAlt fun k d ⟨_, ⟨p, t, hp⟩, _⟩ => ?_,
    splitsWellShaped_of_noAlt fun k d ⟨_, ⟨p, t, hp⟩, _⟩ => ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ hp => (noPartner _ _ _ _ hp).elim,
    fun _ _ _ _ _ hp => (noPartner _ _ _ _ hp).elim⟩
  · rw [← rayRef_pairUnion_even M T] at hp
    exact LocalisedStellar.siteRay_not_plain (h _ _ _ hp)
  · rw [← rayRef_pairUnion_odd M T] at hp
    exact LocalisedStellar.siteRay_not_plain (h _ _ _ hp)

/-- **A pair of the universe whose rays are all plain, with one star, passes** (support; ledger
S0.psh): its one star alone is its one diagram. -/
theorem psh_of_plain_single (hU : PairUniverseCore L M T)
    (h : ∀ k p x, (pairUnion M T).rayRef k p = some x → PlainTerm x) {k₀ : Nat}
    (hk₀ : Occurs (pairUnion M T) k₀) (honly : ∀ k, Occurs (pairUnion M T) k → k = k₀) :
    PSh L M T := by
  have hR := noLink_of_plain (L := L) h
  have hc : ShadowClassCount L M T 1 :=
    ⟨fun _ => LinkDiagram.single _ _ k₀ hk₀, fun _ => LinkDiagram.single_correctSaturated hR k₀ hk₀,
      fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
      fun δ _ => ⟨⟨0, Nat.one_pos⟩, ⟨shadowIsoSingle hR δ ⟨0, δ.connected.1⟩ k₀ hk₀
        (honly _ (δ.map.vertexDefined _))⟩⟩⟩
  exact ⟨⟨hU, 1, hc⟩, hc⟩

end Plain

namespace Fixtures

/-! ## Erasures of constellations given by lists -/

/-- **The erasure of a constellation given by its stars' lists: each list filtered** (support;
ledger S0.interface). R00's erasure keeps every star, a pad-only star as a blank one. -/
theorem erasePlain_stars (l : List (List (Term signature))) :
    LocalisedStellar.erasePlain (stars l) = stars (l.map fun s => s.filter keepB) := by
  funext k
  show (stars l k).map _ = stars _ k
  change ((l.map listStar)[k]?).map _ = ((l.map fun s => s.filter keepB).map listStar)[k]?
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_map]
  cases l[k]? with
  | none => rfl
  | some s =>
      simp only [Option.map_some]
      congr 1
      rw [LocalisedStellar.ofFn_listStar]
      exact congrArg listStar (List.filter_congr fun t _ => decide_eq_decide.mpr Iff.rfl)

/-- **`k` blank stars are `k` empty lists of rays** (support; ledger S0.interface). -/
theorem blanks_eq_stars (k : Nat) : blanks k = stars (List.replicate k []) := by
  unfold blanks stars
  rw [List.map_replicate]
  congr 2
  unfold blankStar listStar
  congr 1
  funext i
  exact i.elim0

/-- **A plain ray is erased** (support; ledger S0.interface). -/
theorem keepB_of_plain {t : Term signature} (h : PlainTerm t) : keepB t = false :=
  Bool.eq_false_iff.mpr fun h' => keepB_eq_true.mp h' h

/-- **A site ray is kept** (support; ledger S0.interface). -/
theorem keepB_siteRay (b : Bool) (ℓ : StableSite) (t : Term signature) :
    keepB (LocalisedStellar.siteRay b ℓ t) = true :=
  keepB_eq_true.mpr LocalisedStellar.siteRay_not_plain

/-- **Two constellations with one erasure are `~E`** (support; ledger S0.interface). -/
theorem erasedEquivalent_of_erasePlain_eq {Φ Φ' : RawConstellation signature}
    (h : LocalisedStellar.erasePlain Φ = LocalisedStellar.erasePlain Φ') :
    LocalisedStellar.ErasedEquivalent Φ Φ' := by
  show LocalisedStellar.PlainSiteEquivalent _ _
  rw [h]
  exact LocalisedStellar.PlainSiteEquivalent.refl _

/-- **Blank stars are typed, at every location** (support; ledger S0.universe): they have no ray.
-/
theorem typed_blanks (L : Location S) (k : Nat) : Typed S L (blanks k) := by
  rw [blanks_eq_stars]
  exact typed_stars fun s hs => ⟨fun _ => none, fun r hr => by
    rw [List.eq_of_mem_replicate hs] at hr
    cases hr⟩

/-- **The empty constellation is an interface test, at every location** (support; ledger
S0.interface). -/
theorem testUniverse_empty (L : Location S) : TestUniverse L (emptyConstellation signature) := by
  refine ⟨⟨fun k s h => ?_, 0, fun k h => ?_⟩, fun k p j q x y h => ?_⟩
  · cases h
  · cases h
  · cases h

/-! ## `~E` and pad-only stars, with blank multiplicity -/

/-- **`l` is an R00 payload, under any context** (calibration; ledger S0.universe). -/
theorem r00Payload_lTerm {Γ : SortCtx S} : R00Payload S Γ lTerm :=
  r00Payload_of_ground (plainTerm_branchTerm _) (ground_branchTerm _) (noGenCtor_branchTerm _)

/-- **A star of pads `l` is typed, at every location** (calibration; ledger S0.universe). -/
theorem typed_padStars (L : Location S) (k : Nat) :
    Typed S L (stars (List.replicate k [lTerm])) :=
  typed_stars fun s hs => ⟨fun _ => none, fun r hr => by
    rw [List.eq_of_mem_replicate hs] at hr
    rw [List.mem_singleton.mp hr]
    exact .inr r00Payload_lTerm⟩

/-- **`k` stars of one pad `l` erase to `k` blank stars** (calibration; ledger S0.interface): R00's
erasure keeps each star, with no ray. -/
theorem padStars_erasedEquivalent (k : Nat) :
    LocalisedStellar.ErasedEquivalent (stars (List.replicate k [lTerm])) (blanks k) := by
  refine erasedEquivalent_of_erasePlain_eq ?_
  rw [blanks_eq_stars, erasePlain_stars, erasePlain_stars, List.map_replicate,
    List.map_replicate]
  have h : [lTerm].filter keepB = [] := by
    simp only [List.filter_cons, keepB_of_plain (t := lTerm) (plainTerm_branchTerm _),
      Bool.false_eq_true, ↓reduceIte, List.filter_nil]
  rw [h, List.filter_nil]

/-- **The rays of `k` stars of pads `l`, against the empty test, are plain** (calibration; ledger
S0.universe). -/
theorem plain_padStars_empty (k : Nat) :
    ∀ j p x, (pairUnion (stars (List.replicate k [lTerm])) (emptyConstellation signature)).rayRef
      j p = some x → PlainTerm x := by
  intro j p x hx
  rw [rayRef_pairUnion] at hx
  split at hx
  · rw [rayRef_stars, Option.bind_eq_some_iff] at hx
    obtain ⟨s, hs, hx⟩ := hx
    rw [List.eq_of_mem_replicate (List.mem_of_getElem? hs)] at hx
    rcases p with _ | p
    · cases hx
      exact plainTerm_branchTerm _
    · simp at hx
  · cases hx

/-- **One star of a pad `l` passes the empty test, as one blank star does** (calibration; ledger
S0.psh): its star alone is its one diagram. -/
theorem psh_padStar_empty (L : Location S) :
    PSh L (stars (List.replicate 1 [lTerm])) (emptyConstellation signature) := by
  refine psh_of_plain_single ⟨⟨typed_padStars L 1, _, supportBelow_stars _⟩,
    (testUniverse_empty L).1, h3c_of_plain (plain_padStars_empty 1)⟩
    (plain_padStars_empty 1) (k₀ := 0) rfl fun k hk => ?_
  have := occurs_pair_iff.mp (show Occurs (pairUnion (stars (List.replicate 1 [lTerm]))
    (stars [])) k from hk)
  simp only [List.length_replicate, List.length_nil, Nat.not_lt_zero, and_false, or_false] at this
  omega

/-- **One blank star passes the empty test** (calibration; ledger S0.psh). -/
theorem psh_blank_empty (L : Location S) :
    PSh L (blanks 1) (emptyConstellation signature) := by
  have hplain : ∀ j p x, (pairUnion (blanks 1) (emptyConstellation signature)).rayRef j p =
      some x → PlainTerm x := by
    intro j p x hx
    rw [rayRef_pairUnion] at hx
    split at hx
    · rw [blanks_eq_stars, rayRef_stars, Option.bind_eq_some_iff] at hx
      obtain ⟨s, hs, hx⟩ := hx
      rw [List.eq_of_mem_replicate (List.mem_of_getElem? hs)] at hx
      simp at hx
    · cases hx
  refine psh_of_plain_single ⟨⟨typed_blanks L 1, 1, fun i hi => ?_⟩,
    (testUniverse_empty L).1, h3c_of_plain hplain⟩ hplain (k₀ := 0) rfl fun k hk => ?_
  · have := RawConstellation.ofList_isSome_iff.mp hi
    simpa using this
  · have hk' : (if k % 2 = 0 then blanks 1 (k / 2) else none).isSome = true := hk
    split at hk'
    · have := RawConstellation.ofList_isSome_iff.mp hk'
      simp only [List.length_replicate] at this
      omega
    · cases hk'

/-- **Two stars of pads `l` fail every test, as `[] ⊎ []` does** (calibration; ledger S0.psh): they
erase to two blank stars, and `~E` keeps the verdict between typed pairs (`fixtureBlankPair`). -/
theorem not_psh_padStars_two (L : Location S) (T : RawConstellation signature) :
    ¬ PSh L (stars (List.replicate 2 [lTerm])) T := fun h =>
  fixtureBlankPair_holds S L T ((psh_iff_of_erasedEquivalent (typed_padStars L 2) h.1.core.test.1
    (typed_blanks L 2) h.1.core.test.1 (padStars_erasedEquivalent 2)
    (LocalisedStellar.ErasedEquivalent.refl T)).mp h)

/-- **The star of one pad `⋆` is ill-sorted, at every location** (calibration; ledger S0.universe):
a pad is an R00 position, and `⋆` is a generated constructor. -/
theorem not_typed_unitPad (L : Location S) : ¬ Typed S L (stars [[unitTerm]]) := by
  intro h
  obtain ⟨Γ, hΓ⟩ := h 0 _ rfl
  rcases hΓ ⟨0, by decide⟩ with ⟨b, ℓ, t, he, -⟩ | ⟨-, -, hn⟩
  · exact ctorTerm_ne_siteRay b ℓ t he
  · exact hn.1 ⟨.unit, rfl⟩

/-- **The star of one pad `⋆` erases to a blank star** (calibration; ledger S0.interface). -/
theorem unitPad_erasedEquivalent :
    LocalisedStellar.ErasedEquivalent (stars [[unitTerm]]) (blanks 1) := by
  refine erasedEquivalent_of_erasePlain_eq ?_
  rw [blanks_eq_stars, erasePlain_stars, erasePlain_stars]
  simp only [List.map_cons, List.map_nil, List.filter_cons,
    keepB_of_plain (t := unitTerm) (plainTerm_ctorTerm (plainTerm_branchTerm _)),
    Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.replicate_one]

/-- **Regression for `~E ⇒ ≃_c`, pad-only stars with blank multiplicity** (calibration; ledger
S0.interface; the review of #483, P2): at `{o : 1}`,
- a star of one pad `l` erases to a blank star, and both pass the empty test;
- two such stars erase to two blank stars, and both fail every test: R00's erasure keeps each
  pad-only star as a blank star, with its multiplicity, and two blank stars are two shadow classes;
- a star of one pad `⋆`, ill-sorted (a generated constructor at an R00 position), erases to a blank
  star too, which is typed, yet the two are not `≃_c`: the empty test separates them. So
  `equivC_of_erasedEquivalent` needs its first constellation typed. -/
theorem erasure_padOnly_regression :
    (LocalisedStellar.ErasedEquivalent (stars (List.replicate 1 [lTerm])) (blanks 1) ∧
        PSh locUnit (stars (List.replicate 1 [lTerm])) (emptyConstellation signature) ∧
        PSh locUnit (blanks 1) (emptyConstellation signature)) ∧
      (LocalisedStellar.ErasedEquivalent (stars (List.replicate 2 [lTerm])) (blanks 2) ∧
        (∀ T, ¬ PSh locUnit (stars (List.replicate 2 [lTerm])) T) ∧
        ∀ T, ¬ PSh locUnit (blanks 2) T) ∧
      (LocalisedStellar.ErasedEquivalent (stars [[unitTerm]]) (blanks 1) ∧
        ¬ Typed genSignature locUnit (stars [[unitTerm]]) ∧ Typed genSignature locUnit (blanks 1) ∧
        ¬ EquivC locUnit (stars [[unitTerm]]) (blanks 1)) :=
  ⟨⟨padStars_erasedEquivalent 1, psh_padStar_empty locUnit, psh_blank_empty locUnit⟩,
    ⟨padStars_erasedEquivalent 2, not_psh_padStars_two locUnit,
      fixtureBlankPair_holds genSignature locUnit⟩,
    ⟨unitPad_erasedEquivalent, not_typed_unitPad locUnit, typed_blanks locUnit 1, fun h =>
      not_typed_unitPad locUnit (((h _ (testUniverse_empty locUnit)).mpr
        (psh_blank_empty locUnit)).1.core.member.1)⟩⟩

/-! ## `~E` and an ill-sorted pad sharing a typed variable -/

/-- **`[+o(x), x]`, a pad sharing the case-typed variable of `+o(x)`** (calibration; ledger
S0.universe; the review of #483, P2), at `o = (1, [])`. -/
def sharedPad : RawConstellation signature := stars [[plusRay (rootSite 1) X, X]]

/-- **`[+o(x), x]` is ill-sorted at `{o : 1}`** (calibration; ledger S0.universe): `x` has the sort
`1` at `o`, and a pad is an R00 position, where no sorted variable may occur. -/
theorem not_typed_sharedPad : ¬ Typed genSignature locUnit sharedPad := by
  intro h
  obtain ⟨Γ, hΓ⟩ := h 0 _ rfl
  have h₀ := hΓ ⟨0, by decide⟩
  have h₁ := hΓ ⟨1, by decide⟩
  change RayTyped genSignature locUnit Γ (plusRay (rootSite 1) X) at h₀
  change RayTyped genSignature locUnit Γ X at h₁
  rcases payload_of_rayTyped h₀ with ⟨τ, -, hX⟩ | ⟨hn, -⟩
  · obtain ⟨hs, -⟩ := InTWith.inv_var hX
    rcases h₁ with ⟨b, ℓ, t, he, -⟩ | ⟨-, hR, -⟩
    · cases he
    · rw [hR 0 rfl] at hs
      cases hs
  · cases hn

/-- **`[+o(x), x]` erases to `ε = [+o(x)]`** (calibration; ledger S0.interface): the pad goes. -/
theorem sharedPad_erasedEquivalent :
    LocalisedStellar.ErasedEquivalent (discardStar (rootSite 1)) sharedPad := by
  refine erasedEquivalent_of_erasePlain_eq ?_
  have hd : discardStar (rootSite 1) = stars [[plusRay (rootSite 1) X]] := by
    show RawConstellation.ofList [unaryStar _] = RawConstellation.ofList [listStar _]
    rw [listStar_singleton]
  rw [hd, sharedPad, erasePlain_stars, erasePlain_stars]
  simp only [List.map_cons, List.map_nil, List.filter_cons, keepB_siteRay, keepB_of_plain plainTerm_X,
    Bool.false_eq_true, ↓reduceIte, List.filter_nil]

/-- **Regression for `~E ⇒ ≃_c`, an ill-sorted pad sharing a typed variable** (calibration; ledger
S0.interface; the review of #483, P2): at `{o : 1}`, `ε = [+o(x)]` is typed and `[+o(x), x]` is not,
the second erases to the first, and they are not `≃_c`: `ε` passes the point `[−o(⋆)]`, and the
ill-sorted star fails every test. So `equivC_of_erasedEquivalent` needs its second constellation
typed; with `erasure_padOnly_regression`, both typing hypotheses are needed. -/
theorem erasure_sharedPad_regression :
    LocalisedStellar.ErasedEquivalent (discardStar (rootSite 1)) sharedPad ∧
      Typed genSignature locUnit (discardStar (rootSite 1)) ∧
      ¬ Typed genSignature locUnit sharedPad ∧
      ¬ EquivC locUnit (discardStar (rootSite 1)) sharedPad := by
  have hτ : SortInhabited genSignature .one := ⟨_, InTWith.unit⟩
  refine ⟨sharedPad_erasedEquivalent, typed_discardStar hτ, not_typed_sharedPad, fun h => ?_⟩
  have hp : PSh locUnit (discardStar (rootSite 1)) pointUnit :=
    (pshSymm_holds genSignature locUnit _ _).mp (psh_point_discardStar hτ (Γ := fun _ => none)
      InTWith.unit)
  exact not_typed_sharedPad ((h _ fixtureNegativeSingleton_holds.1).mp hp).1.core.member.1

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
