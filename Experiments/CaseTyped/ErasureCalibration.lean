import Experiments.CaseTyped.Examples
import Experiments.CaseTyped.Roles
import Experiments.CaseTyped.ErasureInvariance
import Experiments.CaseTyped.TreeCalibration
import Experiments.LocalisedStellar.GNetConditions

/-!
# R_c⁺: `~E` against `≃_c`, calibrated

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module calibrates F2's corollary `~E ⇒ ≃_c` between typed
constellations (`equivC_of_erasedEquivalent`, in `CaseTyped.ErasureInvariance`), as the review of
#483 asks (P2): two regressions which together show that both of its typing hypotheses are needed.
It also proves the fixture `Fixtures.fixtureT7c2` (VH's t7 (c2)), whose `~E` clause is F2's and
whose verdict is F3's (the review of #481, §3, and of #483, P2: positive calibration debt), and the
fixture `Fixtures.fixtureIdU`, `id_U ≃_c const û` though they are not `~E`, which turns the converse
`~E` claim from hand evidence into a theorem (the review of #483, P2). The two regressions are
stated as fixtures, as `CaseTyped.Targets` states its own (`Fixtures.fixtureErasurePadOnly`,
`Fixtures.fixtureErasureSharedPad`).

**What it proves.**
- *Pad-only stars, with blank multiplicity* (`Fixtures.fixtureErasurePadOnly_holds`): R00's erasure
  keeps a star whose rays are all pads, as a blank star. At `{o : 1}`, one star of a pad `l` and one
  blank star are `~E` and both pass the empty test; two such stars and two blank stars are `~E` and
  all fail every test (`fixtureBlankPair`), so the multiplicity of blank stars is kept. A star of
  one pad `⋆`, ill-sorted since a generated constructor sits at an R00 position, is `~E` to the
  typed blank star, and the empty test separates them: the first typing hypothesis is needed.
- *An ill-sorted pad sharing a typed variable* (`Fixtures.fixtureErasureSharedPad_holds`): at
  `{o : 1}`, `[+o(x), x]` erases to `ε = [+o(x)]`; `ε` is typed and passes the point `[−o(⋆)]`,
  while `[+o(x), x]`, whose `x` is sorted at `o` and occurs in a pad, is ill-sorted and fails every
  test: the second typing hypothesis is needed.
- *VH's t7 (c2)* (`Fixtures.fixtureT7c2_holds`): the member `[+i(â), −y(l), −y(r)] ⊎
  [+i(b̂), −y(l), −y(r)]` and its presentation with the second alternative's `−y` rays swapped are
  `~E` (`Fixtures.t7_presentationEquivalent`); both are typed, so they get one verdict against
  `[−i(v)] ⊎ [+y(l)]` (`psh_iff_of_erasedEquivalent`); and the first passes, through the tree lemma
  (`pSh_of_tree_of_labelled`): the pair is in the universe, its skeleton is a tree (the split with
  the test's two stars at its two bundles), `BundleRaysApart` and `BundleRaysReached` hold (only
  `−y(l)` of each alternative has a partner), and `Fixtures.t7Diagram` is correct and saturated.
- *`id_U ≃_c const û`, which are not `~E`* (`Fixtures.fixtureIdU_holds`): the one-value
  substitution (`equivC_oneValue`, F2's corollary (c)) takes both `id = [+i(x), −o(x)]` and
  `const û = [+i(x), −o(û)]` to `[+i(û), −o(û)]`, `û` being the one value of `U`
  (`Fixtures.eq_hatU_of_isValue`); and a presentation equivalence of their erasures would send
  `id`'s `−o(x)` to a renaming of it, which no ray of `const û` is
  (`Fixtures.not_erasedEquivalent_idArrow_constU`, through R00's `presentationEquiv_refMap`).
- *Support*: the erasure of a constellation given by lists (`Fixtures.erasePlain_stars`), and a pair
  of the universe whose rays are all plain and which has one star passes (`psh_of_plain_single`).

**Source contract.** VH's repair 6 (VH report l. 281: "≃_c ⊇ ~E: holds between typed
constellations, or with plain rays exempt from sorting"); the plain-ray gap (VH report l. 31, row
7b); VH's t7 (c2) (VH report l. 253; repair 7, l. 282; `VH-t7_common.py` ll. 75–83); the reviews
of #481, §3, and #483, P2.

**What is not claimed.** That `~E ⇒ ≃_c` fails for typed constellations: it holds
(`equivC_of_erasedEquivalent`). The other form of repair 6, with plain rays exempt from sorting.

**Axioms.** R00's erasure decides by excluded middle whether a ray is plain, so every declaration
that mentions or goes through `ErasedEquivalent` or `erasePlain` (`Fixtures.not_psh_padStars_two`,
by F2's `psh_iff_of_erasedEquivalent`) uses `Classical.choice` through those definitions; so does
`Fixtures.equivC_idArrow_constU`, through F2's `equivC_oneValue`, which uses it (F2's refinement
theorems do). The others use none: 16 of this module's 57 public declarations use it.

**Ledger** (plan §4). Scope: base. Calibration: the regressions and their data (S0.interface,
S0.universe, S0.psh). Support: the erasure of lists and the plain pairs. Supplied here: nothing.
Generated here: nothing.

**Imports.** `CaseTyped.ErasureInvariance`, for `~E ⇒ ≃_c` between typed pairs and `keepB`;
`CaseTyped.Examples`, for `fixtureBlankPair`; `CaseTyped.Roles`, for `ε` passing every point
(`psh_point_discardStar`, through `pshSymm_holds`); `CaseTyped.TreeCalibration`, for constellations
given by lists (`Fixtures.typed_stars`, `Fixtures.rayRef_stars`) and the tree lemma's fixtures'
helpers; `LocalisedStellar.GNetConditions`, for `presentationEquiv_refMap`. That blank stars are
typed is `typed_blanks`, in `CaseTyped.Constellations`, the owner of `blanks`: this module's copy,
`Fixtures.typed_blanks`, which took the location explicitly and went through `blanks_eq_stars`, is
gone since the layering follow-up after D4 (the review of #485), its three uses adapted.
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
  refine psh_of_plain_single ⟨⟨typed_blanks (L := L) 1, 1, fun i hi => ?_⟩,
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
    (typed_blanks (L := L) 2) h.1.core.test.1 (padStars_erasedEquivalent 2)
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

/-- **Regression for `~E ⇒ ≃_c`, pad-only stars with blank multiplicity** (fixture; ledger
S0.interface; the review of #483, P2): at `{o : 1}`,
- a star of one pad `l` erases to a blank star, and both pass the empty test;
- two such stars erase to two blank stars, and both fail every test: R00's erasure keeps each
  pad-only star as a blank star, with its multiplicity, and two blank stars are two shadow classes;
- a star of one pad `⋆`, ill-sorted (a generated constructor at an R00 position), erases to a blank
  star too, which is typed, yet the two are not `≃_c`: the empty test separates them. So
  `equivC_of_erasedEquivalent` needs its first constellation typed. -/
def fixtureErasurePadOnly : Prop :=
  (LocalisedStellar.ErasedEquivalent (stars (List.replicate 1 [lTerm])) (blanks 1) ∧
      PSh locUnit (stars (List.replicate 1 [lTerm])) (emptyConstellation signature) ∧
      PSh locUnit (blanks 1) (emptyConstellation signature)) ∧
    (LocalisedStellar.ErasedEquivalent (stars (List.replicate 2 [lTerm])) (blanks 2) ∧
      (∀ T, ¬ PSh locUnit (stars (List.replicate 2 [lTerm])) T) ∧
      ∀ T, ¬ PSh locUnit (blanks 2) T) ∧
    (LocalisedStellar.ErasedEquivalent (stars [[unitTerm]]) (blanks 1) ∧
      ¬ Typed genSignature locUnit (stars [[unitTerm]]) ∧ Typed genSignature locUnit (blanks 1) ∧
      ¬ EquivC locUnit (stars [[unitTerm]]) (blanks 1))

/-- **The pad-only regression, proved** (calibration; ledger S0.interface; the review of #483,
P2). -/
theorem fixtureErasurePadOnly_holds : fixtureErasurePadOnly :=
  ⟨⟨padStars_erasedEquivalent 1, psh_padStar_empty locUnit, psh_blank_empty locUnit⟩,
    ⟨padStars_erasedEquivalent 2, not_psh_padStars_two locUnit,
      fixtureBlankPair_holds genSignature locUnit⟩,
    ⟨unitPad_erasedEquivalent, not_typed_unitPad locUnit, typed_blanks (L := locUnit) 1, fun h =>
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
  simp only [List.map_cons, List.map_nil, List.filter_cons, keepB_siteRay,
    keepB_of_plain plainTerm_X, Bool.false_eq_true, ↓reduceIte, List.filter_nil]

/-- **Regression for `~E ⇒ ≃_c`, an ill-sorted pad sharing a typed variable** (fixture; ledger
S0.interface; the review of #483, P2): at `{o : 1}`, `ε = [+o(x)]` is typed and `[+o(x), x]` is not,
the second erases to the first, and they are not `≃_c`: `ε` passes the point `[−o(⋆)]`, and the
ill-sorted star fails every test. So `equivC_of_erasedEquivalent` needs its second constellation
typed; with `fixtureErasurePadOnly_holds`, both typing hypotheses are needed. -/
def fixtureErasureSharedPad : Prop :=
  LocalisedStellar.ErasedEquivalent (discardStar (rootSite 1)) sharedPad ∧
    Typed genSignature locUnit (discardStar (rootSite 1)) ∧
    ¬ Typed genSignature locUnit sharedPad ∧
    ¬ EquivC locUnit (discardStar (rootSite 1)) sharedPad

/-- **The shared-pad regression, proved** (calibration; ledger S0.interface; the review of #483,
P2). -/
theorem fixtureErasureSharedPad_holds : fixtureErasureSharedPad := by
  have hτ : SortInhabited genSignature .one := ⟨_, InTWith.unit⟩
  refine ⟨sharedPad_erasedEquivalent, typed_discardStar hτ, not_typed_sharedPad, fun h => ?_⟩
  have hp : PSh locUnit (discardStar (rootSite 1)) pointUnit :=
    (pshSymm_holds genSignature locUnit _ _).mp (psh_point_discardStar hτ (Γ := fun _ => none)
      InTWith.unit)
  exact not_typed_sharedPad ((h _ fixtureNegativeSingleton_holds.1).mp hp).1.core.member.1

/-! ## VH's t7 (c2): two `~E`-equal splits, one verdict (`fixtureT7c2`) -/

/-- **The rays of t7's union** (calibration; ledger S0.psh). -/
theorem t7_rayRef {k p : Nat} {x : Term signature}
    (h : (pairUnion (stars [t7Alt1, t7Alt2]) t7Test).rayRef k p = some x) :
    (k = 0 ∧ p = 0 ∧ x = plusRay (rootSite 0) hatA) ∨
    (k = 0 ∧ p = 1 ∧ x = minusRay (rootSite 1) lTerm) ∨
    (k = 0 ∧ p = 2 ∧ x = minusRay (rootSite 1) rTerm) ∨
    (k = 2 ∧ p = 0 ∧ x = plusRay (rootSite 0) hatB) ∨
    (k = 2 ∧ p = 1 ∧ x = minusRay (rootSite 1) lTerm) ∨
    (k = 2 ∧ p = 2 ∧ x = minusRay (rootSite 1) rTerm) ∨
    (k = 1 ∧ p = 0 ∧ x = minusRay (rootSite 0) X) ∨
    (k = 3 ∧ p = 0 ∧ x = plusRay (rootSite 1) lTerm) := by
  rw [t7Test, rayRef_pair_iff] at h
  simpa only [t7Alt1, t7Alt2, pairTable, sideTable, rowTable, List.cons_append, List.nil_append,
    List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, Nat.reduceAdd] using h

/-- **The partners of t7's union** (calibration; ledger S0.duality): `+i` of each alternative and
`−i(v)`, and `−y(l)` of each alternative and `+y(l)`; the `−y(r)` rays have none. -/
theorem t7_partnerC {k p j q : Nat}
    (h : PartnerC locBR00 (pairUnion (stars [t7Alt1, t7Alt2]) t7Test) k p j q) :
    (k = 0 ∧ p = 0 ∧ j = 1 ∧ q = 0) ∨ (k = 2 ∧ p = 0 ∧ j = 1 ∧ q = 0) ∨
    (k = 0 ∧ p = 1 ∧ j = 3 ∧ q = 0) ∨ (k = 2 ∧ p = 1 ∧ j = 3 ∧ q = 0) ∨
    (k = 1 ∧ p = 0 ∧ j = 0 ∧ q = 0) ∨ (k = 1 ∧ p = 0 ∧ j = 2 ∧ q = 0) ∨
    (k = 3 ∧ p = 0 ∧ j = 0 ∧ q = 1) ∨ (k = 3 ∧ p = 0 ∧ j = 2 ∧ q = 1) := by
  obtain ⟨x, y, hx, hy, hd⟩ := h
  rcases t7_rayRef hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases t7_rayRef hy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  simp_all [dualC_siteRay_iff, rootSite_eq_iff, locBR00_not_caseTyped_one, not_unifiable_l_r,
    not_unifiable_r_l]

/-- **The alternatives of t7**: the member's two stars, of its split at `i` (calibration; ledger
S0.H3c). -/
theorem t7_altIn {k : Nat} {d : StableSite} :
    AltIn locBR00 (stars [t7Alt1, t7Alt2]) t7Test k d ↔ (k = 0 ∨ k = 2) ∧ d = rootSite 0 := by
  rw [t7Test, altIn_pair_iff]
  constructor
  · rintro ⟨hc, ⟨p, t, h⟩, -⟩
    rcases t7_rayRef (rayRef_pair_iff.mpr h) with ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ |
      ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ | ⟨rfl, -, he⟩ <;>
    obtain ⟨hb, rfl, -⟩ := LocalisedStellar.siteRay_inj he <;>
    first
    | exact absurd hb (by decide)
    | exact absurd hc locBR00_not_caseTyped_one
    | exact ⟨.inl rfl, rfl⟩
    | exact ⟨.inr rfl, rfl⟩
  · rintro ⟨hk | hk, rfl⟩ <;> subst hk
    · exact ⟨locBR00_caseTyped_zero, ⟨0, hatA, rayRef_pair_iff.mp rfl⟩, 2, 0, hatB, by decide,
        by decide, rayRef_pair_iff.mp rfl⟩
    · exact ⟨locBR00_caseTyped_zero, ⟨0, hatB, rayRef_pair_iff.mp rfl⟩, 0, 0, hatA, by decide,
        by decide, rayRef_pair_iff.mp rfl⟩

theorem t7_altIn_unique {k : Nat} {d d' : StableSite}
    (h : AltIn locBR00 (stars [t7Alt1, t7Alt2]) t7Test k d)
    (h' : AltIn locBR00 (stars [t7Alt1, t7Alt2]) t7Test k d') : d' = d :=
  (t7_altIn.mp h').2.trans (t7_altIn.mp h).2.symm

theorem t7_not_altIn_test {k : Nat} (hk : k = 1 ∨ k = 3) (d : StableSite) :
    ¬ AltIn locBR00 (stars [t7Alt1, t7Alt2]) t7Test k d := fun h => by
  have := (t7_altIn.mp h).1
  exfalso
  omega

/-- **The keys of t7's partners** (calibration; ledger S0.H3c): the member's bundles `(i, +)` and
`(y, −)`, facing the test's two stars. -/
theorem t7_skelOf_partner {k p j q : Nat} {K K₁ : SkelKey}
    (hp : PartnerC locBR00 (pairUnion (stars [t7Alt1, t7Alt2]) t7Test) k p j q)
    (hk : SkelOf locBR00 (stars [t7Alt1, t7Alt2]) t7Test k p K)
    (hj : SkelOf locBR00 (stars [t7Alt1, t7Alt2]) t7Test j q K₁) :
    (K = .bundle false (rootSite 0) (rootSite 0) true ∧ K₁ = .ray 1 0) ∨
    (K = .ray 1 0 ∧ K₁ = .bundle false (rootSite 0) (rootSite 0) true) ∨
    (K = .bundle false (rootSite 0) (rootSite 1) false ∧ K₁ = .ray 3 0) ∨
    (K = .ray 3 0 ∧ K₁ = .bundle false (rootSite 0) (rootSite 1) false) := by
  have mem : ∀ {k p K b ℓ t}, (k = 0 ∨ k = 2) →
      (pairUnion (stars [t7Alt1, t7Alt2]) t7Test).rayRef k p =
        some (LocalisedStellar.siteRay b ℓ t) →
      SkelOf locBR00 (stars [t7Alt1, t7Alt2]) t7Test k p K → K = .bundle false (rootSite 0) ℓ b :=
    fun {k p K b ℓ t} hk hr h => by
      have hd := t7_altIn.mpr ⟨hk, rfl⟩
      have := (skelOf_iff_of_altIn hd (fun _ h => t7_altIn_unique hd h) hr K).mp h
      rw [this, show sideOf k = false by rcases hk with rfl | rfl <;> rfl]
  have tst : ∀ {k p K}, (k = 1 ∨ k = 3) →
      SkelOf locBR00 (stars [t7Alt1, t7Alt2]) t7Test k p K → K = .ray k p :=
    fun hk h => (skelOf_iff_of_not_altIn (t7_not_altIn_test hk) _).mp h
  rcases t7_partnerC hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩
  · exact .inl ⟨mem (.inl rfl) rfl hk, tst (.inl rfl) hj⟩
  · exact .inl ⟨mem (.inr rfl) rfl hk, tst (.inl rfl) hj⟩
  · exact .inr (.inr (.inl ⟨mem (.inl rfl) rfl hk, tst (.inr rfl) hj⟩))
  · exact .inr (.inr (.inl ⟨mem (.inr rfl) rfl hk, tst (.inr rfl) hj⟩))
  · exact .inr (.inl ⟨tst (.inl rfl) hk, mem (.inl rfl) rfl hj⟩)
  · exact .inr (.inl ⟨tst (.inl rfl) hk, mem (.inr rfl) rfl hj⟩)
  · exact .inr (.inr (.inr ⟨tst (.inr rfl) hk, mem (.inl rfl) rfl hj⟩))
  · exact .inr (.inr (.inr ⟨tst (.inr rfl) hk, mem (.inr rfl) rfl hj⟩))

/-- **A `+` ray of one of t7's member's stars** (calibration; ledger S0.H3c). -/
theorem t7_guardAt_member {i p : Nat} {d : StableSite} {g : Term signature}
    (h : GuardAt (stars [t7Alt1, t7Alt2]) i d p g) :
    p = 0 ∧ ((i = 0 ∧ g = hatA) ∨ (i = 1 ∧ g = hatB)) := by
  have h' : (pairUnion (stars [t7Alt1, t7Alt2]) t7Test).rayRef (2 * i) p =
      some (LocalisedStellar.siteRay true d g) := by
    rw [rayRef_pairUnion_even]
    exact h
  rcases t7_rayRef h' with ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ |
    ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ | ⟨hk, rfl, he⟩ <;>
  obtain ⟨hb, -, hg⟩ := LocalisedStellar.siteRay_inj he <;>
  first
  | exact absurd hb (by decide)
  | (exfalso; omega)
  | exact ⟨rfl, .inl ⟨by omega, hg⟩⟩
  | exact ⟨rfl, .inr ⟨by omega, hg⟩⟩

/-- **H3_c on t7** (calibration; ledger S0.H3c): the split at `i` is well-shaped, the test has no
alternative, and each bundle faces one star. -/
theorem t7_h3c : H3c locBR00 (stars [t7Alt1, t7Alt2]) t7Test where
  splitsMember :=
    { oneGuard := fun _ _ _ _ _ _ _ h h' =>
        (t7_guardAt_member h).1.trans (t7_guardAt_member h').1.symm
      disjoint := fun _ _ _ _ _ hne _ _ _ _ h h' => by
        rcases (t7_guardAt_member h).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases (t7_guardAt_member h').2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hne
        · exact not_unifiable_hatA_hatB
        · exact not_unifiable_hatB_hatA
        · exact absurd rfl hne
      oneSplit := fun i d d' hi hi' =>
        (t7_altIn.mp (altIn_member (T := t7Test) |>.mpr hi)).2.trans
          (t7_altIn.mp (altIn_member (T := t7Test) |>.mpr hi')).2.symm
      even := fun i i' d s s' hi hi' hs hs' => by
        have h₁ := (t7_altIn.mp (altIn_member (T := t7Test) |>.mpr hi)).1
        have h₂ := (t7_altIn.mp (altIn_member (T := t7Test) |>.mpr hi')).1
        obtain ⟨r, hr, rfl⟩ := stars_eq_some hs
        obtain ⟨r', hr', rfl⟩ := stars_eq_some hs'
        have hi0 : i = 0 ∨ i = 1 := by
          rcases h₁ with hk | hk
          · exact .inl (by omega)
          · exact .inr (by omega)
        have hi0' : i' = 0 ∨ i' = 1 := by
          rcases h₂ with hk | hk
          · exact .inl (by omega)
          · exact .inr (by omega)
        rcases hi0 with rfl | rfl <;> rcases hi0' with rfl | rfl <;>
        obtain rfl := (Option.some.inj hr).symm <;> obtain rfl := (Option.some.inj hr').symm <;>
        exact evenProfiles_listStar
          ⟨sameSignedSite_siteRay, sameSignedSite_siteRay, sameSignedSite_siteRay, trivial⟩ }
  splitsTest := splitsWellShaped_of_noAlt fun i d hi => by
    have := (t7_altIn.mp (altIn_test (M := stars [t7Alt1, t7Alt2]) |>.mpr hi)).1
    exfalso
    omega
  skeleton k p k' p' j q j' q' K K₁ K₂ hk hk' hp hp' hj hj' := by
    rcases t7_skelOf_partner hp hk hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases t7_skelOf_partner hp' hk' hj' with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
    first | rfl | exact absurd h (by decide)
  oneRayPerStar k p j q q' hp hp' := by
    have h₁ := t7_partnerC hp
    have h₂ := t7_partnerC hp'
    omega

/-- **t7's member, in either order of its second alternative, is typed at `locBR00`**
(calibration; ledger S0.universe). -/
theorem t7_typed_member {l : List (Term signature)} (hl : l = t7Alt2 ∨ l = t7Alt2r) :
    Typed b4Signature locBR00 (stars [t7Alt1, l]) :=
  typed_stars fun s hs => ⟨fun _ => none, fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hl with rfl | rfl <;> rcases hs with rfl | rfl <;>
      simp only [t7Alt1, t7Alt2, t7Alt2r, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
      rcases hr with rfl | rfl | rfl
    all_goals first
      | exact rayTyped_siteRay_of_sort locBR00_sites_zero rfl inT_hatA
      | exact rayTyped_siteRay_of_sort locBR00_sites_zero rfl inT_hatB
      | exact rayTyped_siteRay_of_r00 locBR00_sites_one rfl (r00Payload_branch _)⟩

/-- **t7's test is typed at `locBR00`** (calibration; ledger S0.universe): `v` of sort `B`. -/
theorem t7_typed_test : Typed b4Signature locBR00 t7Test :=
  typed_stars fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · refine ⟨fun x => if x = 0 then some sortB else none, fun r hr => ?_⟩
      rw [List.mem_singleton.mp hr]
      exact rayTyped_siteRay_of_sort locBR00_sites_zero rfl
        (InTWith.var ⟨rfl, ⟨hatA, isValue_hatA⟩⟩)
    · refine ⟨fun _ => none, fun r hr => ?_⟩
      rw [List.mem_singleton.mp hr]
      exact rayTyped_siteRay_of_r00 locBR00_sites_one rfl (r00Payload_branch _)

/-- **The stars of t7's union** (calibration; ledger S0.psh). -/
theorem t7_occurs {k : Nat} (h : Occurs (pairUnion (stars [t7Alt1, t7Alt2]) t7Test) k) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  have h' := occurs_pair_iff.mp (show Occurs (pairUnion (stars [t7Alt1, t7Alt2])
    (stars [[minusRay (rootSite 0) X], [plusRay (rootSite 1) lTerm]])) k from h)
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at h'
  rcases h' with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rcases Nat.lt_or_ge (k / 2) 1 with h | h
    · exact .inl (by omega)
    · exact .inr (.inr (.inl (by omega)))
  · rcases Nat.lt_or_ge (k / 2) 1 with h | h
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (.inr (by omega)))

/-- **t7's skeleton is a tree: the member's split, with the test's two stars at its two bundles**
(calibration; ledger S0.H3c). -/
theorem t7_skeletonTree : SkeletonTree locBR00 (stars [t7Alt1, t7Alt2]) t7Test := by
  have hlink : ∀ {K K'}, SkelLink locBR00 (stars [t7Alt1, t7Alt2]) t7Test K K' →
      (K = .bundle false (rootSite 0) (rootSite 0) true ∧ K' = .ray 1 0) ∨
      (K = .ray 1 0 ∧ K' = .bundle false (rootSite 0) (rootSite 0) true) ∨
      (K = .bundle false (rootSite 0) (rootSite 1) false ∧ K' = .ray 3 0) ∨
      (K = .ray 3 0 ∧ K' = .bundle false (rootSite 0) (rootSite 1) false) :=
    fun ⟨_, _, _, _, hk, hj, hp⟩ => t7_skelOf_partner hp hk hj
  have hd : AltIn locBR00 (stars [t7Alt1, t7Alt2]) t7Test 0 (rootSite 0) :=
    t7_altIn.mpr ⟨.inl rfl, rfl⟩
  refine skeletonTree_of_star (.alt false (rootSite 0)) (fun K K' h => ?_)
    (fun K₁ K₁' K₂ K₂' h₁ h₂ hv hC => ?_) (fun V ⟨k, hk, hV⟩ => ?_)
  · rcases hlink h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr ⟨by decide, rfl⟩
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr ⟨by decide, rfl⟩
  · rcases hlink h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
    | exact absurd rfl hC
    | (rcases hlink h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact ⟨rfl, rfl⟩ | exact absurd hv (by decide))
  · rcases t7_occurs hk with rfl | rfl | rfl | rfl
    · exact .inl ((vertexLabelOf_iff_of_altIn hd (fun _ h => t7_altIn_unique hd h) V).mp hV)
    · have hV' := (vertexLabelOf_iff_of_noAlt (t7_not_altIn_test (.inl rfl)) V).mp hV
      subst hV'
      exact .inr ⟨_, _, ⟨0, 0, 1, 0,
        (skelOf_iff_of_altIn (t := hatA) hd (fun _ h => t7_altIn_unique hd h) rfl _).mpr rfl,
        (skelOf_iff_of_not_altIn (t7_not_altIn_test (.inl rfl)) _).mpr rfl,
        ⟨_, _, rfl, rfl, dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_hatA, plainTerm_X,
          .inl locBR00_caseTyped_zero⟩⟩⟩, rfl, rfl⟩
    · have hd' := t7_altIn.mpr ⟨.inr rfl, rfl⟩
      exact .inl ((vertexLabelOf_iff_of_altIn hd' (fun _ h => t7_altIn_unique hd' h) V).mp hV)
    · have hV' := (vertexLabelOf_iff_of_noAlt (t7_not_altIn_test (.inr rfl)) V).mp hV
      subst hV'
      exact .inr ⟨_, _, ⟨0, 1, 3, 0,
        (skelOf_iff_of_altIn (t := lTerm) hd (fun _ h => t7_altIn_unique hd h) rfl _).mpr rfl,
        (skelOf_iff_of_not_altIn (t7_not_altIn_test (.inr rfl)) _).mpr rfl,
        ⟨_, _, rfl, rfl, dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_branchTerm _,
          plainTerm_branchTerm _, .inr (unifiable_refl _)⟩⟩⟩, rfl, rfl⟩

/-- **The rays with partners of t7** (calibration; ledger S0.duality). -/
theorem t7_hasPartner {k p : Nat}
    (h : HasPartner locBR00 (pairUnion (stars [t7Alt1, t7Alt2]) t7Test) k p) :
    ((k = 0 ∨ k = 2) ∧ (p = 0 ∨ p = 1)) ∨ ((k = 1 ∨ k = 3) ∧ p = 0) := by
  obtain ⟨j, q, hp⟩ := h
  rcases t7_partnerC hp with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ |
    ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
  · exact .inl ⟨.inl rfl, .inl rfl⟩
  · exact .inl ⟨.inr rfl, .inl rfl⟩
  · exact .inl ⟨.inl rfl, .inr rfl⟩
  · exact .inl ⟨.inr rfl, .inr rfl⟩
  · exact .inr ⟨.inl rfl, rfl⟩
  · exact .inr ⟨.inl rfl, rfl⟩
  · exact .inr ⟨.inr rfl, rfl⟩
  · exact .inr ⟨.inr rfl, rfl⟩

/-- **t7 has `BundleRaysApart` and `BundleRaysReached`** (calibration; ledger S0.H3c): in each
alternative only `−y(l)` of the bundle `(y, −)` has a partner, and each alternative has it. -/
theorem t7_bundleRays :
    BundleRaysApart locBR00 (stars [t7Alt1, t7Alt2]) t7Test ∧
      BundleRaysReached locBR00 (stars [t7Alt1, t7Alt2]) t7Test := by
  refine ⟨fun k d p p' b ℓ t t' hd hr hr' hp hp' => ?_,
    fun k k' d p b ℓ t hd hd' _ hr hp => ?_⟩
  · have hk := (t7_altIn.mp hd).1
    rcases t7_hasPartner hp with ⟨-, hp0 | hp1⟩ | ⟨hk', -⟩ <;>
      rcases t7_hasPartner hp' with ⟨-, hp0' | hp1'⟩ | ⟨hk'', -⟩
    all_goals first
      | (exfalso; omega)
      | exact .inl (by omega)
      | skip
    · subst hp0 hp1'
      rcases t7_rayRef hr with h | h | h | h | h | h | h | h <;>
        rcases t7_rayRef hr' with h' | h' | h' | h' | h' | h' | h' | h' <;>
        first
        | (exfalso; omega)
        | (obtain ⟨-, -, he⟩ := h; obtain ⟨-, -, he'⟩ := h'
           obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
           obtain ⟨-, h₂, -⟩ := LocalisedStellar.siteRay_inj he'
           exact absurd (rootSite_eq_iff.mp h₂) (by decide))
    · subst hp1 hp0'
      rcases t7_rayRef hr with h | h | h | h | h | h | h | h <;>
        rcases t7_rayRef hr' with h' | h' | h' | h' | h' | h' | h' | h' <;>
        first
        | (exfalso; omega)
        | (obtain ⟨-, -, he⟩ := h; obtain ⟨-, -, he'⟩ := h'
           obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
           obtain ⟨-, h₂, -⟩ := LocalisedStellar.siteRay_inj he'
           exact absurd (rootSite_eq_iff.mp h₂) (by decide))
  · have hk := (t7_altIn.mp hd).1
    have hk' := (t7_altIn.mp hd').1
    rcases t7_hasPartner hp with ⟨-, rfl | rfl⟩ | ⟨h, -⟩
    · rcases t7_rayRef hr with h | h | h | h | h | h | h | h <;>
        first
        | (exfalso; omega)
        | (obtain ⟨-, -, he⟩ := h
           obtain ⟨-, rfl, -⟩ := LocalisedStellar.siteRay_inj he
           exact .inl locBR00_caseTyped_zero)
    · rcases t7_rayRef hr with h | h | h | h | h | h | h | h <;>
        first
        | (exfalso; omega)
        | (obtain ⟨-, -, he⟩ := h
           obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
           rcases hk' with rfl | rfl
           · exact .inr ⟨1, lTerm, rfl, 3, 0, ⟨_, _, rfl, rfl, dualC_siteRay_iff.mpr ⟨rfl, rfl,
               plainTerm_branchTerm _, plainTerm_branchTerm _, .inr (unifiable_refl _)⟩⟩⟩
           · exact .inr ⟨1, lTerm, rfl, 3, 0, ⟨_, _, rfl, rfl, dualC_siteRay_iff.mpr ⟨rfl, rfl,
               plainTerm_branchTerm _, plainTerm_branchTerm _, .inr (unifiable_refl _)⟩⟩⟩)
    · exfalso; omega

/-- **The links of t7's diagram on its first alternative** (calibration; ledger S0.psh): `+i(â)` to
`−i(v)`, and `−y(l)` to `+y(l)`. -/
def t7Link : Fin 2 → LinkEdge (pairUnion (stars [t7Alt1, t7Alt2]) t7Test) (DualC locBR00)
  | ⟨0, _⟩ =>
    { source := 0, target := 1, left := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_hatA, plainTerm_X,
        .inl locBR00_caseTyped_zero⟩ }
  | ⟨_ + 1, _⟩ =>
    { source := 0, target := 3, left := ⟨_, _, rfl, ⟨1, by decide⟩⟩,
      right := ⟨_, _, rfl, ⟨0, by decide⟩⟩,
      link := dualC_siteRay_iff.mpr ⟨rfl, rfl, plainTerm_branchTerm _, plainTerm_branchTerm _,
        .inr (unifiable_refl _)⟩ }

/-- **t7's diagram on its first alternative** `[−i(v)]`–`[+i(â), −y(l), −y(r)]`–`[+y(l)]`
(calibration; ledger S0.psh). -/
def t7Diagram : PairDiagram locBR00 (stars [t7Alt1, t7Alt2]) t7Test :=
  LinkDiagram.starOf 0 rfl t7Link (fun i => by rcases i with ⟨_ | _, _⟩ <;> rfl)
    (fun i j h => by
      rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩
      · rfl
      · exact absurd h (show ¬ ((0 : Nat) = 1) by decide)
      · exfalso; omega
      · exact absurd h (show ¬ ((1 : Nat) = 0) by decide)
      · rfl
      all_goals exfalso; omega)

/-- **t7's diagram is correct and saturated** (calibration; ledger S0.psh): `v = â` and `l = l`,
and every ray with a partner of its three stars is linked. -/
theorem t7Diagram_correctSaturated : t7Diagram.CorrectSaturated := by
  refine ⟨LinkDiagram.starOf_correct (fun x => .var x)
    (fun i => if i.val = 0 then fun _ => hatA else fun x => .var x) fun i => ?_,
    LinkDiagram.starOf_saturated (fun p hp => ?_) (fun i p hp => ?_)⟩
  · rcases i with ⟨_ | _ | i, hi⟩
    · show Term.subst _ (Term.underlying (plusRay (rootSite 0) hatA)) =
        Term.subst _ (Term.underlying (minusRay (rootSite 0) X))
      rw [LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_hatA,
        LocalisedStellar.subst_underlying_siteRay _ _ _ plainTerm_X, Term.subst_var]
      rfl
    · rfl
    · exfalso; omega
  · rcases t7_hasPartner hp with ⟨-, rfl | rfl⟩ | ⟨h, -⟩
    · exact ⟨⟨0, by decide⟩, rfl⟩
    · exact ⟨⟨1, by decide⟩, rfl⟩
    · exfalso; omega
  · rcases i with ⟨_ | _ | i, hi⟩
    · rcases t7_hasPartner (show HasPartner locBR00 _ 1 p from hp) with ⟨h, -⟩ | ⟨-, rfl⟩
      · exfalso; omega
      · rfl
    · rcases t7_hasPartner (show HasPartner locBR00 _ 3 p from hp) with ⟨h, -⟩ | ⟨-, rfl⟩
      · exfalso; omega
      · rfl
    · exfalso; omega

/-- **t7's stars are labelled** (calibration; ledger S0.H3c): the member's two by their split, the
test's two by themselves. -/
theorem t7_labelled : Labelled locBR00 (stars [t7Alt1, t7Alt2]) t7Test := fun k hk => by
  rcases t7_occurs hk with rfl | rfl | rfl | rfl
  · exact ⟨_, .inl ⟨_, t7_altIn.mpr ⟨.inl rfl, rfl⟩, rfl⟩⟩
  · exact ⟨_, .inr ⟨fun ⟨d, h⟩ => t7_not_altIn_test (.inl rfl) d h, rfl⟩⟩
  · exact ⟨_, .inl ⟨_, t7_altIn.mpr ⟨.inr rfl, rfl⟩, rfl⟩⟩
  · exact ⟨_, .inr ⟨fun ⟨d, h⟩ => t7_not_altIn_test (.inr rfl) d h, rfl⟩⟩

/-- **t7 passes, through the tree lemma** (calibration; ledger S0.psh): the pair is in the universe,
its skeleton is a tree, `BundleRaysApart` and `BundleRaysReached` hold, and it has a correct
saturated diagram (`pSh_of_tree_of_labelled`). -/
theorem t7_psh : PSh locBR00 (stars [t7Alt1, t7Alt2]) t7Test :=
  pSh_of_tree_of_labelled
    ⟨⟨t7_typed_member (.inl rfl), _, supportBelow_stars _⟩,
      ⟨t7_typed_test, _, supportBelow_stars _⟩, t7_h3c⟩
    t7_labelled t7_bundleRays.1 t7_bundleRays.2 t7_skeletonTree ⟨_, t7Diagram_correctSaturated⟩

/-- **The swap of t7's second alternative's two `−y` rays** (calibration; ledger S0.psh): its ray
order against `t7Alt2r`'s. -/
def t7Swap : IndexBijection (Fin 3) (Fin 3) where
  forward j := if j.val = 1 then ⟨2, by decide⟩ else if j.val = 2 then ⟨1, by decide⟩ else j
  backward j := if j.val = 1 then ⟨2, by decide⟩ else if j.val = 2 then ⟨1, by decide⟩ else j
  leftInv := by decide
  rightInv := by decide

/-- **`t7Alt2` and `t7Alt2r` are one star up to ray order** (calibration; ledger S0.psh). -/
def t7SwapMap : (listStar t7Alt2).VariantMap (listStar t7Alt2r) where
  rays := t7Swap
  permutation := VariablePermutation.identity
  maps i := by
    rw [show VariablePermutation.identity.forward = id from rfl, Term.rename_id]
    rcases i with ⟨_ | _ | _ | k, hk⟩
    · rfl
    · rfl
    · rfl
    · exact absurd hk (by show ¬ (_ < 3); omega)

/-- **The two presentations of t7's member are presentation-equivalent** (calibration; ledger
S0.psh): the stars kept, the second's rays permuted. -/
theorem t7_presentationEquivalent :
    (stars [t7Alt1, t7Alt2]).PresentationEquivalent (stars [t7Alt1, t7Alt2r]) := by
  have occ : ∀ {l l' : List (List (Term signature))}, l.length = l'.length → ∀ k,
      (stars l k).isSome = true → (stars l' k).isSome = true := fun hl k h => by
    have := RawConstellation.ofList_isSome_iff.mp h
    refine RawConstellation.ofList_isSome_iff.mpr ?_
    simpa [hl] using this
  let e : IndexBijection (stars [t7Alt1, t7Alt2]).Occurrence
      (stars [t7Alt1, t7Alt2r]).Occurrence :=
    { forward := fun i =>
        ⟨i.val, occ (l := [t7Alt1, t7Alt2]) (l' := [t7Alt1, t7Alt2r]) rfl i.val i.property⟩
      backward := fun i =>
        ⟨i.val, occ (l := [t7Alt1, t7Alt2r]) (l' := [t7Alt1, t7Alt2]) rfl i.val i.property⟩
      leftInv := fun _ => rfl
      rightInv := fun _ => rfl }
  refine ⟨{ occurrence := e, star := fun i => ?_ }⟩
  rcases i with ⟨_ | _ | k, hk⟩
  · exact RawStar.VariantMap.refl _
  · exact t7SwapMap
  · exfalso
    have := RawConstellation.ofList_isSome_iff.mp hk
    simp at this
    omega

/-- **VH's t7 (c2), proved** (calibration; ledger S0.psh; `fixtureT7c2`; VH report l. 253 and
repair 7, l. 282): the two presentations of the member, which differ only in the order of the
second alternative's rays, are `~E`; so, both typed, they get one verdict against the typed test
(`psh_iff_of_erasedEquivalent`); and the first passes, through the tree lemma. Under the scripts'
rank labels they got 1 and 2 classes; under bundle labels both pass. -/
theorem fixtureT7c2_holds : fixtureT7c2 := by
  have hE :
      LocalisedStellar.ErasedEquivalent (stars [t7Alt1, t7Alt2]) (stars [t7Alt1, t7Alt2r]) := by
    refine LocalisedStellar.erasedEquivalent_iff_presentationEquivalent.mpr ?_
    rw [erasePlain_stars, erasePlain_stars]
    simpa only [List.map_cons, List.map_nil, t7Alt1, t7Alt2, t7Alt2r, List.filter_cons,
      keepB_siteRay, ↓reduceIte, List.filter_nil] using t7_presentationEquivalent
  exact ⟨hE, psh_iff_of_erasedEquivalent (t7_typed_member (.inl rfl)) t7_typed_test
    (t7_typed_member (.inr rfl)) t7_typed_test hE (LocalisedStellar.ErasedEquivalent.refl _),
    t7_psh⟩

/-! ## `id_U ≃_c const û`, which are not `~E` (`fixtureIdU`) -/

/-- **`û` is a value of `U`** (calibration; ledger S0.pres). -/
theorem isValue_hatU : IsValue b4Signature sortU hatU :=
  InTWith.base (S := b4Signature) (c := B4Ctor.u) (us := Fin.elim0) fun i => i.elim0

/-- **`û` is the one value of `U`** (calibration; ledger S0.pres; VH report l. 169, (J-H3c): "the
singleton U"). -/
theorem eq_hatU_of_isValue {w : Term signature} (h : IsValue b4Signature sortU w) : w = hatU := by
  generalize hs : sortU = s at h
  cases h with
  | var hv => exact hv.elim
  | unit => cases hs
  | inl _ => cases hs
  | inr _ => cases hs
  | pair _ _ => cases hs
  | @base c us _ =>
      cases c <;> try cases hs
      unfold hatU
      congr 1
      funext i
      exact i.elim0

/-- **`id = [+i(x), −o(x)]` is typed at `{i : U, o : U}`** (calibration; ledger S0.universe). -/
theorem typed_idArrow_U : Typed b4Signature (locIO sortU sortU) idArrow :=
  typed_stars fun s hs => ⟨fun x => if x = 0 then some sortU else none, fun r hr => by
    rw [List.mem_singleton.mp hs] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact rayTyped_siteRay_of_sort (.inl rfl) rfl (InTWith.var ⟨rfl, ⟨hatU, isValue_hatU⟩⟩)
    · exact rayTyped_siteRay_of_sort (.inr rfl) rfl (InTWith.var ⟨rfl, ⟨hatU, isValue_hatU⟩⟩)⟩

/-- **`const û = [+i(x), −o(û)]` is typed at `{i : U, o : U}`** (calibration; ledger
S0.universe). -/
theorem typed_constU : Typed b4Signature (locIO sortU sortU) constU :=
  typed_stars fun s hs => ⟨fun x => if x = 0 then some sortU else none, fun r hr => by
    rw [List.mem_singleton.mp hs] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact rayTyped_siteRay_of_sort (.inl rfl) rfl (InTWith.var ⟨rfl, ⟨hatU, isValue_hatU⟩⟩)
    · exact rayTyped_siteRay_of_sort (.inr rfl) rfl
        (InTWith.base (S := b4Signature) (c := B4Ctor.u) (us := Fin.elim0) fun i => i.elim0)⟩

/-- **The one-value substitution of `x` by `û` makes `id` and `const û` one constellation**
(calibration; ledger S0.pres): both become `[+i(û), −o(û)]`. -/
theorem replaceStar_oneValue_idArrow_constU :
    replaceStar idArrow 0 [instanceStar (listStar [plusRay (rootSite 0) X, minusRay (rootSite 1) X])
      (oneValueSubst 0 hatU)] =
    replaceStar constU 0 [instanceStar (listStar [plusRay (rootSite 0) X,
      minusRay (rootSite 1) hatU]) (oneValueSubst 0 hatU)] := by
  have he : eraseStar idArrow 0 = eraseStar constU 0 := by
    funext k
    unfold eraseStar
    split
    · rfl
    · rename_i hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rfl
  unfold replaceStar
  rw [he, instanceStar, instanceStar, LocalisedStellar.mapRays_listStar,
    LocalisedStellar.mapRays_listStar]
  simp only [List.map_cons, List.map_nil, LocalisedStellar.subst_siteRay,
    Term.subst_of_ground ground_hatU]
  rfl

/-- **`id_U ≃_c const û`** (calibration; ledger S0.interface; VH report l. 169, (J-H3c): "Refine
both guards by u ↦ û (m = 1)"): the one-value substitution (`equivC_oneValue`) takes each to
`[+i(û), −o(û)]`, `U` having the one value `û`. -/
theorem equivC_idArrow_constU : EquivC (locIO sortU sortU) idArrow constU := by
  let Γ : SortCtx b4Signature := fun x => if x = 0 then some sortU else none
  have hX : ∀ (b : Bool) (ℓ : StableSite), ℓ = rootSite 0 ∨ ℓ = rootSite 1 →
      RayTyped b4Signature (locIO sortU sortU) Γ (LocalisedStellar.siteRay b ℓ X) := by
    rintro b ℓ (rfl | rfl)
    · exact rayTyped_siteRay_of_sort (.inl rfl) rfl (InTWith.var ⟨rfl, ⟨hatU, isValue_hatU⟩⟩)
    · exact rayTyped_siteRay_of_sort (.inr rfl) rfl (InTWith.var ⟨rfl, ⟨hatU, isValue_hatU⟩⟩)
  have hΓ₁ : ∀ i, RayTyped b4Signature (locIO sortU sortU) Γ
      ((listStar [plusRay (rootSite 0) X, minusRay (rootSite 1) X]).2 i) := by
    intro i
    rcases i with ⟨_ | _ | k, hk⟩
    · exact hX _ _ (.inl rfl)
    · exact hX _ _ (.inr rfl)
    · exact absurd hk (by show ¬ (_ < 2); omega)
  have hΓ₂ : ∀ i, RayTyped b4Signature (locIO sortU sortU) Γ
      ((listStar [plusRay (rootSite 0) X, minusRay (rootSite 1) hatU]).2 i) := by
    intro i
    rcases i with ⟨_ | _ | k, hk⟩
    · exact hX _ _ (.inl rfl)
    · exact rayTyped_siteRay_of_sort (.inr rfl) rfl
        (InTWith.base (S := b4Signature) (c := B4Ctor.u) (us := Fin.elim0) fun i => i.elim0)
    · exact absurd hk (by show ¬ (_ < 2); omega)
  have h₁ := equivC_oneValue (Φ := idArrow) (i₀ := 0) rfl typed_idArrow_U hΓ₁
    (mem_starVars.mpr ⟨⟨0, by decide⟩, hasVar_siteRay rfl⟩) rfl isValue_hatU
    (fun _ hw => eq_hatU_of_isValue hw)
  have h₂ := equivC_oneValue (Φ := constU) (i₀ := 0) rfl typed_constU hΓ₂
    (mem_starVars.mpr ⟨⟨0, by decide⟩, hasVar_siteRay rfl⟩) rfl isValue_hatU
    (fun _ hw => eq_hatU_of_isValue hw)
  rw [replaceStar_oneValue_idArrow_constU] at h₁
  exact fun T hT => (h₁ T hT).trans (h₂ T hT).symm

/-- **`id` and `const û` are not `~E`** (calibration; ledger S0.interface): their erasures are
themselves, and a presentation equivalence would send `id`'s ray `−o(x)` to a renaming of it, which
`const û`'s rays, `+i(x)` and `−o(û)`, are not. -/
theorem not_erasedEquivalent_idArrow_constU :
    ¬ LocalisedStellar.ErasedEquivalent idArrow constU := by
  intro h
  obtain ⟨e⟩ := LocalisedStellar.erasedEquivalent_iff_presentationEquivalent.mp h
  have h₁ : LocalisedStellar.erasePlain idArrow = idArrow := by
    rw [idArrow, erasePlain_stars]
    simp only [List.map_cons, List.map_nil, List.filter_cons, keepB_siteRay, ↓reduceIte,
      List.filter_nil]
  have h₂ : LocalisedStellar.erasePlain constU = constU := by
    rw [constU, erasePlain_stars]
    simp only [List.map_cons, List.map_nil, List.filter_cons, keepB_siteRay, ↓reduceIte,
      List.filter_nil]
  rw [h₁, h₂] at e
  obtain ⟨κ, β, π, hf, -, -, -⟩ := LocalisedStellar.presentationEquiv_refMap e
  have hr := hf (k := 0) (p := 1) (x := minusRay (rootSite 1) X) rfl
  rw [constU, rayRef_stars, Option.bind_eq_some_iff] at hr
  obtain ⟨s, hs, hy⟩ := hr
  have hs' := List.mem_of_getElem? hs
  rw [List.mem_singleton] at hs'
  subst hs'
  have hy' := List.mem_of_getElem? hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
  rw [LocalisedStellar.rename_siteRay] at hy'
  rcases hy' with h | h
  · exact absurd (LocalisedStellar.siteRay_inj h).1 (by decide)
  · have := (LocalisedStellar.siteRay_inj h).2.2
    cases this

/-- **`id_U ≃_c const û`, which are not `~E`, proved** (calibration; ledger S0.interface;
`fixtureIdU`; VH report l. 169, (J-H3c); H report l. 452): so `≃_c` does not imply `~E`, the
converse of `equivC_of_erasedEquivalent` fails, and the review of #483's hand claim is now a
theorem. -/
theorem fixtureIdU_holds : fixtureIdU :=
  ⟨equivC_idArrow_constU, not_erasedEquivalent_idArrow_constU⟩

end Fixtures

end TranscendentalSyntax.MLL.CaseTyped
