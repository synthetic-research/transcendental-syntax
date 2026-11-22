import Calibration.DerivationConnectednessExamples
import TranscendentalSyntax.LocatedOneClassTests

/-!
# Polarised switching tests: `tensorAxioms` passes, MIX fails, and the unflipped test fails

A calibration of `LocatedOneClassTests` (#58, C3, PR 1 of the one-class completeness study).
`StrictOneP Γ V` is #337's `StrictOne` for the polarised vehicle `[+s_u, −s_v]`: `V ∈ 𝒰_L` and
exactly one correct saturated class against every polarised switching test, #337's test flipped at
the negative leaves. A reconstruction (#58's evidence label 6), counting classes, on the library's
ray-injective execution, which ES2022 Def 2.16 does not ask for, at the stable sites, with no basis.

- **`tensorAxioms` passes.** Its polarised test, for every switching, is
  `[−s_{0l}, −s_{0r}] ⊎ [+s₁] ⊎ [+s₂]` (`tensorAxioms_polarisedTest`, an equality of
  presentations up to empty padding), and its polarised vehicle `[+s_{0l}, −s₁] ⊎ [+s_{0r}, −s₂]`
  passes every polarised test (`tensorAxioms_strictOneP`, from MIX-freeness).
- **MIX fails** (`mixAxioms_not_strictOneP`): the polarised vehicle of #329's `mixAxioms` is not
  in `StrictOneP`, as its structure is not `CorrectMLL`.
- **The unflipped test fails, so the flip is needed** (`axiom₀_unflipped_not_singleClass`,
  `axiom₀_not_strictOne`). At `⊢ X₀, X₀^⊥`, the polarised vehicle `[+s₀, −s₁]` passes every
  polarised test (`axiom₀_strictOneP`), but against #337's unflipped test the union is
  `[+s₀, −s₁] ⊎ [−s₀] ⊎ [−s₁]`: `s₁` holds two negative rays and no positive one, so the star
  `[−s₁]` is linked to nothing and there are two classes. So the polarised vehicle is not in #337's
  `StrictOne`.

**Not claimed.** Any relation to `⟦⊢ Γ⟧¹`; ES2022 Def 6.13 or Thm 6.14 as printed; atom-index
typing.
-/

namespace TranscendentalSyntax.MLL.LocatedOneClassTestsExamples

open SourceStellar ProofLikeStructure DerivationConnectednessExamples

/-! ## `tensorAxioms` -/

/-- **A one-ray star after the flip.** -/
theorem flipAt_unary {M : StableSite → Prop} (r : Term signature) :
    flipAt M (RawConstellation.ofList [listStar [r]]) =
      RawConstellation.ofList [listStar [flipRay M r]] := by
  show RawConstellation.mapRays _ _ = _
  rw [RawConstellation.mapRays_ofList]
  show RawConstellation.ofList [RawStar.mapRays _ _] = _
  show RawConstellation.ofList [(⟨1, _⟩ : RawStar signature)] =
    RawConstellation.ofList [(⟨1, _⟩ : RawStar signature)]
  congr 3
  funext k
  match k with
  | ⟨0, _⟩ => rfl

/-- **A two-ray star after the flip.** -/
theorem flipAt_binary {M : StableSite → Prop} (r s : Term signature) :
    flipAt M (RawConstellation.ofList [listStar [r, s]]) =
      RawConstellation.ofList [listStar [flipRay M r, flipRay M s]] := by
  show RawConstellation.mapRays _ _ = _
  rw [RawConstellation.mapRays_ofList]
  show RawConstellation.ofList [RawStar.mapRays _ _] = _
  show RawConstellation.ofList [(⟨2, _⟩ : RawStar signature)] =
    RawConstellation.ofList [(⟨2, _⟩ : RawStar signature)]
  congr 3
  funext k
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- The leaves of `X₀ ⊗ X₁` are not negative leaves of `⊢ X₀ ⊗ X₁, X₀^⊥, X₁^⊥`. -/
theorem not_negLeaf_tensor {d : Branch} : ¬ negLeafSites Γtensor (.address (0, [d])) := by
  rintro ⟨x, i, ⟨B, hB, hx⟩, he⟩
  cases StableSite.address.inj he
  cases d <;> simp [Γtensor] at hB <;> subst hB <;> simp [Formula.at?] at hx

/-- **`tensorAxioms`' polarised test**: `[−s_{0l}, −s_{0r}] ⊎ [+s₁] ⊎ [+s₂]`, padded with empty
constellations, for every switching (`⊢ X₀ ⊗ X₁, X₀^⊥, X₁^⊥` has no par). -/
theorem tensorAxioms_polarisedTest (ϕ : Switching) :
    polarisedTest Γtensor ϕ =
      ((RawConstellation.ofList [listStar [stableRay false (.address (0, [.left])),
          stableRay false (.address (0, [.right]))]]).disjointUnion
        ((emptyConstellation signature).disjointUnion (emptyConstellation signature))).disjointUnion
      (((RawConstellation.ofList [listStar [stableRay true (.address (1, []))]]).disjointUnion
          (emptyConstellation signature)).disjointUnion
        (((RawConstellation.ofList [listStar [stableRay true (.address (2, []))]]).disjointUnion
          (emptyConstellation signature)).disjointUnion (emptyConstellation signature))) := by
  have h₁ : negLeafSites Γtensor (.address (1, [])) := ⟨(1, []), 0, ⟨_, rfl, rfl⟩, rfl⟩
  have h₂ : negLeafSites Γtensor (.address (2, [])) := ⟨(2, []), 1, ⟨_, rfl, rfl⟩, rfl⟩
  show flipAt (negLeafSites Γtensor) (conclusionsTest ϕ
    [(.tensor (.atom 0) (.atom 1), 0), (.negAtom 0, 1), (.negAtom 1, 2)]) = _
  simp only [conclusionsTest, locatedTest, testRoot, testRest, flipAt_disjointUnion, flipAt_empty,
    flipAt_unary, flipAt_binary, child, List.singleton_append, List.nil_append, leafRay]
  rw [flipRay_stableRay_of_not_mem not_negLeaf_tensor, flipRay_stableRay_of_not_mem
    not_negLeaf_tensor, flipRay_stableRay_of_mem h₁, flipRay_stableRay_of_mem h₂]
  rfl

/-- **`tensorAxioms`' polarised vehicle passes every polarised switching test.** -/
theorem tensorAxioms_strictOneP : StrictOneP Γtensor tensorAxioms.oneVehicle :=
  tensorAxioms.strictOneP_of_mixFree ⟨trivial, trivial⟩

/-! ## MIX -/

/-- **`mixAxioms`' polarised vehicle is not in the polarised strict interpretation**: its structure
is not `CorrectMLL` (#329's `mixAxioms_not_correctMLL`). -/
theorem mixAxioms_not_strictOneP : ¬ StrictOneP Γmix mixAxioms.oneVehicle := fun h => by
  have := mixAxioms.correctMLL_iff_strictOneP.mpr h
  rw [mixAxioms_not_correctMLL] at this
  cases this

/-! ## The unflipped test at `⊢ X₀, X₀^⊥` -/

/-- `⊢ X₀, X₀^⊥`. -/
def Γax : List Formula := [.atom 0, .negAtom 0]

/-- **The axiom on `X₀`.** -/
def axiom₀ : Derivation Γax := .ax 0

/-- **Its polarised vehicle is `[+s₀, −s₁]`.** -/
theorem axiom₀_oneVehicle : axiom₀.oneVehicle = oneLinkingVehicle [((0, []), (1, []))] := by
  unfold Derivation.oneVehicle
  congr 1

/-- **The polarised vehicle passes every polarised test.** -/
theorem axiom₀_strictOneP : StrictOneP Γax axiom₀.oneVehicle :=
  axiom₀.strictOneP_of_mixFree trivial

/-- **The rays of `[+s₀, −s₁]`.** -/
theorem axiom₀_rayRef {i t : Nat} {v : Term signature} (h : axiom₀.oneVehicle.rayRef i t = some v) :
    (i = 0 ∧ t = 0 ∧ v = stableRay true (.address (0, []))) ∨
      (i = 0 ∧ t = 1 ∧ v = stableRay false (.address (1, []))) := by
  rw [axiom₀_oneVehicle] at h
  unfold RawConstellation.rayRef at h
  rw [oneLinkingVehicle_apply] at h
  rcases i with _ | i
  · rcases t with _ | _ | t
    · exact .inl ⟨rfl, rfl, (Option.some.inj h).symm⟩
    · exact .inr ⟨rfl, rfl, (Option.some.inj h).symm⟩
    · simp [oneLinkStar, binaryStar] at h
      exact absurd h.1 (by omega)
  · simp at h

/-- **Against #337's unflipped test, `[+s₀, −s₁]` has more than one class**, for every switching:
the union is `[+s₀, −s₁] ⊎ [−s₀] ⊎ [−s₁]`, and the star `[−s₁]` of the test is linked to nothing,
as `s₁` holds no positive ray. -/
theorem axiom₀_unflipped_not_singleClass (ϕ : Switching) :
    ¬ (axiom₀.oneVehicle.disjointUnion (switchingTest Γax ϕ)).SingleClass selectStable := by
  intro h
  have hVl := axiom₀_strictOneP.1
  have hTl := switchingTest_linearAt Γax ϕ
  obtain ⟨⟨N, hN⟩, -, -⟩ := hVl.1
  obtain ⟨⟨N', hN'⟩, -, -⟩ := hTl.1
  have hNΦ := hN.disjointUnion hN'
  have hlink : (axiom₀.oneVehicle.disjointUnion (switchingTest Γax ϕ)).RenamingLinked
      selectStable :=
    Locations.LocatedAt.renamingLinked (Locations.LocatedAt.disjointUnion hVl.2 hTl.2)
  have ref : ∀ {a t : Nat} {w : Term signature},
      (axiom₀.oneVehicle.disjointUnion (switchingTest Γax ϕ)).rayRef a t = some w →
      (a = 0 ∧ t = 0 ∧ w = stableRay true (.address (0, []))) ∨
      (a = 0 ∧ t = 1 ∧ w = stableRay false (.address (1, []))) ∨
      (a % 2 = 1 ∧ ∃ x, w = leafRay x ∧
        (switchingTest Γax ϕ).rayRef (a / 2) t = some (leafRay x)) := by
    intro a t w hw
    rw [RawConstellation.rayRef_disjointUnion] at hw
    by_cases ha : a % 2 = 0
    · simp only [ha, ↓reduceIte] at hw
      rcases axiom₀_rayRef hw with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
      · exact .inl ⟨by omega, h₂, h₃⟩
      · exact .inr (.inl ⟨by omega, h₂, h₃⟩)
    · simp only [ha, ↓reduceIte] at hw
      obtain ⟨x, -, hx, -⟩ := switchingTest_ref ϕ hw
      exact .inr (.inr ⟨by omega, x, hx, hx ▸ hw⟩)
  have hone : (axiom₀.oneVehicle.disjointUnion (switchingTest Γax ϕ)).AtMostOnePartner
      selectStable := by
    rw [RawConstellation.atMostOnePartner_iff_refs]
    intro a b c v w w' ha hb hc hw hw'
    rcases ref ha with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, x, rfl, -⟩ <;>
      rcases ref hb with ⟨hb₁, hb₂, rfl⟩ | ⟨hb₁, hb₂, rfl⟩ | ⟨hb₁, y, rfl, hby⟩ <;>
      rcases ref hc with ⟨hc₁, hc₂, rfl⟩ | ⟨hc₁, hc₂, rfl⟩ | ⟨hc₁, y', rfl, hcy⟩ <;>
      obtain ⟨-, -, hs, he⟩ := dual_stableRay_iff.mp hw <;>
      obtain ⟨-, -, hs', he'⟩ := dual_stableRay_iff.mp hw' <;>
      first
        | exact absurd hs (by decide)
        | exact absurd hs' (by decide)
        | exact Prod.ext (hb₁.trans hc₁.symm) (hb₂.trans hc₂.symm)
        | skip
    all_goals first
      | exact absurd (StableSite.address.inj he) (by decide)
      | exact absurd (StableSite.address.inj he') (by decide)
      | skip
    cases StableSite.address.inj he
    cases StableSite.address.inj he'
    obtain ⟨e₁, e₂⟩ := switchingTest_ref_leafRay ϕ hby
    obtain ⟨e₁', e₂'⟩ := switchingTest_ref_leafRay ϕ hcy
    exact Prod.ext (by omega) (e₂.trans e₂'.symm)
  have hac := hone.dependencyAcyclic_of_singleClass hNΦ hlink h
  obtain ⟨-, hr⟩ := (hone.singleClass_iff hNΦ hlink hac).mp h
  -- the star of the test's `[−s₁]`
  have hleaf : IsLeaf Γax (1, []) := ⟨.negAtom 0, ⟨.negAtom 0, rfl, rfl⟩, rfl⟩
  have hodd : ∀ x : SequentVertex, seqStar ϕ (LocatedBasis.indexed Γax 0) x =
      seqStar ϕ (LocatedBasis.indexed Γax 0) (1, []) → x.1 ≠ 0 := by
    intro x hx h0
    simp only [Γax, LocatedBasis.indexed, seqStar, h0, ↓reduceIte, Nat.one_ne_zero] at hx
    omega
  obtain ⟨k, hkdef⟩ : ∃ k, k = 2 * seqStar ϕ (LocatedBasis.indexed Γax 0) (1, []) + 1 := ⟨_, rfl⟩
  have hkref : (axiom₀.oneVehicle.disjointUnion (switchingTest Γax ϕ)).rayRef k
      (seqPos ϕ (LocatedBasis.indexed Γax 0) (1, [])) = some (leafRay (1, [])) := by
    have hk2 : ¬ k % 2 = 0 := by omega
    rw [RawConstellation.rayRef_disjointUnion]
    simp only [hk2, ↓reduceIte]
    rw [show k / 2 = seqStar ϕ (LocatedBasis.indexed Γax 0) (1, []) by omega]
    exact switchingTest_rayRef ϕ hleaf
  -- it reaches nothing: its ray `−s₁` has no partner
  have key : ∀ j, (axiom₀.oneVehicle.disjointUnion (switchingTest Γax ϕ)).LinkReach
      selectStable k j → j = k := by
    intro j hj
    induction hj with
    | refl => rfl
    | tail _ hl ih =>
      subst ih
      obtain ⟨r, s, hd⟩ := hl
      rcases ref r.rayRef_eq with ⟨h₁, -, -⟩ | ⟨h₁, -, -⟩ | ⟨-, x, hx, hxr⟩
      · omega
      · omega
      · obtain ⟨e₁, -⟩ := switchingTest_ref_leafRay ϕ hxr
        have hx0 := hodd x (by omega)
        rw [hx] at hd
        rcases ref s.rayRef_eq with ⟨-, -, hs⟩ | ⟨-, -, hs⟩ | ⟨-, y, hs, -⟩ <;> rw [hs] at hd <;>
          obtain ⟨-, -, hb, he⟩ := dual_stableRay_iff.mp hd
        · exact (hx0 (by rw [StableSite.address.inj he])).elim
        · exact absurd hb (by decide)
        · exact absurd hb (by decide)
  have h00 : ((axiom₀.oneVehicle.disjointUnion (switchingTest Γax ϕ)) 0).isSome := rfl
  have := key 0 (hr ⟨k, RawConstellation.isSome_of_rayRef hkref⟩ ⟨0, h00⟩)
  omega

/-- **So the polarised vehicle of `⊢ X₀, X₀^⊥` is not in #337's `StrictOne`**, though it is in
`StrictOneP` (`axiom₀_strictOneP`): the polarised vehicle needs the polarised tests. -/
theorem axiom₀_not_strictOne : ¬ StrictOne Γax axiom₀.oneVehicle := fun h =>
  axiom₀_unflipped_not_singleClass (fun _ => false) (h.2 _)

end TranscendentalSyntax.MLL.LocatedOneClassTestsExamples
