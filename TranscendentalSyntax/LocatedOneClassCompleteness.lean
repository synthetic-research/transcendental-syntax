import TranscendentalSyntax.DerivationConnectedness
import TranscendentalSyntax.LocatedOneClassOrientation
import TranscendentalSyntax.LocatedOneClassProperness
import TranscendentalSyntax.LocatedOneClassTests
import TranscendentalSyntax.LocatedPolarityFlip
import TranscendentalSyntax.LocatedSwitchingTests

/-!
# Completeness of the one-class semantics for typed MLL linkings

**Scope, first.** This is completeness for *typed* MLL linkings in the reconstructed one-class
semantics: `IsLinking Γ L` and `JoinsDual Γ L` are hypotheses. The semantics sees leaf sites and
polarities, not atom indices (`LocatedOneClassCompletenessExamples.mistyped_sequent`), so it does
not recover typing from interaction; index-sensitive sites or bases are a separate, open question.
It gives `⟦⊢ Γ⟧¹ ⊆ StrictOneP Γ`, not equality, and says nothing about general proof-like
constellations.

#58 (C3), PR 2 of the one-class completeness study, after #356's polarised switching tests: an
analogue of ES2022 Lemma 6.8 (rendered page 55) for #350's one-class semantics `⟦⊢ Γ⟧¹`, and with
it completeness. Each item is a reconstruction (#58's evidence label 6), counting classes, on the
library's ray-injective execution, which ES2022 Def 2.16 does not ask for, at the stable sites
(`stableLocations`, `selectStable`), in #292's linear universe `𝒰_L`, with #342's `O¹_L` (`OneAt`).
It is not ES2022 Lemma 6.8, Def 6.13 or Thm 6.14 as printed: those use `⊥¹` or `⊥^R` among all
constellations, with no universe and no basis (§6.2, pp. 56–57).

**Star fusion** (`singleClass_fuse`, `oneClass_joined`). If `X ⊎ [s₁]` is one class in `𝒰_{L₁}` and
`Y ⊎ [s₂]` one class in `𝒰_{L₂}`, with `L₁` and `L₂` apart, then `(X ⊎ Y) ⊎ [s₁ ++ s₂]` is one class
in `𝒰_{L₁ ∪ L₂}`. Linearity is #307's `universeAt_joined`, which already shows that no link crosses
and no cycle changes side. One class goes through #337's `AtMostOnePartner.singleClass_iff` (a
star, and every two stars reach each other): every star reaches the fused star on its own side
(`reach_of_singleClass`), and a link of either side is a link of the union, the positions of the
second side's rays in the fused star shifted (`linked_joined_one`, `linked_joined_two`,
`linkReach_of_linked`). #301's `MergeSetup` fuses two stars along a link and erases its rays; this
fusion has no link.

**Atomic tests** (`OneClassBasis.AtomicTests`): `[+s_w(X)] ∈ Ω i w` (`posAtomTest`) and
`[−s_w(X)] ∈ ¬Ω i w` (#307's `atomTest`), for every index and address. The one-class companion of
#307's `LocatedBasis.AtomicTestCondition`. It is a hypothesis on the basis: ES2022 p. 56 says
Lemma 6.8 fails for `⊥¹` at the base case, and here the base case is assumed. #350's `atomBasis`
has it; #354's `unitBasis` and `emptyBasis` do not (`LocatedOneClassCompletenessExamples`).

**The Lemma 6.8 analogue.**
- For one formula (`OneClassBasis.flipAt_locatedTest_mem`): #307's located switching test of `C`
  at `w`, flipped (#317's `flipAt`) at a set of sites holding the leaves `Xᵢ^⊥` of `C` and not its
  leaves `Xᵢ` (`NegLeaves`), lies in the tests `¬⟦C⟧¹_w`. By induction: a leaf `Xᵢ` is
  `[−s_w] ∈ ¬Ω`; a leaf `Xᵢ^⊥` is `[+s_w] ∈ Ω = ¬¬Ω`; a ⅋'s test is the union of its premises'
  tests (#307's `locatedTest_par_left`, `_right`), in `¬A ⊗ ¬B = ¬(A ⅋ B)` (#345's
  `pretensor_subset_tensorOneAt`, `negOneAt_parOneAt`); a ⊗'s test fuses its premises' root stars
  (#307's `locatedTest_tensor`), and star fusion with each `a ⊎ b` of the pre-tensor puts it in
  `¬(A ⊙ B) = ¬(A ⊗ B)` (the tri-orthogonal law).
- For sequents (`OneClassBasis.polarisedTest_mem_tests`): #356's `polarisedTest Γ ϕ` is a test of
  `⟦⊢ Γ⟧¹`, a member of the pre-tensor of the formulas' tests at their roots (`placedTests`). As
  `⟦⊢ Γ⟧¹` is defined as the orthogonal of that pre-tensor (#350's `placed`), the sequent level
  needs nothing more.
- So `⟦⊢ Γ⟧¹ ⊆ StrictOneP Γ` (`OneClassBasis.sequent_subset_strictOneP`), with the sites of `⊢ Γ`
  at its roots being its leaf sites (`placedSites_rootPlacement`).

**Completeness** (`OneClassBasis.correctMLL_of_mem`, `OneClassBasis.mem_iff_correctMLL`). Over a
one-class basis with `AtomicTests`, for a linking `L` of the leaves of `⊢ Γ` joining dual atoms,
membership of the polarised vehicle of `orient Γ L` in `⟦⊢ Γ⟧¹` gives `CorrectMLL`, through
#356's `correctMLL_iff_strictOneP_of_linking`. With `AxiomRealised` and `Γ ≠ []` it is an iff: the
converse (`OneClassBasis.mem_of_correctMLL`) is #329's `correctMLL_iff_mixFree_derivable`, #354's
soundness without (N) and #353's `Derivation.oneVehicle_orient`. Unlike ES2022 Thm 6.14, it needs no
provability hypothesis.

**Properness** (`OneClassBasis.proper_of_atomicTests`). Under `AtomicTests` every formula is proper
((N): `⟦C⟧¹_w` and `¬⟦C⟧¹_w` nonempty at every address): the flipped test of `C` lies in `¬⟦C⟧¹`,
and that of `C^⊥` in `¬⟦C^⊥⟧¹ = ⟦C⟧¹` (De Morgan, `OneClassBasis.interp_dual`,
`OneClassBasis.tests_dual`).

**Not claimed.**
- Equality `⟦⊢ Γ⟧¹ = StrictOneP Γ`: it fails at a lone `X`, by hand (`⟦⊢ X⟧¹ = {[+s]}` over
  `atomBasis`, while `StrictOneP [X]` also holds `∅`). Only the inclusion is proved.
- Discrimination of atoms: the semantics does not check atom indices (the calibration's
  `mistyped_sequent`), and a basis with `⟦Xᵢ⟧¹_w ∩ ⟦Xⱼ⟧¹_w = ∅` realises the axioms only if all but
  one index is empty, refuted by hand at one address (the study's §5). Typing comes from
  `JoinsDual`.
- That `AtomicTests` follows from `AxiomRealised`: by hand only, up to degenerate indices.
- ES2022 Lemma 6.8, Def 6.13 and Thm 6.14 as printed; cut; units; the reading on sets of entries;
  sites labelled by atom indices.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

/-! ## Star fusion -/

section Fusion

variable {L₁ L₂ : StableSite → Prop} {x y : RawConstellation signature}
  {l₁ l₂ : List (Term signature)}

/-- **Reachability along the same links**: if every two stars linked in `R` are linked in `R'`, a
star that reaches another in `R` reaches it in `R'`. The positions of the rays may change. -/
theorem linkReach_of_linked {σ : Signature} {R R' : RawConstellation σ}
    {S S' : Bool → Nat → Prop} (h : ∀ i j, R.Linked S i j → R'.Linked S' i j) {i j : Nat}
    (hr : R.LinkReach S i j) : R'.LinkReach S' i j := by
  induction hr with
  | refl => exact .refl
  | tail _ hl ih => exact .tail ih (h _ _ hl)

/-- **The rays of `x` with one star `l₁` are on the first side** of a join with `l₁` first. -/
theorem sideOne_of_rayRef {a : Nat × Nat} {v : Term signature}
    (h : (joined x (emptyConstellation signature) l₁).rayRef a.1 a.2 = some v) :
    SideOne l₁.length a := by
  rw [rayRef_joined] at h
  by_cases h0 : a.1 % 4 = 0
  · exact .inl h0
  · by_cases h2 : a.1 % 4 = 2
    · simp [h2, rayRef_empty] at h
    · by_cases h1 : a.1 = 1
      · simp only [h1, ↓reduceIte] at h
        exact .inr ⟨h1, (List.getElem?_eq_some_iff.mp h).1⟩
      · simp [h0, h2, h1] at h

/-- **A ray of `y` with one star `l₂` is a ray of the join with `l₁` first**, at the same star,
its position in the joining star moved by the length of `l₁`. -/
theorem exists_rayRef_joined_of_two {b : Nat × Nat} {v : Term signature}
    (h : (joined (emptyConstellation signature) y l₂).rayRef b.1 b.2 = some v) :
    ∃ t, (joined x y (l₁ ++ l₂)).rayRef b.1 t = some v := by
  rw [rayRef_joined] at h
  by_cases h0 : b.1 % 4 = 0
  · simp [h0, rayRef_empty] at h
  · by_cases h2 : b.1 % 4 = 2
    · refine ⟨b.2, ?_⟩
      rw [rayRef_joined]
      simpa [h0, h2] using h
    · by_cases h1 : b.1 = 1
      · simp only [h1, ↓reduceIte] at h
        refine ⟨l₁.length + b.2, ?_⟩
        rw [rayRef_joined, h1]
        simp only [show ¬ 1 % 4 = 0 by omega, show ¬ 1 % 4 = 2 by omega, ↓reduceIte]
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact h
      · simp [h0, h2, h1] at h

/-- **A link of the first side is a link of the join.** -/
theorem linked_joined_one {i j : Nat}
    (h : (joined x (emptyConstellation signature) l₁).Linked selectStable i j) :
    (joined x y (l₁ ++ l₂)).Linked selectStable i j := by
  obtain ⟨r, s, hd⟩ := h
  have hr : (joined x (emptyConstellation signature) l₁).rayRef (i, r.index.val).1
      (i, r.index.val).2 = some r.value := r.rayRef_eq
  have hs : (joined x (emptyConstellation signature) l₁).rayRef (j, s.index.val).1
      (j, s.index.val).2 = some s.value := s.rayRef_eq
  rw [← rayRef_joined_one (y := y) (l₂ := l₂) (sideOne_of_rayRef hr)] at hr
  rw [← rayRef_joined_one (y := y) (l₂ := l₂) (sideOne_of_rayRef hs)] at hs
  exact RawConstellation.linked_of_rayRef (a := (i, r.index.val)) (b := (j, s.index.val)) hr hs hd

/-- **A link of the second side is a link of the join.** -/
theorem linked_joined_two {i j : Nat}
    (h : (joined (emptyConstellation signature) y l₂).Linked selectStable i j) :
    (joined x y (l₁ ++ l₂)).Linked selectStable i j := by
  obtain ⟨r, s, hd⟩ := h
  obtain ⟨t, ht⟩ := exists_rayRef_joined_of_two (x := x) (l₁ := l₁) (b := (i, r.index.val))
    r.rayRef_eq
  obtain ⟨t', ht'⟩ := exists_rayRef_joined_of_two (x := x) (l₁ := l₁) (b := (j, s.index.val))
    s.rayRef_eq
  exact RawConstellation.linked_of_rayRef (a := (i, t)) (b := (j, t')) ht ht' hd

/-- **One class in `𝒰_L`: a star, and every star reaches every other.** -/
theorem reach_of_singleClass {L : StableSite → Prop} {Φ : RawConstellation signature}
    (hu : stableLocations.UniverseAt selectStable linearBase L Φ)
    (h : Φ.SingleClass selectStable) :
    ∀ o o' : Φ.Occurrence, Φ.LinkReach selectStable o.val o'.val := by
  obtain ⟨⟨N, hN⟩, hone, -⟩ := hu.1
  exact ((hone.singleClass_iff hN (Locations.LocatedAt.renamingLinked hu.2)
    (Locations.LinearAt.dependencyAcyclic hu)).mp h).2

/-- **Conversely, in `𝒰_L`, a star that every star reaches gives one class.** -/
theorem singleClass_of_reach {L : StableSite → Prop} {Φ : RawConstellation signature}
    (hu : stableLocations.UniverseAt selectStable linearBase L Φ) {c : Nat} (hc : (Φ c).isSome)
    (h : ∀ o : Φ.Occurrence, Φ.LinkReach selectStable o.val c) :
    Φ.SingleClass selectStable := by
  obtain ⟨⟨N, hN⟩, hone, -⟩ := hu.1
  exact (hone.singleClass_iff hN (Locations.LocatedAt.renamingLinked hu.2)
    (Locations.LinearAt.dependencyAcyclic hu)).mpr
    ⟨⟨⟨c, hc⟩⟩, fun o o' => (h o).trans (h o').symm⟩

/-- **Star fusion, on joins**: if `x` with the one star `l₁` is one class in `𝒰_{L₁}`, and `y`
with the one star `l₂` is one class in `𝒰_{L₂}`, at apart sites, then `x` and `y` with the one
star `l₁ ++ l₂` are one class in `𝒰_{L₁ ∪ L₂}`. Linearity is #307's `universeAt_joined`; every
star reaches the joining star on its own side, and a link of either side is a link of the join. -/
theorem oneClass_joined (hL : Apart L₁ L₂)
    (h₁ : stableLocations.UniverseAt selectStable linearBase L₁
      (joined x (emptyConstellation signature) l₁))
    (h₁' : (joined x (emptyConstellation signature) l₁).SingleClass selectStable)
    (h₂ : stableLocations.UniverseAt selectStable linearBase L₂
      (joined (emptyConstellation signature) y l₂))
    (h₂' : (joined (emptyConstellation signature) y l₂).SingleClass selectStable) :
    stableLocations.UniverseAt selectStable linearBase (sitesUnion L₁ L₂)
        (joined x y (l₁ ++ l₂)) ∧
      (joined x y (l₁ ++ l₂)).SingleClass selectStable := by
  have hu := universeAt_joined hL h₁ h₂
  have hr₁ := reach_of_singleClass h₁ h₁'
  have hr₂ := reach_of_singleClass h₂ h₂'
  have one : ∀ (z : RawConstellation signature) (l : List (Term signature)),
      ((joined z z l) 1).isSome := fun z l => by
    rw [joined_apply]
    simp
  refine ⟨hu, singleClass_of_reach hu (one x _) fun o => ?_⟩
  obtain ⟨n, hn⟩ := o
  have e := joined_apply x y (l₁ ++ l₂) n
  by_cases h0 : n % 4 = 0
  · have hn₁ : ((joined x (emptyConstellation signature) l₁) n).isSome := by
      rw [joined_apply]
      rw [e] at hn
      simpa [h0] using hn
    exact linkReach_of_linked (fun _ _ => linked_joined_one)
      (hr₁ ⟨n, hn₁⟩ ⟨1, by rw [joined_apply]; simp⟩)
  · by_cases h2 : n % 4 = 2
    · have hn₂ : ((joined (emptyConstellation signature) y l₂) n).isSome := by
        rw [joined_apply]
        rw [e] at hn
        simpa [h0, h2] using hn
      exact linkReach_of_linked (fun _ _ => linked_joined_two)
        (hr₂ ⟨n, hn₂⟩ ⟨1, by rw [joined_apply]; simp⟩)
    · by_cases h1 : n = 1
      · subst h1
        exact .refl
      · rw [e] at hn
        simp [h0, h2, h1] at hn

/-- **Star fusion**: if `X ⊎ [s₁]` is one class in `𝒰_{L₁}` and `Y ⊎ [s₂]` is one class in
`𝒰_{L₂}`, with `L₁` and `L₂` apart, then `(X ⊎ Y) ⊎ [s₁ ++ s₂]` is one class in `𝒰_{L₁ ∪ L₂}`,
for stars given by their lists of rays (`listStar`). Rays and partners are kept, and no link
crosses between the sides: identifying one vertex of each of two trees gives a tree. -/
theorem singleClass_fuse (hL : Apart L₁ L₂) {X Y : RawConstellation signature}
    {s₁ s₂ : List (Term signature)}
    (h₁ : OneAt L₁ X (RawConstellation.ofList [listStar s₁]))
    (h₂ : OneAt L₂ Y (RawConstellation.ofList [listStar s₂])) :
    OneAt (sitesUnion L₁ L₂) (X.disjointUnion Y)
      (RawConstellation.ofList [listStar (s₁ ++ s₂)]) := by
  have e₁ : (X.disjointUnion (RawConstellation.ofList [listStar s₁])).PresentationEquiv
      (joined X (emptyConstellation signature) s₁) :=
    (RawConstellation.disjointUnion_empty_right X).symm.disjointUnion (.refl _)
  have e₂ : (Y.disjointUnion (RawConstellation.ofList [listStar s₂])).PresentationEquiv
      (joined (emptyConstellation signature) Y s₂) :=
    (RawConstellation.disjointUnion_empty_left Y).symm.disjointUnion (.refl _)
  exact oneClass_joined hL (linearAt_of_presentationEquiv e₁ h₁.1)
    (RawConstellation.SingleClass.of_presentationEquiv e₁ h₁.2)
    (linearAt_of_presentationEquiv e₂ h₂.1)
    (RawConstellation.SingleClass.of_presentationEquiv e₂ h₂.2)

end Fusion

/-! ## Atomic tests -/

/-- **The positive atomic star** `[+s_w(X)]`, at the address site of `w`: the companion of #307's
`atomTest`, which is `[−s_w(X)]`. -/
def posAtomTest (w : SequentVertex) : RawConstellation signature :=
  RawConstellation.ofList [unaryStar (stableRay true (.address w))]

/-- **The `O¹`-negation does not see the presentation of its members.** -/
theorem negOneAt_congr {L : StableSite → Prop} {A : PreBehaviour signature}
    {T T' : RawConstellation signature} (e : T.PresentationEquiv T') (h : negOneAt L A T) :
    negOneAt L A T' :=
  ⟨linearAt_of_presentationEquiv e h.1, fun t ht =>
    oneAt_of_equiv ((RawConstellation.PresentationEquiv.refl t).disjointUnion e) (h.2 t ht)⟩

namespace OneClassBasis

/-- **The atomic tests of a one-class basis**: at every address `w` and for every index `i`, the
positive star `[+s_w(X)]` lies in `Ω i w`, and the negative star `[−s_w(X)]` in its `O¹`-negation.
The one-class companion of #307's `LocatedBasis.AtomicTestCondition`, with the sign of the member
reversed: `O¹` links `+` to `−` only. -/
def AtomicTests (Ω : OneClassBasis) : Prop :=
  ∀ i w, Ω.behaviour i w (posAtomTest w) ∧
    negOneAt (addressSite w) (Ω.behaviour i w) (atomTest w)

end OneClassBasis

/-! ## The polarised test of a formula lies in its tests -/

/-- **The flip of a one-star constellation flips its rays.** -/
theorem flipAt_listStar (M : StableSite → Prop) (l : List (Term signature)) :
    flipAt M (RawConstellation.ofList [listStar l]) =
      RawConstellation.ofList [listStar (l.map (flipRay M))] := by
  rw [flipAt, RawConstellation.mapRays_ofList, List.map_singleton]
  congr 2
  have key : ∀ (m : Nat) (hm : l.length = m) (g : Fin m → Term signature),
      (∀ i : Fin l.length, flipRay M l[i] = g ⟨i, hm ▸ i.2⟩) →
        (⟨l.length, fun i => flipRay M l[i]⟩ : RawStar signature) = ⟨m, g⟩ := by
    intro m hm g hg
    subst hm
    congr 1
    funext i
    exact hg i
  exact key _ (by simp) _ fun i => by simp

/-- **The flip set `M` is negative exactly at the negated atoms of `C` at `w`**: `M` holds at the
address of each leaf `Xᵢ^⊥` of `C` at `w`, and fails at each leaf `Xᵢ`. -/
def NegLeaves (M : StableSite → Prop) : Formula → SequentVertex → Prop
  | .atom _, w => ¬ M (.address w)
  | .negAtom _, w => M (.address w)
  | .tensor a b, w => NegLeaves M a (child w .left) ∧ NegLeaves M b (child w .right)
  | .par a b, w => NegLeaves M a (child w .left) ∧ NegLeaves M b (child w .right)

/-- **`NegLeaves` from the leaves' routes.** -/
theorem negLeaves_of {M : StableSite → Prop} :
    ∀ (C : Formula) (w : SequentVertex),
      (∀ π i, C.at? π = some (.atom i) → ¬ M (.address (w.1, w.2 ++ π))) →
      (∀ π i, C.at? π = some (.negAtom i) → M (.address (w.1, w.2 ++ π))) → NegLeaves M C w
  | .atom i, w, hp, _ => by
      show ¬ M (.address w)
      simpa using hp [] i rfl
  | .negAtom i, w, _, hn => by
      show M (.address w)
      simpa using hn [] i rfl
  | .tensor a b, w, hp, hn =>
      ⟨negLeaves_of a _ (fun π i h => by simpa [child] using hp (.left :: π) i h)
          (fun π i h => by simpa [child] using hn (.left :: π) i h),
        negLeaves_of b _ (fun π i h => by simpa [child] using hp (.right :: π) i h)
          (fun π i h => by simpa [child] using hn (.right :: π) i h)⟩
  | .par a b, w, hp, hn =>
      ⟨negLeaves_of a _ (fun π i h => by simpa [child] using hp (.left :: π) i h)
          (fun π i h => by simpa [child] using hn (.left :: π) i h),
        negLeaves_of b _ (fun π i h => by simpa [child] using hp (.right :: π) i h)
          (fun π i h => by simpa [child] using hn (.right :: π) i h)⟩

/-- **The negated-atom leaves of `C` at `w`**, as sites. -/
def negSitesOf (C : Formula) (w : SequentVertex) : StableSite → Prop :=
  fun ℓ => ∃ π i, C.at? π = some (.negAtom i) ∧ ℓ = .address (w.1, w.2 ++ π)

theorem negLeaves_negSitesOf (C : Formula) (w : SequentVertex) :
    NegLeaves (negSitesOf C w) C w :=
  negLeaves_of C w (fun π i h ⟨π', j, h', e⟩ => by
      have e' : π = π' := List.append_cancel_left (congrArg Prod.snd (StableSite.address.inj e))
      subst e'
      rw [h] at h'
      cases h')
    (fun π i h => ⟨π, i, h, rfl⟩)

namespace OneClassBasis

variable {Ω : OneClassBasis}

/-- **A one-class analogue of ES2022 Lemma 6.8 for one formula**: under `AtomicTests`, the located
switching test of `C` at `w` (#307's `locatedTest`), flipped at the negated atoms of `C`
(`NegLeaves`), lies in the tests `¬⟦C⟧¹_w`. By induction on `C`:
- a leaf `Xᵢ` is `[−s_w(X)] ∈ ¬Ω i w`, and a leaf `Xᵢ^⊥` is `[+s_w(X)] ∈ Ω i w = ¬¬Ω i w`;
- a ⅋'s test is the union of its premises' tests, in `¬A ⊗ ¬B = ¬(A ⅋ B)`;
- a ⊗'s test fuses its premises' root stars, and passes every `a ⊎ b` of the pre-tensor by star
  fusion (`singleClass_fuse`), so it lies in `¬(A ⊙ B) = ¬(A ⊗ B)` (the tri-orthogonal law). -/
theorem flipAt_locatedTest_mem (hA : Ω.AtomicTests) (ϕ : Switching) {M : StableSite → Prop} :
    ∀ (C : Formula) (w : SequentVertex), NegLeaves M C w →
      Ω.tests C w (flipAt M (locatedTest ϕ C w))
  | .atom i, w, h => by
      have e : flipAt M (locatedTest ϕ (.atom i) w) = locatedTest ϕ (.atom i) w := by
        show flipAt M ((RawConstellation.ofList [listStar [leafRay w]]).disjointUnion
          (emptyConstellation signature)) = _
        rw [flipAt_disjointUnion, flipAt_listStar, flipAt_empty, List.map_singleton,
          flipRay_stableRay_of_not_mem h]
        rfl
      rw [e]
      exact negOneAt_congr (locatedTest_leaf ϕ (A := .atom i) w rfl rfl).symm (hA i w).2
  | .negAtom i, w, h => by
      have e : flipAt M (locatedTest ϕ (.negAtom i) w) =
          (RawConstellation.ofList [listStar [stableRay true (.address w)]]).disjointUnion
            (emptyConstellation signature) := by
        show flipAt M ((RawConstellation.ofList [listStar [leafRay w]]).disjointUnion
          (emptyConstellation signature)) = _
        rw [flipAt_disjointUnion, flipAt_listStar, flipAt_empty, List.map_singleton,
          flipRay_stableRay_of_mem h]
        rfl
      have e' : ((RawConstellation.ofList [listStar [stableRay true (.address w)]]).disjointUnion
          (emptyConstellation signature)).PresentationEquiv (posAtomTest w) := by
        unfold posAtomTest
        rw [listStar_singleton]
        exact RawConstellation.disjointUnion_empty_right _
      have hm : negOneAt (addressSite w) (negOneAt (addressSite w) (Ω.behaviour i w))
          (posAtomTest w) := by
        rw [negOneAt_negOneAt (Ω.isBehaviour i w)]
        exact (hA i w).1
      rw [e]
      exact negOneAt_congr e'.symm hm
  | .tensor a b, w, ⟨ha, hb⟩ => by
      have iha := flipAt_locatedTest_mem hA ϕ a _ ha
      have ihb := flipAt_locatedTest_mem hA ϕ b _ hb
      have hap := formulaSites_apart a b w
      let La := formulaSites a (child w .left)
      let Lb := formulaSites b (child w .right)
      let ra := (testRoot ϕ a (child w .left)).map (flipRay M)
      let rb := (testRoot ϕ b (child w .right)).map (flipRay M)
      let Ra := flipAt M (testRest ϕ a (child w .left))
      let Rb := flipAt M (testRest ϕ b (child w .right))
      have eA : flipAt M (locatedTest ϕ a (child w .left)) =
          (RawConstellation.ofList [listStar ra]).disjointUnion Ra := by
        rw [locatedTest, flipAt_disjointUnion, flipAt_listStar]
      have eB : flipAt M (locatedTest ϕ b (child w .right)) =
          (RawConstellation.ofList [listStar rb]).disjointUnion Rb := by
        rw [locatedTest, flipAt_disjointUnion, flipAt_listStar]
      have eT : flipAt M (locatedTest ϕ (.tensor a b) w) =
          (RawConstellation.ofList [listStar (ra ++ rb)]).disjointUnion (Ra.disjointUnion Rb) := by
        rw [locatedTest_tensor, flipAt_disjointUnion, flipAt_disjointUnion, flipAt_listStar,
          List.map_append]
      rw [eA] at iha
      rw [eB] at ihb
      show negOneAt (sitesUnion La Lb) (tensorOneAt La Lb (Ω.interp a (child w .left))
        (Ω.interp b (child w .right))) _
      unfold negOneAt tensorOneAt PreBehaviour.tensorIn
      rw [PreBehaviour.triorthogonalIn (fun _ _ => oneAt_symm)
        (Locations.pretensor_universeAt baseUniverse_linearBase hap (fun _ => Or.inl)
          (fun _ => Or.inr) (Ω.interp_subset a _) (Ω.interp_subset b _)), eT]
      -- the union with the joining star last
      have eJ : ((Ra.disjointUnion Rb).disjointUnion
          (RawConstellation.ofList [listStar (ra ++ rb)])).PresentationEquiv
          ((RawConstellation.ofList [listStar (ra ++ rb)]).disjointUnion (Ra.disjointUnion Rb)) :=
        RawConstellation.disjointUnion_comm _ _
      -- each side with its own star last
      have side : ∀ (R : RawConstellation signature) (l : List (Term signature))
          (z : RawConstellation signature),
          (z.disjointUnion
            ((RawConstellation.ofList [listStar l]).disjointUnion R)).PresentationEquiv
            ((z.disjointUnion R).disjointUnion (RawConstellation.ofList [listStar l])) :=
        fun R l z => ((RawConstellation.PresentationEquiv.refl z).disjointUnion
          (RawConstellation.disjointUnion_comm _ R)).trans
          (RawConstellation.disjointUnion_assoc z R _).symm
      have hu₁ : stableLocations.UniverseAt selectStable linearBase La
          (joined Ra (emptyConstellation signature) ra) :=
        linearAt_of_presentationEquiv ((RawConstellation.disjointUnion_comm _ Ra).trans
          ((RawConstellation.disjointUnion_empty_right Ra).symm.disjointUnion (.refl _))) iha.1
      have hu₂ : stableLocations.UniverseAt selectStable linearBase Lb
          (joined (emptyConstellation signature) Rb rb) :=
        linearAt_of_presentationEquiv ((RawConstellation.disjointUnion_comm _ Rb).trans
          ((RawConstellation.disjointUnion_empty_left Rb).symm.disjointUnion (.refl _))) ihb.1
      refine ⟨linearAt_of_presentationEquiv eJ (universeAt_joined hap hu₁ hu₂), ?_⟩
      rintro _ ⟨a', b', ha', hb', rfl⟩
      have h₁ : OneAt La (a'.disjointUnion Ra) (RawConstellation.ofList [listStar ra]) :=
        oneAt_of_equiv (side Ra ra a') (iha.2 a' ha')
      have h₂ : OneAt Lb (b'.disjointUnion Rb) (RawConstellation.ofList [listStar rb]) :=
        oneAt_of_equiv (side Rb rb b') (ihb.2 b' hb')
      have hf := singleClass_fuse hap h₁ h₂
      let S := RawConstellation.ofList [listStar (ra ++ rb)]
      have e : (((a'.disjointUnion Ra).disjointUnion (b'.disjointUnion Rb)).disjointUnion
          S).PresentationEquiv ((a'.disjointUnion b').disjointUnion
            (S.disjointUnion (Ra.disjointUnion Rb))) :=
        (((ProofStructure.medial a' Ra b' Rb).disjointUnion
          (RawConstellation.PresentationEquiv.refl S)).trans
          (RawConstellation.disjointUnion_assoc _ _ S)).trans
          ((RawConstellation.PresentationEquiv.refl _).disjointUnion
            (RawConstellation.disjointUnion_comm _ S))
      exact oneAt_of_equiv e hf
  | .par a b, w, ⟨ha, hb⟩ => by
      have iha := flipAt_locatedTest_mem hA ϕ a _ ha
      have ihb := flipAt_locatedTest_mem hA ϕ b _ hb
      have hap := formulaSites_apart a b w
      show negOneAt (sitesUnion _ _) (parOneAt _ _ (Ω.interp a (child w .left))
        (Ω.interp b (child w .right))) _
      rw [negOneAt_parOneAt]
      have hmem := pretensor_subset_tensorOneAt hap (fun _ h => h.1) (fun _ h => h.1) _
        ⟨_, _, iha, ihb, rfl⟩
      cases hϕ : ϕ w with
      | false =>
          have eA : flipAt M (locatedTest ϕ a (child w .left)) =
              (flipAt M
                (RawConstellation.ofList [listStar (testRoot ϕ a (child w .left))])).disjointUnion
                (flipAt M (testRest ϕ a (child w .left))) := by
            rw [locatedTest, flipAt_disjointUnion]
          rw [eA] at hmem
          rw [locatedTest_par_left a b hϕ, flipAt_disjointUnion, flipAt_disjointUnion]
          exact negOneAt_congr (RawConstellation.disjointUnion_assoc _ _ _) hmem
      | true =>
          have eB : flipAt M (locatedTest ϕ b (child w .right)) =
              (flipAt M
                (RawConstellation.ofList [listStar (testRoot ϕ b (child w .right))])).disjointUnion
                (flipAt M (testRest ϕ b (child w .right))) := by
            rw [locatedTest, flipAt_disjointUnion]
          rw [eB] at hmem
          rw [locatedTest_par_right a b hϕ, flipAt_disjointUnion, flipAt_disjointUnion]
          refine negOneAt_congr ?_ hmem
          exact ((RawConstellation.disjointUnion_assoc _ _ _).symm.trans
            ((RawConstellation.disjointUnion_comm _ _).disjointUnion
              (RawConstellation.PresentationEquiv.refl _))).trans
            (RawConstellation.disjointUnion_assoc _ _ _)

end OneClassBasis

/-! ## De Morgan, and properness -/

theorem formulaSites_dual : ∀ (C : Formula) (w : SequentVertex),
    formulaSites C.dual w = formulaSites C w
  | .atom _, _ => rfl
  | .negAtom _, _ => rfl
  | .tensor a b, w => by
      show sitesUnion _ _ = sitesUnion _ _
      rw [formulaSites_dual a, formulaSites_dual b]
  | .par a b, w => by
      show sitesUnion _ _ = sitesUnion _ _
      rw [formulaSites_dual a, formulaSites_dual b]

namespace OneClassBasis

variable {Ω : OneClassBasis}

/-- **De Morgan for the interpretation**: `⟦C^⊥⟧¹_w = ¬⟦C⟧¹_w`, from #345's `negOneAt_tensorOneAt`,
`negOneAt_parOneAt` and `negOneAt_negOneAt`. -/
theorem interp_dual : ∀ (C : Formula) (w : SequentVertex), Ω.interp C.dual w = Ω.tests C w
  | .atom _, _ => rfl
  | .negAtom i, w => (negOneAt_negOneAt (Ω.isBehaviour i w)).symm
  | .tensor a b, w => by
      show parOneAt (formulaSites a.dual _) (formulaSites b.dual _) (Ω.interp a.dual _)
        (Ω.interp b.dual _) = negOneAt (sitesUnion _ _) (tensorOneAt _ _ _ _)
      rw [interp_dual a, interp_dual b, formulaSites_dual, formulaSites_dual,
        negOneAt_tensorOneAt (Ω.isOneBehaviourAt_interp a _) (Ω.isOneBehaviourAt_interp b _)]
  | .par a b, w => by
      show tensorOneAt (formulaSites a.dual _) (formulaSites b.dual _) (Ω.interp a.dual _)
        (Ω.interp b.dual _) = negOneAt (sitesUnion _ _) (parOneAt _ _ _ _)
      rw [interp_dual a, interp_dual b, formulaSites_dual, formulaSites_dual, negOneAt_parOneAt]

/-- **And for the tests**: `¬⟦C^⊥⟧¹_w = ⟦C⟧¹_w`. -/
theorem tests_dual (C : Formula) (w : SequentVertex) : Ω.tests C.dual w = Ω.interp C w := by
  show negOneAt _ _ = _
  rw [interp_dual, formulaSites_dual]
  exact negOneAt_negOneAt (Ω.isOneBehaviourAt_interp C w)

/-- **Every formula is proper under `AtomicTests`**: at every address, the flipped switching test
of `C` lies in `¬⟦C⟧¹`, and that of `C^⊥` in `¬⟦C^⊥⟧¹ = ⟦C⟧¹` (`tests_dual`). So (N) holds for every
formula, over every basis with `AtomicTests`; #354's `unitBasis` shows that it does not pass from
atoms to ⅋ without them. -/
theorem proper_of_atomicTests (hA : Ω.AtomicTests) (C : Formula) : Ω.Proper C := fun w =>
  ⟨⟨_, tests_dual (Ω := Ω) C w ▸ flipAt_locatedTest_mem hA (fun _ => false) C.dual w
      (negLeaves_negSitesOf _ _)⟩,
    ⟨_, flipAt_locatedTest_mem hA (fun _ => false) C w (negLeaves_negSitesOf _ _)⟩⟩

end OneClassBasis

/-! ## The sequent: sites and tests -/

/-- **The leaf sites of a formula at an address** are the addresses of its atomic subformulas. -/
theorem formulaSites_iff : ∀ (C : Formula) (w : SequentVertex) (ℓ : StableSite),
    formulaSites C w ℓ ↔
      ∃ π D, C.at? π = some D ∧ D.IsAtomic = true ∧ ℓ = .address (w.1, w.2 ++ π)
  | .atom i, w, ℓ => ⟨fun (h : ℓ = _) => ⟨[], .atom i, rfl, rfl, by simpa using h⟩,
      fun ⟨π, D, h, hD, e⟩ => by
        cases π with
        | nil => show ℓ = _; simpa using e
        | cons _ _ => cases h⟩
  | .negAtom i, w, ℓ => ⟨fun (h : ℓ = _) => ⟨[], .negAtom i, rfl, rfl, by simpa using h⟩,
      fun ⟨π, D, h, hD, e⟩ => by
        cases π with
        | nil => show ℓ = _; simpa using e
        | cons _ _ => cases h⟩
  | .tensor a b, w, ℓ => by
      show (formulaSites a _ ℓ ∨ formulaSites b _ ℓ) ↔ _
      rw [formulaSites_iff a, formulaSites_iff b]
      constructor
      · rintro (⟨π, D, h, hD, e⟩ | ⟨π, D, h, hD, e⟩)
        · exact ⟨.left :: π, D, h, hD, by simpa [child] using e⟩
        · exact ⟨.right :: π, D, h, hD, by simpa [child] using e⟩
      · rintro ⟨π, D, h, hD, e⟩
        match π, h with
        | [], h => cases Option.some.inj h; cases hD
        | .left :: π, h => exact .inl ⟨π, D, h, hD, by simpa [child] using e⟩
        | .right :: π, h => exact .inr ⟨π, D, h, hD, by simpa [child] using e⟩
  | .par a b, w, ℓ => by
      show (formulaSites a _ ℓ ∨ formulaSites b _ ℓ) ↔ _
      rw [formulaSites_iff a, formulaSites_iff b]
      constructor
      · rintro (⟨π, D, h, hD, e⟩ | ⟨π, D, h, hD, e⟩)
        · exact ⟨.left :: π, D, h, hD, by simpa [child] using e⟩
        · exact ⟨.right :: π, D, h, hD, by simpa [child] using e⟩
      · rintro ⟨π, D, h, hD, e⟩
        match π, h with
        | [], h => cases Option.some.inj h; cases hD
        | .left :: π, h => exact .inl ⟨π, D, h, hD, by simpa [child] using e⟩
        | .right :: π, h => exact .inr ⟨π, D, h, hD, by simpa [child] using e⟩

/-- **The sites of `⊢ Γ` at its roots are its leaf sites** (#337's `leafSites`). -/
theorem placedSites_rootPlacement (Γ : List Formula) :
    placedSites (rootPlacement Γ 0) = leafSites Γ := by
  funext ℓ
  refine propext ⟨fun ⟨c, hc, h⟩ => ?_, fun ⟨x, ⟨D, ⟨B, hB, hat⟩, hD⟩, e⟩ => ?_⟩
  · obtain ⟨j, e, hj⟩ := mem_rootPlacement Γ 0 hc
    obtain ⟨π, D, hπ, hD, rfl⟩ := (formulaSites_iff _ _ _).mp h
    rw [e]
    exact ⟨(j, π), ⟨D, ⟨c.1, by simpa using hj, hπ⟩, hD⟩, by simp⟩
  · refine ⟨_, mem_rootPlacement_of 0 x.1 hB, (formulaSites_iff _ _ _).mpr ⟨x.2, D, hat, hD, ?_⟩⟩
    rw [e]
    simp

/-- **`NegLeaves` at the roots of `⊢ Γ`**, for a set of sites that holds at the leaves `Xᵢ^⊥` of
`Γ` and fails at its leaves `Xᵢ`. -/
theorem negLeaves_rootPlacement {Γ : List Formula} {M : StableSite → Prop}
    (hp : ∀ x i, IsVertex Γ x (.atom i) → ¬ M (.address x))
    (hn : ∀ x i, IsVertex Γ x (.negAtom i) → M (.address x)) :
    ∀ c ∈ rootPlacement Γ 0, NegLeaves M c.1 c.2 := fun c hc => by
  obtain ⟨j, e, hj⟩ := mem_rootPlacement Γ 0 hc
  rw [e]
  exact negLeaves_of c.1 _ (fun π i h => hp _ i ⟨c.1, by simpa using hj, by simpa using h⟩)
    (fun π i h => hn _ i ⟨c.1, by simpa using hj, by simpa using h⟩)

namespace OneClassBasis

variable {Ω : OneClassBasis}

/-- **The flipped switching test of the conclusions is a test of their placement**: the pre-tensor
of the flipped tests of the formulas, ending with `∅`, exactly. -/
theorem flipAt_conclusionsTest_mem (hA : Ω.AtomicTests) (ϕ : Switching) {M : StableSite → Prop} :
    ∀ (Γ : List Formula) (k : Nat), (∀ c ∈ rootPlacement Γ k, NegLeaves M c.1 c.2) →
      Ω.placedTests (rootPlacement Γ k) (flipAt M (conclusionsTest ϕ (LocatedBasis.indexed Γ k)))
  | [], _, _ => rfl
  | C :: Γ, k, h => ⟨_, _, flipAt_locatedTest_mem hA ϕ C (k, []) (h _ List.mem_cons_self),
      flipAt_conclusionsTest_mem hA ϕ Γ (k + 1) (fun c hc => h c (List.mem_cons_of_mem _ hc)),
      flipAt_disjointUnion _ _⟩

end OneClassBasis

/-! ## The Lemma 6.8 analogue for sequents, and completeness -/

/-- **`negLeafSites Γ` fails at the leaves `Xᵢ` of `Γ` and holds at its leaves `Xᵢ^⊥`.** -/
theorem negLeaves_negLeafSites (Γ : List Formula) :
    ∀ c ∈ rootPlacement Γ 0, NegLeaves (negLeafSites Γ) c.1 c.2 :=
  negLeaves_rootPlacement (fun x i h ⟨x', j, h', e⟩ => by
      cases StableSite.address.inj e
      cases isVertex_functional h h')
    (fun x i h => ⟨x, i, h, rfl⟩)

namespace OneClassBasis

variable {Ω : OneClassBasis}

/-- **A one-class analogue of ES2022 Lemma 6.8**: under `AtomicTests`, every polarised switching
test of `⊢ Γ` (#356's `polarisedTest`) is a test of `⟦⊢ Γ⟧¹`, as a member of the pre-tensor of the
formulas' tests at their roots (`placedTests`). -/
theorem polarisedTest_mem_tests (hA : Ω.AtomicTests) (Γ : List Formula) (ϕ : Switching) :
    Ω.placedTests (rootPlacement Γ 0) (polarisedTest Γ ϕ) :=
  flipAt_conclusionsTest_mem hA ϕ Γ 0 (negLeaves_negLeafSites Γ)

/-- **`⟦⊢ Γ⟧¹ ⊆ StrictOneP Γ`** under `AtomicTests`: a member of `⟦⊢ Γ⟧¹` lies in `𝒰` at the
leaf sites (`placedSites_rootPlacement`) and meets every polarised switching test in one class
(`polarisedTest_mem_tests`). Only the inclusion: equality fails at a lone `X` (see the module
docstring). -/
theorem sequent_subset_strictOneP (hA : Ω.AtomicTests) {Γ : List Formula}
    {V : RawConstellation signature} (hV : Ω.sequent Γ V) : StrictOneP Γ V := by
  have hs := placedSites_rootPlacement Γ
  refine ⟨?_, fun ϕ => ?_⟩
  · have h := hV.1
    rw [hs] at h
    exact h
  · exact (oneAt_symm (hV.2 _ (polarisedTest_mem_tests hA Γ ϕ))).2

/-- **Completeness**: under `AtomicTests`, if the polarised vehicle of the oriented linking `L`
lies in `⟦⊢ Γ⟧¹`, its structure is `CorrectMLL`, for a linking of the leaves of `⊢ Γ` joining dual
atoms (`sequent_subset_strictOneP`, then #356's `correctMLL_iff_strictOneP_of_linking`). No
provability hypothesis, and no `AxiomRealised`. -/
theorem correctMLL_of_mem (hA : Ω.AtomicTests) {Γ : List Formula} {L : Links}
    (hL : IsLinking Γ L) (hd : JoinsDual Γ L)
    (hV : Ω.sequent Γ (oneLinkingVehicle (orient Γ L))) :
    (structureOf Γ L).CorrectMLL = true :=
  (correctMLL_iff_strictOneP_of_linking hL hd).mpr (sequent_subset_strictOneP hA hV)

/-- **Soundness at the oriented vehicle, without (N)**: over a basis realising the axioms, a
`CorrectMLL` linking has its polarised vehicle in `⟦⊢ Γ⟧¹`. #329's
`correctMLL_iff_mixFree_derivable` gives a MIX-free derivation with the linking up to
`LinkEquiv`, #354's soundness, `vehicle_mem` since #355, puts its vehicle in `⟦⊢ Γ⟧¹`, and #353's
`Derivation.oneVehicle_orient` moves it to `orient Γ L`. -/
theorem mem_of_correctMLL (hax : Ω.AxiomRealised) {Γ : List Formula} {L : Links} (hne : Γ ≠ [])
    (hL : IsLinking Γ L) (hd : JoinsDual Γ L) (h : (structureOf Γ L).CorrectMLL = true) :
    Ω.sequent Γ (oneLinkingVehicle (orient Γ L)) := by
  obtain ⟨d, hm, hdL⟩ := (correctMLL_iff_mixFree_derivable hne hL hd).mp h
  obtain ⟨e⟩ := d.oneVehicle_orient hdL
  exact Ω.placed_of_equiv e (Ω.vehicle_mem hax d hm)

/-- **The one-class semantics is complete and sound for MLL linkings**: for a nonempty sequent
`⊢ Γ`, a linking `L` of its leaves joining dual atoms, and a one-class basis with `AxiomRealised`
and `AtomicTests`, the polarised vehicle of `orient Γ L` lies in `⟦⊢ Γ⟧¹` exactly when the
structure is `CorrectMLL`. Unlike ES2022 Thm 6.14, there is no provability hypothesis. -/
theorem mem_iff_correctMLL (hax : Ω.AxiomRealised) (hA : Ω.AtomicTests) {Γ : List Formula}
    {L : Links} (hne : Γ ≠ []) (hL : IsLinking Γ L) (hd : JoinsDual Γ L) :
    Ω.sequent Γ (oneLinkingVehicle (orient Γ L)) ↔ (structureOf Γ L).CorrectMLL = true :=
  ⟨correctMLL_of_mem hA hL hd, mem_of_correctMLL hax hne hL hd⟩

end OneClassBasis

end TranscendentalSyntax.MLL
