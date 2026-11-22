import Calibration.LocatedOneClassConnectivesExamples
import Calibration.LocatedStrictMLLExamples
import TranscendentalSyntax.LocatedOneClassProperness
import TranscendentalSyntax.LocatedOneClassSoundness

/-!
# One-class soundness on the atom basis: `tensorAxioms` accepted, MIX rejected

A calibration of `LocatedOneClassSoundness` (#58, C3, candidate (b) of the MLL-laws study), a
located MLL semantics `⟦⊢ Γ⟧¹` for the relative one-class orthogonality `O¹_L`, which is not a pole
(#334). Everything here is a reconstruction (#58's evidence label 6), counting classes, on the
library's ray-injective execution, which ES2022 Def 2.16 does not ask for, at the stable sites, in
#292's linear base: an analogue of ES2022 Thm 6.12's soundness for MLL, up to presentation, not the
printed Def 6.13 or Thms 6.12 and 6.14. No cut, no units and no flip.

- **The atom basis** (`atomBasis`): `⟦Xᵢ⟧¹_w = {[+s_w(X)]}^⊥⊥` at `w`'s address site, #345's
  `atom`. (N) holds for atoms and negated atoms (`proper_atom`, `proper_negAtom`).
- **It realises the axioms at every pair of distinct addresses** (`atomBasis_axiomRealised`): the
  polarised link star `[+s_u(X), −s_v(X)]` lies in `⟦Xᵢ⟧¹_u ⅋ ⟦Xᵢ^⊥⟧¹_v`. The link with
  `[+s_v(X)]` contracts at `v` (#342's `MergeSetup.oneAt_iff`) to `[+s_u(X), X, X]`, which has the
  stars and links of `[+s_u(X)]` (`oneAt_linkGen`); a test `a'` of `[+s_u(X)]` with the link then
  meets `[+s_v(X)]`, hence its whole closure at `v` (`oneAt_biorthogonal_of_generators`).
- **`tensorAxioms` is accepted** (`tensorAxioms_mem`): #329's MIX-free derivation of
  `⊢ X₀ ⊗ X₁, X₀^⊥, X₁^⊥` has its polarised vehicle in `⟦⊢ Γ⟧¹`, by #350's soundness under (N)
  (`OneClassBasis.vehicle_mem_of_activeProper`).
- **`mixAxioms` separates the two semantics**: its vehicle lies in the MIX semantics `⟦⊢ Γ⟧` over
  #310's `oneRayBasis` (`mixAxioms_mem_mix`, #321's soundness), and its polarised vehicle is not in
  `⟦⊢ X₀, X₀^⊥, X₁, X₁^⊥⟧¹` (`mixAxioms_not_mem`), by `OneClassBasis.not_placed_append`. `⟦⊢ Γ⟧`
  stays MLL+MIX.

**Not claimed.** Membership of #321's unpolarised vehicles (by hand they fail, see
`LocatedOneClassSoundness`); (N) for compound formulas (it fails for ⅋ over another basis, and
`OneClassBasis.vehicle_mem` does without it: `LocatedOneClassPropernessExamples`; over `atomBasis` every
formula is proper, and the completeness half holds: `LocatedOneClassCompletenessExamples`); cut,
units, the flip; ES2022 Lemma 5.2, Def 6.13 and Thms 6.12 and 6.14 as printed.
-/

namespace TranscendentalSyntax.MLL.LocatedOneClassSoundnessExamples

open SourceStellar LocatedOneClassConnectivesExamples DerivationConnectednessExamples

/-! ## One star -/

/-- **The rays of a one-star constellation.** -/
theorem rayRef_single {s : RawStar signature} {k t : Nat} {x : Term signature}
    (h : (RawConstellation.ofList [s]).rayRef k t = some x) :
    k = 0 ∧ ∃ ht : t < s.1, s.2 ⟨t, ht⟩ = x := by
  unfold RawConstellation.rayRef RawConstellation.ofList at h
  rcases k with _ | k
  · by_cases ht : t < s.1
    · simp only [List.getElem?_cons_zero, ht, ↓reduceDIte, Option.some.injEq] at h
      exact ⟨rfl, ht, h⟩
    · simp [ht] at h
  · simp at h

/-! ## The atom basis -/

/-- **The atom basis**: `⟦Xᵢ⟧¹_w = {[+s_w(X)]}^⊥⊥` at `w`'s address site, for every `i`, #345's
`atom` at the site `s_w`. -/
def atomBasis : OneClassBasis where
  behaviour _ w := atom (.address w)
  isBehaviour _ _ := isOneBehaviourAt_negOneAt fun _ h => h.1

/-- **(N) for atoms**: `[+s_w(X)] ∈ ⟦Xᵢ⟧¹_w` and `[−s_w(X)] ∈ ¬⟦Xᵢ⟧¹_w` (#345's `posAtom_mem`,
`negAtom_mem_neg`). -/
theorem proper_atom (i : Nat) : atomBasis.Proper (.atom i) :=
  fun _ => ⟨⟨_, posAtom_mem _⟩, ⟨_, negAtom_mem_neg _⟩⟩

/-- **(N) for negated atoms.** -/
theorem proper_negAtom (i : Nat) : atomBasis.Proper (.negAtom i) :=
  fun w => ⟨⟨_, negAtom_mem_neg _⟩, ⟨_, PreBehaviour.subset_biorthogonalIn
    (A := atom (.address w)) (fun _ _ => oneAt_symm) (fun _ h => h.1) _ (posAtom_mem _)⟩⟩

/-! ## The axiom: contracting the link against `[+s_v(X)]` -/

section Axiom

variable {u v : SequentVertex}

/-- `[+s_u(X), −s_v(X)] ⊎ [+s_v(X)]`: the polarised link with the generator at `v`. -/
abbrev linkGen (u v : SequentVertex) : RawConstellation signature :=
  (oneLinkingVehicle [(u, v)]).disjointUnion (posAtom (.address v))

/-- **Its rays**: `+s_u(X)` and `−s_v(X)` in the first star, `+s_v(X)` in the second. -/
theorem linkGen_rayRef {k t : Nat} {x : Term signature} (h : (linkGen u v).rayRef k t = some x) :
    ((k, t) = (0, 0) ∧ x = stableRay true (.address u)) ∨
      ((k, t) = (0, 1) ∧ x = stableRay false (.address v)) ∨
      ((k, t) = (1, 0) ∧ x = stableRay true (.address v)) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h₀, ht, rfl⟩ := rayRef_single h
    have hk0 : k = 0 := by omega
    subst hk0
    have ht2 : t < 2 := ht
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl⟩)
  · simp only [hk, ↓reduceIte] at h
    obtain ⟨h₀, ht, rfl⟩ := rayRef_single h
    have ht1 : t < 1 := ht
    have hk1 : k = 1 := by omega
    obtain rfl : t = 0 := by omega
    subst hk1
    exact .inr (.inr ⟨rfl, rfl⟩)

/-- **The link against its generator is a merge setup** (#301's `MergeSetup`): `−s_v(X)` and
`+s_v(X)` are each other's only partners, as `u ≠ v`. -/
theorem linkGen_merge (huv : u ≠ v) :
    MergeSetup selectStable (.var 0) (linkGen u v) 0 1 1 0 (oneLinkStar u v)
      (unaryStar (stableRay true (.address v))) (stableRay false (.address v))
      (stableRay true (.address v)) where
  first := rfl
  second := rfl
  ne := by decide
  left := rfl
  right := rfl
  dual := (dual_same _ false true).mpr rfl
  erased := not_selected_var 0
  only_left b w hb hd := by
    rcases linkGen_rayRef hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, rfl⟩
    · exact absurd (StableSite.address.inj (dual_stableRay_iff.mp hd).2.2.2) (Ne.symm huv)
    · exact absurd (dual_stableRay_iff.mp hd).2.2.1 (by decide)
    · exact h
  only_right b w hb hd := by
    rcases linkGen_rayRef hb with ⟨_, rfl⟩ | ⟨h, rfl⟩ | ⟨_, rfl⟩
    · exact absurd (dual_stableRay_iff.mp hd).2.2.1 (by decide)
    · exact h
    · exact absurd (dual_stableRay_iff.mp hd).2.2.1 (by decide)

/-- The merged constellation: one star `[+s_u(X), X, X]`. -/
abbrev linkMerged (u v : SequentVertex) : RawConstellation signature :=
  (linkGen u v).replaceTwo 0 1 (RawStar.mergeErasing (.var 0) (oneLinkStar u v) 1
    (unaryStar (stableRay true (.address v))) 0)

/-- `linkGen` has no star from `2` on. -/
theorem linkGen_none (j : Nat) : linkGen u v (j + 2) = none := by
  unfold linkGen RawConstellation.disjointUnion
  split
  · exact List.getElem?_eq_none (by simp)
  · exact List.getElem?_eq_none (by simp)

theorem linkMerged_none (j : Nat) : linkMerged u v (j + 1) = none := by
  unfold linkMerged RawConstellation.replaceTwo
  rcases j with _ | j
  · rfl
  · simp only [show j + 1 + 1 ≠ 1 by omega, show j + 1 + 1 ≠ 0 by omega, ↓reduceIte]
    exact linkGen_none j

theorem linkMerged_isSome (j : Nat) :
    ((linkMerged u v) j).isSome = ((posAtom (.address u)) j).isSome := by
  rcases j with _ | j
  · rfl
  · rw [linkMerged_none j]
    exact (congrArg Option.isSome (List.getElem?_eq_none (by simp))).symm

/-- **The rays of the merge**: `+s_u(X)` at `(0, 0)`, and rays of no selected colour. -/
theorem linkMerged_rayRef {j t : Nat} {x : Term signature}
    (h : (linkMerged u v).rayRef j t = some x) :
    ((j, t) = (0, 0) ∧ x = stableRay true (.address u)) ∨ x = .var 0 := by
  rcases j with _ | j
  · unfold RawConstellation.rayRef linkMerged RawConstellation.replaceTwo at h
    simp only [Nat.zero_ne_one, ↓reduceIte] at h
    by_cases ht : t < 3
    · simp only [RawStar.mergeErasing, oneLinkStar, binaryStar, unaryStar] at h
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> simp at h
      · exact .inl ⟨rfl, h.symm⟩
      · exact .inr h.symm
      · exact .inr h.symm
    · split at h
      · next h' => exact absurd h' ht
      · cases h
  · unfold RawConstellation.rayRef at h
    rw [linkMerged_none j] at h
    cases h

theorem linkMerged_rayRef_zero : (linkMerged u v).rayRef 0 0 = some (stableRay true (.address u)) :=
  rfl

/-- **A union with the merge and with `[+s_u(X)]` have the same stars and links.** -/
theorem merged_links (Φ : RawConstellation signature) :
    (∀ k, ((Φ.disjointUnion (posAtom (.address u))) k).isSome =
      ((Φ.disjointUnion (linkMerged u v)) k).isSome) ∧
    ∀ a b, (Φ.disjointUnion (posAtom (.address u))).LinkedRefs selectStable a b ↔
      (Φ.disjointUnion (linkMerged u v)).LinkedRefs selectStable a b := by
  have up : ∀ k t x, (Φ.disjointUnion (posAtom (.address u))).rayRef k t = some x →
      (Φ.disjointUnion (linkMerged u v)).rayRef k t = some x := fun k t x h => by
    rw [RawConstellation.rayRef_disjointUnion] at h ⊢
    by_cases hk : k % 2 = 0
    · simpa [hk] using h
    · simp only [hk, ↓reduceIte] at h ⊢
      obtain ⟨h₁, h₂, rfl⟩ := atomStar_rayRef _ h
      rw [h₁, h₂]
      exact linkMerged_rayRef_zero
  have down : ∀ k t x, (Φ.disjointUnion (linkMerged u v)).rayRef k t = some x →
      HasSelectedColour selectStable x →
      (Φ.disjointUnion (posAtom (.address u))).rayRef k t = some x := fun k t x h hs => by
    rw [RawConstellation.rayRef_disjointUnion] at h ⊢
    by_cases hk : k % 2 = 0
    · simpa [hk] using h
    · simp only [hk, ↓reduceIte] at h ⊢
      rcases linkMerged_rayRef h with ⟨e, rfl⟩ | rfl
      · obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
        rw [h₁, h₂]
        rfl
      · exact absurd hs (not_selected_var 0)
  refine ⟨fun k => ?_, fun a b => ⟨fun ⟨x, y, hx, hy, hd⟩ => ⟨x, y, up _ _ _ hx, up _ _ _ hy, hd⟩,
    fun ⟨x, y, hx, hy, hd⟩ => ⟨x, y, down _ _ _ hx hd.1, down _ _ _ hy hd.2.1, hd⟩⟩⟩
  by_cases hk : k % 2 = 0
  · simp [RawConstellation.disjointUnion, hk]
  · simp only [RawConstellation.disjointUnion, hk, ↓reduceIte]
    exact (linkMerged_isSome (k / 2)).symm

/-- **The link with its generator at `v` acts as `[+s_u(X)]` at `u`**: a constellation at `u`
one-class with `[+s_u(X)]` is one-class with `[+s_u(X), −s_v(X)] ⊎ [+s_v(X)]` at `u ∪ v`. By
#342's `MergeSetup.oneAt_iff`, contracting the link at the foreign site `v`, and the merge
`[+s_u(X), X, X]` has the stars and links of `[+s_u(X)]`. -/
theorem oneAt_linkGen (huv : u ≠ v) {Φ : RawConstellation signature}
    (h : OneAt (addressSite u) Φ (posAtom (.address u))) :
    OneAt (sitesUnion (addressSite u) (addressSite v)) Φ (linkGen u v) := by
  have hloc : stableLocations.LocatedAt (sitesUnion (addressSite u) (addressSite v)) selectStable
      (linkGen u v) := Locations.locatedAt_iff_refs.mpr fun a x ha _ => by
    rcases linkGen_rayRef ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨_, .inl rfl, stableRay_at _ _⟩
    · exact ⟨_, .inr rfl, stableRay_at _ _⟩
    · exact ⟨_, .inr rfl, stableRay_at _ _⟩
  have hΦ : stableLocations.LocatedAt (addressSite u) selectStable Φ :=
    (universeAt_left h.1).2
  have H := linkGen_merge huv
  refine ((H.oneAt_iff (fun _ => Or.inl) hloc hΦ (fun e => huv (StableSite.address.inj e).symm)
    (stableRay_at false _)).mpr ?_)
  obtain ⟨hocc, hlink⟩ := merged_links (u := u) (v := v) Φ
  have hl' : stableLocations.LocatedAt (sitesUnion (addressSite u) (addressSite v)) selectStable
      (Φ.disjointUnion (linkMerged u v)) :=
    Locations.LocatedAt.disjointUnion (Locations.LocatedAt.mono (h := hΦ) fun _ => Or.inl)
      (H.locatedAt hloc)
  obtain ⟨N, hN⟩ := h.1.1.1
  exact ⟨⟨(linearConstellations_iff_of_linked h.1.2 hl' hocc hlink).mp h.1.1, hl'⟩,
    (singleClass_iff_of_linked h.1.2 hl' hN h.1.1.2.1 hocc hlink).mp h.2⟩

/-- **The atom basis realises the axioms at every pair of distinct addresses**: the polarised link
star `[+s_u(X), −s_v(X)]` lies in `⟦Xᵢ⟧¹_u ⅋ ⟦Xᵢ^⊥⟧¹_v`. A test is `a' ⊎ b'`, `a'` a test of
`{[+s_u(X)]}` and `b' ∈ {[+s_v(X)]}^⊥⊥`. The link with `a'` meets `[+s_v(X)]` (`oneAt_linkGen`),
so it meets the whole closure at `v` (`oneAt_biorthogonal_of_generators`), `b'` included. -/
theorem atomBasis_axiomRealised : atomBasis.AxiomRealised := by
  intro i u v huv
  have hsub : ∀ ℓ, sitesUnion (addressSite u) (addressSite v) ℓ →
      placedSites [(Formula.atom i, u), (Formula.negAtom i, v)] ℓ :=
    fun _ h => h.elim (fun h => ⟨_, List.mem_cons_self, h⟩)
      (fun h => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩)
  have key : ∀ a', negOneAt (addressSite u) (fun Φ => Φ = posAtom (.address u)) a' →
      OneAt (sitesUnion (addressSite u) (addressSite v)) (posAtom (.address v))
        ((oneLinkingVehicle [(u, v)]).disjointUnion a') := fun a' ha' =>
    oneAt_of_equiv ((RawConstellation.disjointUnion_comm _ _).trans
      ((RawConstellation.disjointUnion_assoc _ _ a').trans (unionLeftComm _ _ a')))
      (oneAt_linkGen huv (oneAt_symm (ha'.2 _ rfl)))
  have toGen : ∀ a', atomBasis.tests (.atom i) u a' →
      negOneAt (addressSite u) (fun Φ => Φ = posAtom (.address u)) a' := fun a' ha' =>
    PreBehaviour.orthogonalIn_antitone (PreBehaviour.subset_biorthogonalIn
      (fun _ _ => oneAt_symm) (fun _ h => h ▸ (atoms_mem_universe _).2)) a' ha'
  have hXU : ∀ a', atomBasis.tests (.atom i) u a' →
      stableLocations.UniverseAt selectStable linearBase (sitesUnion (addressSite u) (addressSite v))
        ((oneLinkingVehicle [(u, v)]).disjointUnion a') := fun a' ha' =>
    universeAt_left (T := posAtom (.address v)) (linearAt_of_presentationEquiv
      (RawConstellation.disjointUnion_comm _ _) (key a' (toGen a' ha')).1)
  have hb : negOneAt (addressSite v) (negOneAt (addressSite v) (atom (.address v))) =
      atom (.address v) := negOneAt_negOneAt (atomBasis.isBehaviour i v)
  refine ⟨Locations.UniverseAt.mono hsub (universeAt_left (T := negAtom (.address u))
    (hXU _ (negAtom_mem_neg _))), ?_⟩
  rintro _ ⟨a', _, ha', ⟨b', _, hb', rfl, rfl⟩, rfl⟩
  have hb'' : atom (.address v) b' := by
    change negOneAt (addressSite v) (negOneAt (addressSite v) (atom (.address v))) b' at hb'
    rwa [hb] at hb'
  have hy := oneAt_biorthogonal_of_generators (M := addressSite v)
    (L := sitesUnion (addressSite u) (addressSite v)) (fun _ => Or.inr)
    (G := fun Φ => Φ = posAtom (.address v)) (fun _ h => h ▸ (atoms_mem_universe _).2)
    (hXU a' ha') (fun _ h => h ▸ key a' (toGen a' ha')) b' hb''
  refine oneAt_mono hsub (oneAt_of_equiv ?_ hy)
  exact (((RawConstellation.PresentationEquiv.refl b').disjointUnion
    (RawConstellation.disjointUnion_comm _ a')).trans
    (RawConstellation.disjointUnion_assoc b' a' _).symm).trans
    (((RawConstellation.disjointUnion_comm b' a').trans
      ((RawConstellation.PresentationEquiv.refl a').disjointUnion
        (RawConstellation.disjointUnion_empty_right b').symm)).disjointUnion
      (RawConstellation.PresentationEquiv.refl _))

end Axiom

/-! ## Soundness on `tensorAxioms`, and MIX -/

/-- **`tensorAxioms`' polarised vehicle lies in `⟦⊢ X₀ ⊗ X₁, X₀^⊥, X₁^⊥⟧¹`**, by
`OneClassBasis.vehicle_mem_of_activeProper`: it is MIX-free, and its active formulas are atoms. -/
theorem tensorAxioms_mem : atomBasis.sequent Γtensor tensorAxioms.oneVehicle :=
  atomBasis.vehicle_mem_of_activeProper atomBasis_axiomRealised tensorAxioms ⟨trivial, trivial⟩
    ⟨proper_atom 0, proper_atom 1, trivial, trivial⟩

/-- **`mixAxioms`' vehicle lies in the MIX semantics `⟦⊢ Γ⟧`** over #310's `oneRayBasis`
(`LocatedStrictMLLExamples.mixAxioms_mem`, by #321's soundness). -/
theorem mixAxioms_mem_mix :
    (LocatedStructuralCompletenessExamples.oneRayBasis.sequent Γmix).carrier mixAxioms.vehicle :=
  LocatedStrictMLLExamples.mixAxioms_mem

/-- **`mixAxioms`' polarised vehicle is not in `⟦⊢ X₀, X₀^⊥, X₁, X₁^⊥⟧¹`**: it is the union of
the two axioms' vehicles, each in its axiom's interpretation, and the MIX rule fails
(`OneClassBasis.not_placed_append`). -/
theorem mixAxioms_not_mem : ¬ atomBasis.sequent Γmix mixAxioms.oneVehicle := by
  intro h
  have e : mixAxioms.oneVehicle =
      oneLinkingVehicle ([((0, []), (1, []))] ++ [((2, []), (3, []))]) := by
    unfold Derivation.oneVehicle
    rw [mixAxioms_linking]
    rfl
  have hr : rootPlacement Γmix 0 = [(Formula.atom 0, ((0 : Nat), ([] : List Branch))),
      (Formula.negAtom 0, (1, []))] ++ [(Formula.atom 1, (2, [])), (Formula.negAtom 1, (3, []))] :=
    rfl
  have hap := rootPlacement_apart Γmix 0
  rw [hr] at hap
  unfold OneClassBasis.sequent at h
  rw [hr, e] at h
  have ht : ∀ j k, ∃ t, atomBasis.placedTests
      [(Formula.atom j, ((k : Nat), ([] : List Branch))), (Formula.negAtom j, (k + 1, []))] t :=
    fun j k => OneClassBasis.placedTests_nonempty fun c hc => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl
      · exact (proper_atom j _).2
      · exact (proper_negAtom j _).2
  exact OneClassBasis.not_placed_append hap (atomBasis_axiomRealised 0 _ _ (by decide))
    (atomBasis_axiomRealised 1 _ _ (by decide)) (ht 0 0) (ht 1 2)
    (OneClassBasis.placed_of_equiv (oneLinkingVehicle_append _ _) h)

end TranscendentalSyntax.MLL.LocatedOneClassSoundnessExamples
