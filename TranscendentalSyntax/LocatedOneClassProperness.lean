import TranscendentalSyntax.DerivationConnectedness
import TranscendentalSyntax.LocatedOneClassSoundness

/-!
# One-class soundness without (N), and (N) for derivations

The next step of #58's C3 programme after #350, on its named gate: properness of compound formulas
from the atomic basis. #350 proved soundness of its one-class located semantics when (N)
(`Derivation.ActiveProper`: `⟦A⟧¹` and `¬⟦A⟧¹` nonempty at every address) holds of the active
formulas of every ⅋ and ⊗ rule. This module removes that hypothesis, and holds the soundness
theorem itself (`OneClassBasis.links_mem`, `OneClassBasis.vehicle_mem`), with #350's form under
(N) as a corollary. Each item is a reconstruction (#58's
evidence label 6), counting classes, on the library's ray-injective execution, which ES2022
Def 2.16 does not ask for, at the stable sites, in #292's linear base: an analogue of ES2022
Thm 6.12's soundness, not the printed Def 6.13 or Thms 6.12 and 6.14.

**The blank star** (`blank`, `blank_oneClass`, `blank_noLinkAcross`, `not_oneAt_blank`). `[X]`, a
star whose only ray is the uncoloured variable, is a one-class member of `𝒰_L` for every `L`, with
no link to anything. So no constellation meets both `g` and `[X] ⊎ g` under `O¹_L`: the first
makes `g ⊎ V` one class, and `[X]` is then a second (`not_singleClass_of_noLinkAcross`). As `∅` and
`[X]` both lie in `𝒰_L`, the one-class tensor of an empty operand is empty: a member would meet
both, as they lie in the orthogonal of the empty pre-tensor (`tensorOneAt_empty`).

**(N) where the proof uses it** (`OneClassBasis.interp_nonempty_of_placed`,
`OneClassBasis.tests_left_of_tensor`, `OneClassBasis.tests_right_of_tensor`):
- a member of `⟦C, Θ⟧¹` with a test `g` of `Θ` gives `⟦C⟧¹_w` nonempty: otherwise every member of
  `𝒰` at its sites is a test of `C`, `∅` and `[X]` among them;
- a test of `A ⊗ B` with `⟦B⟧¹` nonempty gives a test of `A`: otherwise `⟦A⟧¹ = ¬¬⟦A⟧¹` is the whole
  of `𝒰`, and the test meets `∅ ⊎ b` and `[X] ⊎ b`. Likewise for `B`.

**The rules without (N).**
- **⊗** (`OneClassBasis.placed_tensor`): a test `t ⊎ g₁ ⊎ g₂` of the conclusion gives the four
  nonemptiness facts at `w·l` and `w·r` from the premises' members, which is all that #350's proof
  uses (`OneClassBasis.placed_tensor_of_tested`);
- **⅋** (`OneClassBasis.placed_par_of_placed`), as an inclusion `⟦A, B, Θ⟧¹ ⊆ ⟦A ⅋ B, Θ⟧¹`: with
  nonempty tests of `A` and `B` it is #350's `placed_par`; otherwise the tests of `A ⅋ B` are empty,
  and so are those of the conclusion, whose interpretation is then all of `𝒰` at its sites.

**Soundness** (`OneClassBasis.links_mem`, `OneClassBasis.vehicle_mem`): over a one-class basis
realising the axioms at every pair of distinct addresses (`OneClassBasis.AxiomRealised`), the
polarised vehicle of every MIX-free derivation lies in `⟦⊢ Γ⟧¹`. By induction on the derivation,
with the two rules above and #350's axiom and exchange cases. #350's statements under (N)
(`OneClassBasis.links_mem_of_activeProper`, `OneClassBasis.vehicle_mem_of_activeProper`) follow,
with the hypothesis unused.

**What (N) itself does.** It does not pass to ⅋, and it does not hold of derivations in general;
`LocatedOneClassPropernessExamples` (`Calibration`) has both:
- over the basis `⟦Xᵢ⟧¹ = {∅}^⊥⊥`, atoms are proper and `⟦X₀ ⅋ X₀⟧¹` is empty, since `[X] ⊎ [X]` is
  a test of it and nothing meets two blank stars. So `Proper A` and `Proper B` do not give
  `Proper (A ⅋ B)`, while `⟦A ⊗ B⟧¹` holds the pre-tensor;
- over the empty basis, which realises the axioms vacuously, `⊢ X₀ ⅋ X₀^⊥` by ⅋ on the axiom is
  not `ActiveProper`, and its vehicle lies in `⟦⊢ X₀ ⅋ X₀^⊥⟧¹` by `vehicle_mem`.
So the hypothesis is discharged by removing it, not by deriving (N) for the active formulas.

**Not claimed.**
- A characterisation of the formulas proper over a given basis. Properness of every formula over
  #350's atom basis `{[+s_w(X)]}^⊥⊥` is not proved here: a member of `⟦A ⅋ B⟧¹` there joins a
  member of `⟦A⟧¹` and one of `⟦B⟧¹` into one class. `LocatedOneClassCompleteness` builds one by
  star fusion, and proves every formula proper over every basis with atomic tests
  (`OneClassBasis.proper_of_atomicTests`), `atomBasis` among them.
- The completeness half (in `LocatedOneClassCompleteness`, against `LocatedOneClassTests`'
  `StrictOneP`, under atomic tests), cut, units, the polarity flip, ES2022 Lemma 5.2, Def 6.13 and
  Thms 6.12 and 6.14 as printed, and the reading on sets of entries.
- `LinkEquiv`-invariance of the polarised vehicle, and discrimination of atoms by the calibration's
  bases: as in #350.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## The blank star -/

/-- **The blank constellation** `[X]`: one star whose only ray is the uncoloured variable. -/
def blank : RawConstellation signature := RawConstellation.ofList [unaryStar (.var 0)]

/-- **Its rays are the uncoloured variable.** -/
theorem blank_rayRef {k t : Nat} {x : Term signature} (h : blank.rayRef k t = some x) :
    x = .var 0 := by
  unfold RawConstellation.rayRef blank RawConstellation.ofList at h
  rcases k with _ | k
  · by_cases ht : t < 1
    · simp [ht, unaryStar] at h
      exact h.symm
    · simp [ht, unaryStar] at h
  · simp at h

/-- **Its only star is at `0`.** -/
theorem blank_isSome {j : Nat} (h : (blank j).isSome) : j = 0 := by
  unfold blank RawConstellation.ofList at h
  rcases j with _ | j
  · rfl
  · simp at h

/-- **The blank constellation is a one-class member of `𝒰_L`**, for any `L`: one star, no
selected ray. -/
theorem blank_oneClass {L : StableSite → Prop} :
    stableLocations.LinearAt selectStable L blank ∧ blank.SingleClass selectStable := by
  have hN : blank.SupportBelow 1 := fun j hj => by
    rw [blank_isSome hj]
    omega
  have hnd : ∀ {a b : Nat × Nat} {v w : Term signature}, blank.rayRef a.1 a.2 = some v →
      blank.rayRef b.1 b.2 = some w → ¬ Dual selectStable v w := fun ha _ hd => by
    rw [blank_rayRef ha] at hd
    exact not_selected_var 0 hd.1
  have hone : blank.AtMostOnePartner selectStable :=
    RawConstellation.atMostOnePartner_iff_refs.mpr fun _ _ _ _ _ _ ha hb _ hd _ =>
      absurd hd (hnd ha hb)
  have hloc : stableLocations.LocatedAt L selectStable blank := by
    intro i r hr
    rw [blank_rayRef (k := i) (t := r.index.val) r.rayRef_eq] at hr
    exact absurd hr (not_selected_var 0)
  have hac : DependencyAcyclic blank selectStable := fun t _ _ _ => by
    obtain ⟨v, w, hv, hw, hd⟩ := t.linkedRefs
    exact hnd hv hw hd
  have hlink : blank.RenamingLinked selectStable := Locations.LocatedAt.renamingLinked hloc
  have hf : blank.FiniteClasses selectStable :=
    (hone.finiteClasses_iff_dependencyAcyclic hN hlink).mpr hac
  refine ⟨⟨⟨⟨1, hN⟩, hone, hf⟩, hloc⟩, (hone.singleClass_iff hN hlink hac).mpr
    ⟨⟨⟨0, rfl⟩⟩, fun o o' => ?_⟩⟩
  rw [blank_isSome o.property, blank_isSome o'.property]
  exact .refl

/-- **No link between the blank constellation and any other.** -/
theorem blank_noLinkAcross (Y : RawConstellation signature) : blank.NoLinkAcross Y selectStable :=
  fun r _ => by
    have hr := blank_rayRef r.rayRef_eq
    exact ⟨fun hd => not_selected_var 0 (hr ▸ hd.1), fun hd => not_selected_var 0 (hr ▸ hd.2.1)⟩

/-- `∅` lies in `𝒰_L`. -/
theorem emptyConstellation_universeAt (L : StableSite → Prop) :
    stableLocations.UniverseAt selectStable linearBase L (emptyConstellation signature) :=
  (Locations.isPole_universeAt (Λ := stableLocations) baseUniverse_linearBase L).hasEmptyTest.1

/-- **Nothing meets both `g` and `[X] ⊎ g` under `O¹_L`**: `[X]` has one class of its own and no
link to `g ⊎ V`, which has one class (`not_singleClass_of_noLinkAcross`). -/
theorem not_oneAt_blank {L : StableSite → Prop} {g V : RawConstellation signature}
    (h₀ : OneAt L g V) (h₁ : OneAt L (blank.disjointUnion g) V) : False :=
  not_singleClass_of_noLinkAcross (blank_noLinkAcross _) (blank_oneClass (L := L)).2 h₀.2
    (RawConstellation.SingleClass.of_presentationEquiv
      (RawConstellation.disjointUnion_assoc _ _ _) h₁.2)

/-- **The one-class tensor of an empty operand is empty**: a member would meet both `∅` and
`[X]`, which lie in the orthogonal of the empty pre-tensor. -/
theorem tensorOneAt_empty {L₁ L₂ : StableSite → Prop} {A B : PreBehaviour signature}
    (h : (∀ x, ¬ A x) ∨ ∀ x, ¬ B x) : ∀ x, ¬ tensorOneAt L₁ L₂ A B x := fun x hx => by
  have hP : ∀ p, ¬ A.pretensor B p := fun _ ⟨a, b, ha, hb, _⟩ => h.elim (· a ha) (· b hb)
  exact not_oneAt_blank (g := emptyConstellation signature)
    (hx.2 _ ⟨emptyConstellation_universeAt _, fun p hp => (hP p hp).elim⟩)
    (oneAt_of_equiv ((RawConstellation.disjointUnion_empty_right _).symm.disjointUnion (.refl x))
      (hx.2 _ ⟨blank_oneClass.1, fun p hp => (hP p hp).elim⟩))

namespace OneClassBasis

variable {Ω : OneClassBasis}

/-! ## (N) from a tested member -/

/-- **A member of a placement with a test on its tail has a nonempty first formula**: if `⟦C⟧¹_w`
were empty, every member of `𝒰` at its sites would be a test of it, `∅` and `[X]` among them, and
`V` would meet both `∅ ⊎ g` and `[X] ⊎ g`. -/
theorem interp_nonempty_of_placed {C : Formula} {w : SequentVertex} {Θ : Placement}
    {V g : RawConstellation signature} (hV : Ω.placed ((C, w) :: Θ) V)
    (hg : Ω.placedTests Θ g) : ∃ a, Ω.interp C w a := by
  refine Classical.byContradiction fun hne => ?_
  have ht : ∀ u, stableLocations.UniverseAt selectStable linearBase (formulaSites C w) u →
      Ω.tests C w u := fun u hu => ⟨hu, fun a ha => (hne ⟨a, ha⟩).elim⟩
  exact not_oneAt_blank (g := g)
    (oneAt_of_equiv ((RawConstellation.disjointUnion_empty_left g).disjointUnion (.refl V))
      (hV.2 _ ⟨_, g, ht _ (emptyConstellation_universeAt _), hg, rfl⟩))
    (hV.2 _ ⟨blank, g, ht _ blank_oneClass.1, hg, rfl⟩)

/-- **A test of `A ⊗ B` with nonempty operands gives a test of `A`**: if `¬⟦A⟧¹` were empty,
`⟦A⟧¹` would hold `∅` and `[X]`, and the test would meet both `∅ ⊎ b` and `[X] ⊎ b`. -/
theorem tests_left_of_tensor {A B : Formula} {w : SequentVertex} {t : RawConstellation signature}
    (hb : ∃ b, Ω.interp B (child w .right) b) (ht : Ω.tests (Formula.tensor A B) w t) :
    ∃ a', Ω.tests A (child w .left) a' := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨b, hb⟩ := hb
  have hA : ∀ u, stableLocations.UniverseAt selectStable linearBase (formulaSites A (child w .left))
      u → Ω.interp A (child w .left) u := fun u hu => by
    rw [← negOneAt_negOneAt (Ω.isOneBehaviourAt_interp A (child w .left))]
    exact ⟨hu, fun a ha => (hne ⟨a, ha⟩).elim⟩
  have hab : ∀ a, Ω.interp A (child w .left) a →
      OneAt (formulaSites (Formula.tensor A B) w) (a.disjointUnion b) t := fun a ha =>
    ht.2 _ (pretensor_subset_tensorOneAt (formulaSites_apart A B w) (Ω.interp_subset A _)
      (Ω.interp_subset B _) _ ⟨a, b, ha, hb, rfl⟩)
  exact not_oneAt_blank (g := b)
    (oneAt_of_equiv ((RawConstellation.disjointUnion_empty_left b).disjointUnion (.refl t))
      (hab _ (hA _ (emptyConstellation_universeAt _))))
    (hab _ (hA _ blank_oneClass.1))

/-- **A test of `A ⊗ B` with nonempty operands gives a test of `B`**, the mirror. -/
theorem tests_right_of_tensor {A B : Formula} {w : SequentVertex} {t : RawConstellation signature}
    (ha : ∃ a, Ω.interp A (child w .left) a) (ht : Ω.tests (Formula.tensor A B) w t) :
    ∃ b', Ω.tests B (child w .right) b' := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨a, ha⟩ := ha
  have hB : ∀ u, stableLocations.UniverseAt selectStable linearBase
      (formulaSites B (child w .right)) u → Ω.interp B (child w .right) u := fun u hu => by
    rw [← negOneAt_negOneAt (Ω.isOneBehaviourAt_interp B (child w .right))]
    exact ⟨hu, fun b hb => (hne ⟨b, hb⟩).elim⟩
  have hab : ∀ b, Ω.interp B (child w .right) b →
      OneAt (formulaSites (Formula.tensor A B) w) (b.disjointUnion a) t := fun b hb =>
    oneAt_of_equiv ((RawConstellation.disjointUnion_comm a b).disjointUnion (.refl t))
      (ht.2 _ (pretensor_subset_tensorOneAt (formulaSites_apart A B w) (Ω.interp_subset A _)
        (Ω.interp_subset B _) _ ⟨a, b, ha, hb, rfl⟩))
  exact not_oneAt_blank (g := a)
    (oneAt_of_equiv ((RawConstellation.disjointUnion_empty_left a).disjointUnion (.refl t))
      (hab _ (hB _ (emptyConstellation_universeAt _))))
    (hab _ (hB _ blank_oneClass.1))

/-! ## The rules without (N) -/

/-- **The ⊗ rule without (N)**: `V₁ ∈ ⟦A, Θ₁⟧¹` and `V₂ ∈ ⟦B, Θ₂⟧¹` give
`V₁ ⊎ V₂ ∈ ⟦A ⊗ B, Θ₁, Θ₂⟧¹`. Every test `t ⊎ g` of the conclusion gives (N) at `w·l` and `w·r`
(`interp_nonempty_of_placed`, `tests_left_of_tensor`, `tests_right_of_tensor`), which is what
`placed_tensor_of_tested` asks. -/
theorem placed_tensor {A B : Formula} {w : SequentVertex} {Θ₁ Θ₂ : Placement}
    (h : PlacedApart ((Formula.tensor A B, w) :: (Θ₁ ++ Θ₂)))
    {V₁ V₂ : RawConstellation signature} (hV₁ : Ω.placed ((A, child w .left) :: Θ₁) V₁)
    (hV₂ : Ω.placed ((B, child w .right) :: Θ₂) V₂) :
    Ω.placed ((Formula.tensor A B, w) :: (Θ₁ ++ Θ₂)) (V₁.disjointUnion V₂) :=
  placed_tensor_of_tested h (fun _ _ ht hg => by
    obtain ⟨g₁, g₂, hg₁, hg₂, -⟩ := placedTests_append hg
    have ha := interp_nonempty_of_placed hV₁ hg₁
    have hb := interp_nonempty_of_placed hV₂ hg₂
    exact ⟨ha, tests_left_of_tensor hb ht, hb, tests_right_of_tensor ha ht⟩) hV₁ hV₂

/-- **The ⅋ rule without (N)**, as an inclusion: `⟦A, B, Θ⟧¹ ⊆ ⟦A ⅋ B, Θ⟧¹`, with `A` at `w·l` and
`B` at `w·r`. With nonempty tests of `A` and `B` it is `placed_par`; otherwise the tests of `A ⅋ B`,
the one-class tensor of those of `A` and `B`, are empty (`tensorOneAt_empty`), and so are those
of the conclusion. -/
theorem placed_par_of_placed {A B : Formula} {w : SequentVertex} {Θ : Placement}
    {V : RawConstellation signature}
    (hV : Ω.placed ((A, child w .left) :: (B, child w .right) :: Θ) V) :
    Ω.placed ((Formula.par A B, w) :: Θ) V := by
  by_cases hN : (∃ a, Ω.tests A (child w .left) a) ∧ ∃ b, Ω.tests B (child w .right) b
  · rwa [← placed_par hN.1 hN.2]
  · have hs : placedSites ((A, child w .left) :: (B, child w .right) :: Θ) =
        placedSites ((Formula.par A B, w) :: Θ) := by
      rw [placedSites_cons, placedSites_cons, placedSites_cons]
      exact sitesUnion_assoc _ _ _
    have eT : Ω.tests (Formula.par A B) w = tensorOneAt (formulaSites A (child w .left))
        (formulaSites B (child w .right)) (Ω.tests A (child w .left))
        (Ω.tests B (child w .right)) :=
      negOneAt_parOneAt
    refine ⟨hs ▸ hV.1, ?_⟩
    rintro _ ⟨t, g, ht, -, rfl⟩
    rw [eT] at ht
    refine (tensorOneAt_empty ?_ t ht).elim
    by_cases ha : ∃ a, Ω.tests A (child w .left) a
    · exact .inr fun b hb => hN ⟨ha, b, hb⟩
    · exact .inl fun a h => ha ⟨a, h⟩

end OneClassBasis

/-! ## Soundness without (N) -/

namespace OneClassBasis

variable (Ω : OneClassBasis)

/-- **Soundness at every placement, without MIX**: over a one-class basis realising the axioms,
the polarised vehicle of the links of a MIX-free derivation, at any placement `Θ` of its
conclusions at pairwise apart addresses, lies in `⟦Θ⟧¹`. By induction on the derivation, as #321's
`LocatedBasis.links_mem`, with `placed_par_of_placed` for ⅋ and `placed_tensor` for ⊗, neither of
which asks (N). -/
theorem links_mem (hax : Ω.AxiomRealised) :
    ∀ {Γ : List Formula} (d : Derivation Γ), d.MixFree →
      ∀ (Θ : Placement), Θ.map Prod.fst = Γ → PlacedApart Θ →
        Ω.placed Θ (oneLinkingVehicle (d.links Θ))
  | _, .ax i, _, Θ, hΘ, h => by
      match Θ, hΘ, h with
      | [(a, u), (b, v)], hΘ, h =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hΘ
        obtain ⟨rfl, rfl⟩ := hΘ
        have hne : u ≠ v := fun e => by
          subst e
          exact (List.pairwise_cons.mp h).1 _ List.mem_cons_self _ (below_self u) (below_self u)
        exact hax i u v hne
  | _, .par (A := A) (B := B) d, hm, Θ, hΘ, h => by
      match Θ, hΘ, h with
      | (C, w) :: Θ, hΘ, h =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        exact placed_par_of_placed (links_mem hax d hm
          ((A, child w .left) :: (B, child w .right) :: Θ) (by simp [hΘ]) h.children)
  | _, .tensor (A := A) (B := B) (Γ := Γ) d₁ d₂, hm, Θ, hΘ, h => by
      match Θ, hΘ, h with
      | (C, w) :: Θ, hΘ, h =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        have h₁ : PlacedApart ((A, child w .left) :: Θ.take Γ.length) :=
          h.child .left A (fun _ => List.mem_of_mem_take) (h.tail.take _)
        have h₂ : PlacedApart ((B, child w .right) :: Θ.drop Γ.length) :=
          h.child .right B (fun _ => List.mem_of_mem_drop) (h.tail.drop _)
        have ih₁ := links_mem hax d₁ hm.1 _ (by simp only [List.map_cons, map_fst_take hΘ]) h₁
        have ih₂ := links_mem hax d₂ hm.2 _ (by simp only [List.map_cons, map_fst_drop hΘ]) h₂
        have h' : PlacedApart ((Formula.tensor A B, w) :: (Θ.take Γ.length ++ Θ.drop Γ.length)) := by
          rw [List.take_append_drop]
          exact h
        have hmem := placed_tensor h' ih₁ ih₂
        rw [List.take_append_drop] at hmem
        exact placed_of_equiv (oneLinkingVehicle_append _ _).symm hmem
  | _, .mix _ _, hm, _, _, _ => hm.elim
  | _, .exch Γ d, hm, Θ, hΘ, h => by
      have p := swapAt_perm Γ.length Θ
      have ih := links_mem hax d hm _ (by rw [map_swapAt, hΘ, swapAt_append]) (h.perm p)
      rw [placed_perm p] at ih
      exact ih

/-- **Soundness for MIX-free derivations, one class**: over a one-class basis that realises the
axioms at every pair of addresses, the polarised vehicle of every MIX-free derivation of `⊢ Γ` lies
in `⟦⊢ Γ⟧¹`. -/
theorem vehicle_mem (hax : Ω.AxiomRealised) {Γ : List Formula} (d : Derivation Γ)
    (hm : d.MixFree) : Ω.sequent Γ d.oneVehicle :=
  Ω.links_mem hax d hm _ (map_fst_rootPlacement Γ 0) (rootPlacement_apart Γ 0)

/-! ## Under (N): #350's statements -/

/-- **Soundness at every placement under (N)**, #350's statement: `links_mem`, which does not use
the `Derivation.ActiveProper` hypothesis. -/
theorem links_mem_of_activeProper (hax : Ω.AxiomRealised) :
    ∀ {Γ : List Formula} (d : Derivation Γ), d.MixFree → d.ActiveProper Ω →
      ∀ (Θ : Placement), Θ.map Prod.fst = Γ → PlacedApart Θ →
        Ω.placed Θ (oneLinkingVehicle (d.links Θ)) :=
  fun d hm _ => Ω.links_mem hax d hm

/-- **Soundness for MIX-free derivations under (N)**, #350's statement: `vehicle_mem`, which does
not use the `Derivation.ActiveProper` hypothesis. -/
theorem vehicle_mem_of_activeProper (hax : Ω.AxiomRealised) {Γ : List Formula} (d : Derivation Γ)
    (hm : d.MixFree) : d.ActiveProper Ω → Ω.sequent Γ d.oneVehicle :=
  fun _ => Ω.vehicle_mem hax d hm

end OneClassBasis

end TranscendentalSyntax.MLL
