import Calibration.LocatedOneClassSoundnessExamples
import TranscendentalSyntax.LocatedOneClassProperness

/-!
# (N) does not pass to ⅋, and soundness does not need it

A calibration of `LocatedOneClassProperness` (#58, C3), after #350's one-class located semantics
`⟦⊢ Γ⟧¹`. Everything here is a reconstruction (#58's evidence label 6), counting classes, on the
library's ray-injective execution, which ES2022 Def 2.16 does not ask for, at the stable sites, in
#292's linear base: not ES2022 Def 6.13 or Thms 6.12 and 6.14 as printed.

- **A star with only uncoloured rays is alone in its class** (`not_singleClass_of_isolated`): in
  the linear base the classes are the components (`RawConstellation.AtMostOnePartner.singleClass_iff`),
  and nothing reaches such a star. So nothing meets two blank stars (`not_oneAt_blank_blank`).
- **(N) does not pass to ⅋** (`unitBasis_par_not_proper`): over the basis
  `⟦Xᵢ⟧¹_w = {∅}^⊥⊥` (`unitBasis`), `∅ ∈ ⟦Xᵢ⟧¹` and `[X] ∈ ¬⟦Xᵢ⟧¹`, so atoms are proper
  (`unitBasis_proper`), and `⟦Xᵢ ⅋ Xⱼ⟧¹` is empty at every address (`unitBasis_par_empty`), as
  `[X] ⊎ [X]` is one of its tests.
- **(N) does not hold of derivations in general, and soundness does not need it**: the empty basis
  (`emptyBasis`, `⟦Xᵢ⟧¹ = ∅`, the negation of the whole of `𝒰`) realises the axioms vacuously
  (`emptyBasis_axiomRealised`) and its atoms are not proper (`emptyBasis_not_proper`). The
  derivation `axPar` of `⊢ X₀ ⅋ X₀^⊥` is not `ActiveProper` there (`axPar_not_activeProper`), so
  #350's form under (N), `vehicle_mem_of_activeProper`, does not apply, and its polarised vehicle
  lies in `⟦⊢ X₀ ⅋ X₀^⊥⟧¹` by `vehicle_mem` (`axPar_mem`).

**Not claimed.** Properness of compound formulas over #350's atom basis (proved in
`LocatedOneClassCompletenessExamples`, where `unitBasis` and `emptyBasis` are shown to lack atomic
tests); whether `unitBasis` realises the axioms; discrimination of atoms by these bases (both ignore
the atom index); the completeness half (in `LocatedOneClassCompleteness`); cut, units, the flip.
-/

namespace TranscendentalSyntax.MLL.LocatedOneClassPropernessExamples

open SourceStellar LocatedOneClassSoundnessExamples

/-! ## A star with no selected ray is alone in its class -/

/-- **A star with only uncoloured rays and another star make two classes**, in the linear base:
the classes are the components (`RawConstellation.AtMostOnePartner.singleClass_iff`), and nothing
is linked to the first star. -/
theorem not_singleClass_of_isolated {L : StableSite → Prop} {Φ : RawConstellation signature}
    (hl : stableLocations.LinearAt selectStable L Φ) {i j : Nat} (hi : (Φ i).isSome)
    (hj : (Φ j).isSome) (hij : i ≠ j) (hiso : ∀ t x, Φ.rayRef i t = some x → x = .var 0) :
    ¬ Φ.SingleClass selectStable := fun h => by
  obtain ⟨⟨N, hN⟩, hone, -⟩ := hl.1
  have hlink : Φ.RenamingLinked selectStable := Locations.LocatedAt.renamingLinked hl.2
  have hac := hone.dependencyAcyclic_of_singleClass hN hlink h
  obtain ⟨-, hr⟩ := (hone.singleClass_iff hN hlink hac).mp h
  have key : ∀ k, Φ.LinkReach selectStable i k → k = i := by
    intro k hk
    induction hk with
    | refl => rfl
    | tail _ hl ih =>
        subst ih
        obtain ⟨r, _, hd⟩ := hl
        exact absurd (hiso _ _ r.rayRef_eq ▸ hd.1) (not_selected_var 0)
  exact hij (key j (hr ⟨i, hi⟩ ⟨j, hj⟩)).symm

/-- **Nothing meets two blank stars under `O¹`.** -/
theorem not_oneAt_blank_blank {L : StableSite → Prop} {V : RawConstellation signature} :
    ¬ OneAt L (blank.disjointUnion blank) V := fun h =>
  not_singleClass_of_isolated (i := 0) (j := 2) h.1 rfl rfl (by decide) (fun t x hx => by
    simp [RawConstellation.rayRef_disjointUnion] at hx
    exact blank_rayRef hx) h.2

/-! ## (N) is not automatic, and soundness does not need it -/

/-- `O¹_L` meets no member of `𝒰_L`'s whole universe: it would meet both `∅` and `[X]`. -/
theorem negOneAt_universeAt_empty (L : StableSite → Prop) (x : RawConstellation signature) :
    ¬ negOneAt L (stableLocations.UniverseAt selectStable linearBase L) x := fun hx =>
  not_oneAt_blank (g := emptyConstellation signature) (hx.2 _ (emptyConstellation_universeAt L))
    (oneAt_of_equiv ((RawConstellation.disjointUnion_empty_right _).symm.disjointUnion (.refl x))
      (hx.2 _ blank_oneClass.1))

/-- **The empty basis**: `⟦Xᵢ⟧¹_w = ∅`, the negation of the whole of `𝒰` at `w`. -/
def emptyBasis : OneClassBasis where
  behaviour _ _ := fun _ => False
  isBehaviour _ w := ⟨stableLocations.UniverseAt selectStable linearBase (addressSite w),
    fun _ h => h, funext fun x => propext ⟨False.elim, negOneAt_universeAt_empty _ x⟩⟩

/-- **Its atoms are not proper.** -/
theorem emptyBasis_not_proper (i : Nat) : ¬ emptyBasis.Proper (.atom i) := fun h =>
  ((h ((0 : Nat), ([] : List Branch))).1).elim fun _ h => h

/-- **It realises the axioms**, vacuously: `⟦Xᵢ^⊥⟧¹_v` is all of `𝒰` at `v`, so it has no test. -/
theorem emptyBasis_axiomRealised : emptyBasis.AxiomRealised := fun i u v huv => by
  refine ⟨(atomBasis_axiomRealised i u v huv).1, ?_⟩
  rintro _ ⟨_, _, -, ⟨b', _, hb', -, rfl⟩, rfl⟩
  exact (negOneAt_universeAt_empty _ b' ⟨hb'.1, fun x hx => hb'.2 x ⟨hx, fun _ h => h.elim⟩⟩).elim

/-- **`⊢ X₀ ⅋ X₀^⊥`**, the axiom followed by ⅋. -/
def axPar : Derivation [.par (.atom 0) (.negAtom 0)] := .par (.ax 0)

/-- **Over the empty basis, `axPar` is not `ActiveProper`**, so #350's form under (N),
`vehicle_mem_of_activeProper`, does not apply. -/
theorem axPar_not_activeProper : ¬ axPar.ActiveProper emptyBasis :=
  fun h => emptyBasis_not_proper 0 h.1

/-- **Its polarised vehicle still lies in `⟦⊢ X₀ ⅋ X₀^⊥⟧¹`**, by `vehicle_mem`. -/
theorem axPar_mem : emptyBasis.sequent [.par (.atom 0) (.negAtom 0)] axPar.oneVehicle :=
  emptyBasis.vehicle_mem emptyBasis_axiomRealised axPar trivial

/-! ## (N) does not pass to ⅋ -/

/-- **The unit basis**: `⟦Xᵢ⟧¹_w = {∅}^⊥⊥` at `w`'s address site. -/
def unitBasis : OneClassBasis where
  behaviour _ w := negOneAt (addressSite w) (negOneAt (addressSite w) (· = emptyConstellation _))
  isBehaviour _ _ := isOneBehaviourAt_negOneAt fun _ h => h.1

/-- `[X]` is a test of `⟦Xᵢ⟧¹` there: `∅ ⊎ [X]` has one class. -/
theorem blank_tests (i : Nat) (w : SequentVertex) : unitBasis.tests (.atom i) w blank := by
  show negOneAt (addressSite w) (negOneAt (addressSite w) (negOneAt (addressSite w) _)) blank
  rw [negOneAt_negOneAt (isOneBehaviourAt_negOneAt fun _ h => h ▸ emptyConstellation_universeAt _)]
  have e := (RawConstellation.disjointUnion_empty_left (blank : RawConstellation signature)).symm
  have hb := blank_oneClass (L := addressSite w)
  exact ⟨hb.1, fun _ h => h ▸ ⟨linearAt_of_presentationEquiv e hb.1,
    RawConstellation.SingleClass.of_presentationEquiv e hb.2⟩⟩

/-- **Its atoms are proper**: `∅ ∈ ⟦Xᵢ⟧¹` and `[X] ∈ ¬⟦Xᵢ⟧¹`. -/
theorem unitBasis_proper (i : Nat) : unitBasis.Proper (.atom i) := fun w =>
  ⟨⟨_, PreBehaviour.subset_biorthogonalIn (fun _ _ => oneAt_symm)
      (fun _ h => h ▸ emptyConstellation_universeAt _) _ rfl⟩, ⟨_, blank_tests i w⟩⟩

/-- **`⟦Xᵢ ⅋ Xⱼ⟧¹` is empty there**: `[X] ⊎ [X]` is a test of it, and nothing meets two blank
stars (`not_oneAt_blank_blank`). So `Proper A` and `Proper B` do not give `Proper (A ⅋ B)`. -/
theorem unitBasis_par_empty (i j : Nat) (w : SequentVertex) (V : RawConstellation signature) :
    ¬ unitBasis.interp (.par (.atom i) (.atom j)) w V := fun hV =>
  not_oneAt_blank_blank (hV.2 _ (pretensor_subset_tensorOneAt (formulaSites_apart _ _ w)
    (fun _ h => h.1) (fun _ h => h.1) _ ⟨_, _, blank_tests i _, blank_tests j _, rfl⟩))

/-- **Properness of ⅋ fails**: over `unitBasis`, `X₀` is proper and `X₀ ⅋ X₀` is not. -/
theorem unitBasis_par_not_proper :
    unitBasis.Proper (.atom 0) ∧ ¬ unitBasis.Proper (.par (.atom 0) (.atom 0)) :=
  ⟨unitBasis_proper 0, fun h => by
    obtain ⟨V, hV⟩ := (h ((0 : Nat), ([] : List Branch))).1
    exact unitBasis_par_empty 0 0 _ V hV⟩

end TranscendentalSyntax.MLL.LocatedOneClassPropernessExamples
