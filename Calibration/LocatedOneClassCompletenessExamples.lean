import Calibration.LocatedOneClassPropernessExamples
import TranscendentalSyntax.LocatedOneClassCompleteness

/-!
# One-class completeness on the atom basis: (N) at `X₀ ⅋ X₁`, MIX rejected, atoms not checked

A calibration of `LocatedOneClassCompleteness` (#58, C3, PR 2 of the one-class completeness study).
Everything here is a reconstruction (#58's evidence label 6), counting classes, on the library's
ray-injective execution, which ES2022 Def 2.16 does not ask for, at the stable sites, in #292's
linear universe `𝒰_L`, with #342's `O¹_L` (`OneAt`): not ES2022 Lemma 6.8, Def 6.13 or Thm 6.14 as
printed.

- **The atom basis has atomic tests** (`atomBasis_atomicTests`): `[+s_w(X)] ∈ ⟦Xᵢ⟧¹_w` and
  `[−s_w(X)] ∈ ¬⟦Xᵢ⟧¹_w` are #345's `posAtom_mem` and `negAtom_mem_neg`. So over `atomBasis`
  completeness holds (`OneClassBasis.mem_iff_correctMLL`, with #350's `atomBasis_axiomRealised`),
  and every formula is proper (`atomBasis_proper`).
- **(N) at `X₀ ⅋ X₁`, with a witness** (`par_mem`): the unpolarised link star `[+s_u(X), +s_v(X)]`
  at the two premises' addresses lies in `⟦X₀ ⅋ X₁⟧¹_w`. It is the flipped switching test of
  `X₀^⊥ ⊗ X₁^⊥`, a test of `¬⟦X₀ ⅋ X₁⟧¹`'s negation (`OneClassBasis.tests_dual`), with its empty
  padding removed. This closes #354's open item on (N) over `atomBasis` at this formula, and
  `atomBasis_proper` closes it for every formula.
- **MIX is rejected through completeness** (`mixAxioms_not_mem_of_completeness`): the polarised
  vehicle of #329's `mixAxioms` is not in `⟦⊢ X₀, X₀^⊥, X₁, X₁^⊥⟧¹`, as its structure is not
  `CorrectMLL`. #350's `mixAxioms_not_mem` reached this through the failure of the MIX rule.
- **`AtomicTests` is not automatic** (`unitBasis_not_atomicTests`, `emptyBasis_not_atomicTests`):
  over #354's `unitBasis` the formula `X₀ ⅋ X₀` is not proper, and over its `emptyBasis` the atom
  `X₀` is not, so neither has atomic tests (`OneClassBasis.proper_of_atomicTests`). The empty basis
  still realises the axioms (#354's `emptyBasis_axiomRealised`).
- **The semantics does not check atom indices** (`mistyped_placed`, `mistyped_sequent`): over
  `atomBasis`, the mistyped axiom `[+s_u(X), −s_v(X)]` lies in `⟦X₀⟧¹_u ⅋ ⟦X₁^⊥⟧¹_v`, and at the
  roots in `⟦⊢ X₀, X₁^⊥⟧¹`, since the basis ignores the index. Completeness certifies the skeleton
  and the polarities, as #337's `StrictOne` does; typing comes from `JoinsDual`.

**Not claimed.** That `⟦X₀ ⅋ X₁⟧¹_w` is exactly the one link star (by hand only); a basis that
discriminates atoms and realises the axioms (refuted by hand at one address in the study); that
`AtomicTests` follows from `AxiomRealised` (by hand only, up to degenerate indices); cut, units,
sets of entries.
-/

namespace TranscendentalSyntax.MLL.LocatedOneClassCompletenessExamples

open SourceStellar ProofLikeStructure LocatedOneClassConnectivesExamples
  LocatedOneClassSoundnessExamples LocatedOneClassPropernessExamples DerivationConnectednessExamples

/-! ## The atom basis -/

/-- **`atomBasis` has atomic tests** (#345's `posAtom_mem`, `negAtom_mem_neg`). -/
theorem atomBasis_atomicTests : atomBasis.AtomicTests :=
  fun _ w => ⟨posAtom_mem (.address w), negAtom_mem_neg (.address w)⟩

/-- **Every formula is proper over `atomBasis`.** -/
theorem atomBasis_proper (C : Formula) : atomBasis.Proper C :=
  OneClassBasis.proper_of_atomicTests atomBasis_atomicTests C

/-- **Completeness and soundness over `atomBasis`.** -/
theorem atomBasis_mem_iff {Γ : List Formula} {L : Links} (hne : Γ ≠ []) (hL : IsLinking Γ L)
    (hd : JoinsDual Γ L) :
    atomBasis.sequent Γ (oneLinkingVehicle (orient Γ L)) ↔ (structureOf Γ L).CorrectMLL = true :=
  OneClassBasis.mem_iff_correctMLL atomBasis_axiomRealised atomBasis_atomicTests hne hL hd

/-! ## (N) at `X₀ ⅋ X₁`, with a witness -/

/-- **The unpolarised link star `[+s_{w·l}(X), +s_{w·r}(X)]` lies in `⟦X₀ ⅋ X₁⟧¹_w`** over
`atomBasis`: it is the flipped switching test of `X₀^⊥ ⊗ X₁^⊥`, up to empty padding. -/
theorem par_mem (w : SequentVertex) :
    atomBasis.interp (.par (.atom 0) (.atom 1)) w
      (RawConstellation.ofList [listStar [stableRay true (.address (child w .left)),
        stableRay true (.address (child w .right))]]) := by
  let D : Formula := .tensor (.negAtom 0) (.negAtom 1)
  have hl : negSitesOf D w (.address (child w .left)) := ⟨[.left], 0, rfl, by simp [child]⟩
  have hr : negSitesOf D w (.address (child w .right)) := ⟨[.right], 1, rfl, by simp [child]⟩
  have e : flipAt (negSitesOf D w) (locatedTest (fun _ => false) D w) =
      (RawConstellation.ofList [listStar [stableRay true (.address (child w .left)),
        stableRay true (.address (child w .right))]]).disjointUnion
        ((emptyConstellation signature).disjointUnion (emptyConstellation signature)) := by
    show flipAt _ (locatedTest _ (.tensor (.negAtom 0) (.negAtom 1)) w) = _
    rw [locatedTest_tensor, flipAt_disjointUnion, flipAt_disjointUnion, flipAt_listStar]
    simp only [testRoot, testRest, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      flipRay_stableRay_of_mem hl, flipRay_stableRay_of_mem hr]
    rfl
  have h : atomBasis.tests (Formula.par (.atom 0) (.atom 1)).dual w _ :=
    e ▸ OneClassBasis.flipAt_locatedTest_mem atomBasis_atomicTests (fun _ => false) D w
      (negLeaves_negSitesOf _ _)
  rw [← OneClassBasis.tests_dual]
  exact negOneAt_congr ((RawConstellation.PresentationEquiv.refl _).disjointUnion
    (RawConstellation.disjointUnion_empty_left _) |>.trans
      (RawConstellation.disjointUnion_empty_right _)) h

/-! ## MIX rejected through completeness -/

/-- **`mixAxioms`' polarised vehicle is not in `⟦⊢ X₀, X₀^⊥, X₁, X₁^⊥⟧¹`**, by completeness: its
structure is not `CorrectMLL` (#329's `mixAxioms_not_correctMLL`). -/
theorem mixAxioms_not_mem_of_completeness : ¬ atomBasis.sequent Γmix mixAxioms.oneVehicle :=
  fun h => by
    have h' : atomBasis.sequent Γmix (oneLinkingVehicle (orient Γmix mixAxioms.linking)) := by
      rw [mixAxioms.orient_linking]
      exact h
    have := OneClassBasis.correctMLL_of_mem atomBasis_atomicTests mixAxioms.isLinking
      mixAxioms.joinsDual h'
    rw [mixAxioms_not_correctMLL] at this
    cases this

/-! ## Bases without atomic tests -/

/-- **`unitBasis` has no atomic tests**: `X₀ ⅋ X₀` is not proper there (#354's
`unitBasis_par_not_proper`). -/
theorem unitBasis_not_atomicTests : ¬ unitBasis.AtomicTests := fun h =>
  unitBasis_par_not_proper.2 (OneClassBasis.proper_of_atomicTests h _)

/-- **`emptyBasis` has no atomic tests**: its atoms are not proper (#354's
`emptyBasis_not_proper`), though it realises the axioms. -/
theorem emptyBasis_not_atomicTests : ¬ emptyBasis.AtomicTests := fun h =>
  emptyBasis_not_proper 0 (OneClassBasis.proper_of_atomicTests h _)

/-! ## Atom indices are not checked -/

/-- **The mistyped axiom `[+s_u(X), −s_v(X)]` lies in `⟦X₀⟧¹_u ⅋ ⟦X₁^⊥⟧¹_v`** over `atomBasis`,
which ignores the atom index. -/
theorem mistyped_placed {u v : SequentVertex} (huv : u ≠ v) :
    atomBasis.placed [(.atom 0, u), (.negAtom 1, v)] (oneLinkingVehicle [(u, v)]) := by
  have e : atomBasis.placed [(.atom 0, u), (.negAtom 1, v)] =
      atomBasis.placed [(.atom 0, u), (.negAtom 0, v)] := by
    unfold OneClassBasis.placed
    rw [placedSites_cons, placedSites_cons, placedSites_cons, placedSites_cons]
    rfl
  rw [e]
  exact atomBasis_axiomRealised 0 u v huv

/-- **At the roots: the polarised vehicle of the mistyped linking is in `⟦⊢ X₀, X₁^⊥⟧¹`.** -/
theorem mistyped_sequent :
    atomBasis.sequent [.atom 0, .negAtom 1] (oneLinkingVehicle [((0, []), (1, []))]) :=
  mistyped_placed (u := (0, [])) (v := (1, [])) (by decide)

end TranscendentalSyntax.MLL.LocatedOneClassCompletenessExamples
