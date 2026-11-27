import Experiments.LocalisedStellar.Completeness
import Experiments.LocalisedStellar.Examples
import Experiments.LocalisedStellar.EmptySequent
import Experiments.LocalisedStellar.DefectGrading

/-! Verifier E, scratch: (1) the ray-less star at `⊢ []` passes H-PI's only test, `∅`, and its
grade is `(−2, 0)`; (2) a pendant-removed test at `⊢ X₀, X₁, X₀^⊥ ⊗ X₁^⊥` under
`v : X₀ ↦ X₀ ⅋ X₀, X₁ ↦ X₁ ⊗ X₁` is a placed test of `Γ[v]`. -/

open TranscendentalSyntax TranscendentalSyntax.MLL TranscendentalSyntax.SourceStellar
open TranscendentalSyntax.MLL.LocalisedStellar

namespace VerifierE3

#check @emptyStar_mem_sequent_nil

/-- The ray-less star against `∅`, the only test of `⊢ []`: one class, finitely many classes,
bounded support (the model's own orthogonality, so also `⊥₀`). -/
theorem emptyStar_passes :
    ((emptyStar : RawConstellation signature).disjointUnion (emptyConstellation signature)).SingleClass
        selectStable ∧
      ((emptyStar : RawConstellation signature).disjointUnion
        (emptyConstellation signature)).FiniteClasses selectStable := by
  have h := emptyStar_mem_sequent_nil.2 (emptyConstellation signature) rfl
  exact ⟨h.symm.2, h.symm.1.1.2.2⟩

/-- `listDefect [] = −2`. -/
theorem listDefect_nil : listDefect [] = -2 := rfl

/-- `Γ[v]` for `Γ = ⊢ X₀, X₁, X₀^⊥ ⊗ X₁^⊥`, `v : X₀ ↦ ⅋, X₁ ↦ ⊗`. -/
def Gv : List Formula :=
  [.par (.atom 0) (.atom 0), .tensor (.atom 1) (.atom 1),
    .tensor (.tensor (.negAtom 0) (.negAtom 0)) (.par (.negAtom 1) (.negAtom 1))]

/-- `[−(0,[l])(X)] ⊎ ∅`: nothing at `(0,[r])`. -/
def Ta : RawConstellation signature :=
  (oneRay false (.address (child (0, []) .left)) X).disjointUnion (emptyConstellation signature)

theorem Ta_tests : tests (.par (.atom 0) (.atom 0)) (0, []) Ta := by
  have hU : Universe (formulaSites (.par (.atom 0) (.atom 0)) (0, [])) Ta :=
    (oneRay_universe (c := false) (ℓ := .address (child (0, []) .left)) plainTerm_X).of_equiv
      (fun ℓ h => Or.inl h)
      (RawConstellation.disjointUnion_empty_right _).symm
  have hP : PreBehaviour.pretensor
      (tests (.atom 0) (child (0, []) .left)) (tests (.atom 0) (child (0, []) .right)) Ta :=
    ⟨_, _, oneRay_test (i := 0) plainTerm_X (unifiable_X _),
      LocalisedStellarExamples.empty_mem_tests_atom 0 _, rfl⟩
  exact mem_neg_neg hU (mem_neg_neg hU hP)

theorem T_placedTests (ϕ : Switching) :
    placedTests (rootPlacement Gv 0)
      (Ta.disjointUnion ((adaptedTest ϕ (.tensor (.atom 1) (.atom 1)) (1, [])).disjointUnion
        ((adaptedTest ϕ (.tensor (.tensor (.negAtom 0) (.negAtom 0))
          (.par (.negAtom 1) (.negAtom 1))) (2, [])).disjointUnion
            (emptyConstellation signature)))) :=
  ⟨Ta, _, Ta_tests, ⟨_, _, adaptedTest_mem_tests _ _ _,
    ⟨_, _, adaptedTest_mem_tests _ _ _, rfl, rfl⟩, rfl⟩, rfl⟩

end VerifierE3

#print axioms VerifierE3.emptyStar_passes
#print axioms VerifierE3.listDefect_nil
#print axioms VerifierE3.T_placedTests
