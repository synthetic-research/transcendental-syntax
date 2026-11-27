import Experiments.LocalisedStellar.Completeness
import Experiments.LocalisedStellar.Examples

/-! Verifier E, scratch: a non-covering test of `Γ[v']` for `Γ = ⊢ X₀, X₀^⊥` and
`v' : X₀ ↦ X₀ ⅋ X₀` (so `X₀^⊥ ↦ X₀^⊥ ⊗ X₀^⊥`). The test is `[−(0,[r])(X)]` at the first
formula (nothing at `(0,[l])`) and the generic adapted test (one join star) at the second. -/

open TranscendentalSyntax TranscendentalSyntax.MLL TranscendentalSyntax.SourceStellar
open TranscendentalSyntax.MLL.LocalisedStellar

namespace VerifierE

/-- `Γ[v']`. -/
def Gv : List Formula := [.par (.atom 0) (.atom 0), .tensor (.negAtom 0) (.negAtom 0)]

/-- The site `(0,[r])`, the right leaf of `X₀ ⅋ X₀`. -/
def siteAR : StableSite := .address (child (0, []) .right)

/-- `∅ ⊎ [−(0,[r])(X)]`: no ray at `(0,[l])`. -/
def Ta : RawConstellation signature :=
  (emptyConstellation signature).disjointUnion (oneRay false siteAR X)

/-- It is a test of `X₀ ⅋ X₀` at `(0, [])`: the pretensor of `∅ ∈ tests X₀` and the one-ray
test, closed twice under the relative negation. -/
theorem Ta_tests : tests (.par (.atom 0) (.atom 0)) (0, []) Ta := by
  have hU : Universe (formulaSites (.par (.atom 0) (.atom 0)) (0, [])) Ta :=
    (oneRay_universe (c := false) (ℓ := siteAR) plainTerm_X).of_equiv
      (fun ℓ h => Or.inr h)
      (RawConstellation.disjointUnion_empty_left (oneRay false siteAR X)).symm
  have hP : PreBehaviour.pretensor
      (tests (.atom 0) (child (0, []) .left)) (tests (.atom 0) (child (0, []) .right)) Ta :=
    ⟨_, _, LocalisedStellarExamples.empty_mem_tests_atom 0 _,
      oneRay_test (i := 0) plainTerm_X (unifiable_X _), rfl⟩
  exact mem_neg_neg hU (mem_neg_neg hU hP)

/-- The generic adapted test of `X₀^⊥ ⊗ X₀^⊥` at `(1, [])`, for any switching. -/
def Tb : RawConstellation signature := adaptedTest (fun _ => false) (.tensor (.negAtom 0) (.negAtom 0)) (1, [])

/-- `T' = Ta ⊎ (Tb ⊎ ∅)` is a test of the placement `Γ[v']`. -/
theorem T'_placedTests :
    placedTests (rootPlacement Gv 0) (Ta.disjointUnion (Tb.disjointUnion (emptyConstellation signature))) :=
  ⟨Ta, _, Ta_tests, ⟨Tb, _, adaptedTest_mem_tests _ _ _, rfl, rfl⟩, rfl⟩

/-- `Ta` has no ray at the left leaf `(0,[l])`: its only ray is at `(0,[r])`. -/
theorem Ta_rays {k p : Nat} {x : Term signature} (h : Ta.rayRef k p = some x) :
    x = siteRay false siteAR X := by
  rw [Ta, RawConstellation.rayRef_disjointUnion] at h
  split at h
  · rename_i hk
    have := RawConstellation.isSome_of_rayRef h
    simp [emptyConstellation] at this
  · exact (oneRay_rayRef h).2.2

/-- The identity's ray `−(1,[])(x)` is dual to the relocated `+(1,[])(m·X)` for any plain
marker term `m`: the port of a copy of the identity at `(1,[])` stays linkable whatever the
side of the copy. -/
theorem identity_ray_linkable (m : Term signature) (hm : PlainTerm m) :
    Dual selectStable (siteRay false (.address (1, [])) (.var 0))
      (siteRay true (.address (1, [])) (dot m X)) :=
  (dual_siteRay_iff (.var 0) (plainTerm_dot hm plainTerm_X)).mpr
    ⟨rfl, rfl, ⟨fun _ => dot m X, fun x => .var x, by rw [Term.subst_var]; rfl⟩⟩

end VerifierE

#print axioms VerifierE.T'_placedTests
#print axioms VerifierE.Ta_rays
#print axioms VerifierE.identity_ray_linkable
