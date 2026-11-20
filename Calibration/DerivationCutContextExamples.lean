import Calibration.LocatedDenotationalCutExamples
import TranscendentalSyntax.DerivationCutContext

/-!
# A derivation-input cut with a non-empty `Δ` over the flip-closed `oneRayBasis`

A calibration of `DerivationCutContext` (#58, C3, after #326's review, section 2). A
reconstruction (#58's evidence label 6), on the library's ray-injective execution, which ES2022
Def 2.16 does not ask for, under `hMGU`, at #294's stable sites, in #292's linear base (counting
classes). `(k, π)` is the address site of the leaf `π` of the conclusion at index `k`.

**The cut.** `A = X₀^⊥ ⊗ X₀`, so `A^⊥ = X₀ ⅋ X₀^⊥`:
- `dP`, a cut-free derivation of `⊢ A, Γ` with `Γ = X₀, X₀^⊥` (two axioms and the tensor);
- `dQ`, a cut-free derivation of `⊢ A^⊥, Δ` with `Δ = X₁, X₁^⊥`: the axiom of `X₀` under a par,
  MIXed with the axiom of `X₁`. `Δ` is non-empty, and one link of `dQ` lies wholly in `Δ`
  (`dQ_links`).

In `⊢ Γ, Δ` at its root indices (`Γ` at `0, 1`, `Δ` at `2, 3`, `A` at `4`, `A^⊥` at `5`),
`Ex(P ⊎ K_A ⊎ Q) ∈ ⟦⊢ X₀, X₀^⊥, X₁, X₁^⊥⟧` (`composite_mem`), by
`LocatedBasis.cut_mem_of_derivations_context_sequent`, over `oneRayBasis` (flip-closed, realising
every atomic axiom).

**What is not claimed.** One instance of the general theorem; no computation of the execution
here, and no comparison with a cut-free normal form. Not cut elimination and not ES2022 Thm 6.12.
-/

namespace TranscendentalSyntax.MLL.DerivationCutContextExamples

open SourceStellar LocatedStructuralCompletenessExamples LocatedDenotationalCutExamples

/-- **The cut formula `A = X₀^⊥ ⊗ X₀`.** -/
abbrev A : Formula := .tensor (.negAtom 0) (.atom 0)

theorem A_dual : A.dual = .par (.atom 0) (.negAtom 0) := rfl

/-- **`Γ = X₀, X₀^⊥`.** -/
abbrev Γ : List Formula := [.atom 0, .negAtom 0]

/-- **`Δ = X₁, X₁^⊥`**, non-empty. -/
abbrev Δ : List Formula := [.atom 1, .negAtom 1]

/-- **The left premise: `⊢ A, Γ`**, two axioms and the tensor. -/
def dP : Derivation (A :: Γ) :=
  Derivation.tensor (Γ := [.atom 0]) (Δ := [.negAtom 0])
    (Derivation.exch [] (A := .atom 0) (B := .negAtom 0) (Δ := []) (.ax 0)) (.ax 0)

/-- **The right premise: `⊢ A^⊥, Δ`**, the axiom of `X₀` under a par, MIXed with the axiom of
`X₁`. -/
def dQ : Derivation (A.dual :: Δ) :=
  Derivation.mix (Γ := [A.dual]) (Δ := Δ) (.par (.ax 0)) (.ax 1)

/-- **`dP` placed with `A` at `4` and `Γ` at `0, 1`**: `(0, ε)–(4, l)` and `(4, r)–(1, ε)`. -/
theorem dP_links : dP.links ((A, (4, [])) :: rootPlacement Γ 0) =
    [((0, []), (4, [.left])), ((4, [.right]), (1, []))] := rfl

/-- **`dQ` placed with `A^⊥` at `5` and `Δ` at `2, 3`**: `(5, l)–(5, r)`, and the link
`(2, ε)–(3, ε)` wholly in `Δ`. -/
theorem dQ_links : dQ.links ((A.dual, (5, [])) :: rootPlacement Δ 2) =
    [((5, [.left]), (5, [.right])), ((2, []), (3, []))] := rfl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The cut lands in `⟦⊢ Γ, Δ⟧`**, by the general theorem over `oneRayBasis`. -/
theorem composite_mem : (oneRayBasis.sequent (Γ ++ Δ)).carrier (rayInjectiveExecutionRaw hMGU
    ((linkingVehicle (dP.links ((A, (4, [])) :: rootPlacement Γ 0))).disjointUnion
      ((cutWiring A 4 5).disjointUnion
        (linkingVehicle (dQ.links ((A.dual, (5, [])) :: rootPlacement Δ 2)))))
    selectStable) :=
  LocatedBasis.cut_mem_of_derivations_context_sequent hMGU oneRayBasis_flipClosed oneRayBasis_axiom
    dP dQ

end TranscendentalSyntax.MLL.DerivationCutContextExamples
