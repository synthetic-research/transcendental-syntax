import Probe.R00K3Fam

/-!
# Research probe (#58, C3): the statement of the decomposition of `C(famObj δs, Yγ)`

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

K3's decomposition of the comonoid morphisms from a `⅋` of literals into a literal: every one is
`F(t) ∘ π_j` for exactly one input `j` and one `t ∈ M(δs[j], γ)` (`decompF`,
`DecompositionStatement`). Stated here as a proposition before its proof, so that the general K3
can be written against it.

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **`(j, t) ↦ F(t) ∘ π_j`**, from `Σ j, M(δs[j], γ)` to `C(famObj δs, Yγ)`. -/
noncomputable def decompF (i : Nat) (l : List Nat) (γ : Nat) :
    (Σ j : Fin (i :: l).length, {t : Term signature // InM (i :: l)[j] γ t}) →
      CHom hMGU (famObj hMGU (i :: l)) (literalObj hMGU γ) :=
  fun p => CHom.comp (unaryF hMGU (i :: l)[p.1] γ p.2) (famProj hMGU i l p.1)

/-- **The decomposition** (statement): `decompF` is a bijection, for every nonempty family and every
`γ`. -/
def DecompositionStatement : Prop :=
  ∀ (i : Nat) (l : List Nat) (γ : Nat),
    Function.Injective (decompF hMGU i l γ) ∧ Function.Surjective (decompF hMGU i l γ)

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
