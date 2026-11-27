import Probe.R00MultiCut
import Probe.R00Decomposition
import Probe.R00K3General

/-!
# Research probe (#58, C3): K3, `C(famObj δs, famObj γs) ≅ Fam_×(M)(δs, γs)`

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

K3 for many inputs, unconditionally.
- The multi-link composite (`wiredCut_multi`, `Probe/R00MultiCut.lean`) gives the decomposition
  (`decomposition_of`, `Probe/R00Decomposition.lean`): every comonoid morphism from a `⅋` of
  literals into a literal is `F(t) ∘ π_j` for exactly one input `j` and one `t ∈ M(δs[j], γ)`
  (`decomposition`, `decompF_bijective`).
- With it, `famK3F : FamHom (i :: l) (j :: l') → C(famObj (i :: l), famObj (j :: l'))`
  (`Probe/R00K3General.lean`), the pairing of the `F(t_k) ∘ π_{φ k}`, is a bijection on every
  hom-set (`famK3F_injective`, `famK3F_surjective`), and it preserves identities and composition
  (`famK3F_id`, `famK3F_comp`; `generalK3`). So `famK3F` is a fully faithful functor from
  `Fam_×(M)` on nonempty families onto the full subcategory of `C` on the objects `famObj`.

**Not here.** That `famK3F (φ, t)` is the class of the one constellation `⊎ⱼ [+pⱼ(x),
−q_k(t_k) : φ(k) = j]`: its stars hold several cut leaves, beyond the multi-link composite's
hypotheses, and its admissibility is not proved.

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The decomposition**, unconditionally: `(j, t) ↦ F(t) ∘ π_j` is a bijection onto
`C(famObj (i :: l), Yγ)`. -/
theorem decomposition : DecompositionStatement hMGU :=
  decomposition_of hMGU (wiredCut_multi hMGU)

theorem decompF_bijective (i : Nat) (l : List Nat) (γ : Nat) :
    Function.Injective (decompF hMGU i l γ) ∧ Function.Surjective (decompF hMGU i l γ) :=
  decomposition hMGU i l γ

/-- **`famK3F` is injective on every hom-set**: K3 is faithful. -/
theorem famK3F_injective (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) :
    Function.Injective (famK3F hMGU i l j l') :=
  famK3F_injective_of hMGU (decomposition hMGU) i l j l'

/-- **`famK3F` is surjective on every hom-set**: K3 is full. -/
theorem famK3F_surjective (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) :
    Function.Surjective (famK3F hMGU i l j l') :=
  famK3F_surjective_of hMGU (decomposition hMGU) i l j l'

/-- **K3** (agent K, §4.4): for nonempty families, `famK3F` is a bijection on every hom-set and
preserves identities and composition. -/
theorem generalK3 :
    (∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat),
        Function.Injective (famK3F hMGU i l j l') ∧ Function.Surjective (famK3F hMGU i l j l')) ∧
      (∀ (i : Nat) (l : List Nat),
        famK3F hMGU i l i l (FamHom.id (i :: l)) = CHom.id (famObj hMGU (i :: l))) ∧
      ∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) (m : Nat) (l'' : List Nat)
        (f : FamHom (i :: l) (j :: l')) (g : FamHom (j :: l') (m :: l'')),
        famK3F hMGU i l m l'' (FamHom.comp g f) =
          (famK3F hMGU j l' m l'' g).comp (famK3F hMGU i l j l' f) :=
  generalK3_of hMGU (decomposition hMGU)

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
