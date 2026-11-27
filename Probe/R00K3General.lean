import Probe.R00DecompositionStatement

/-!
# Research probe (#58, C3): K3 for many inputs, given the decomposition

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

K3 for one input (`Probe/R00K3Fam.lean`) extends to nonempty families of inputs,
`C(famObj δs, famObj γs) ≅ Fam_×(M)(δs, γs)`, given the decomposition of the comonoid morphisms
from a `⅋` of literals into a literal: every one is `F(t) ∘ π_j` for exactly one input `j` and one
`t ∈ M(δs[j], γ)` (`decompF`, `DecompositionStatement`, `Probe/R00DecompositionStatement.lean`).
The decomposition is a hypothesis here, not proved: the theorems that use it take it as an
argument `D` and end in `_of`. The rest is categorical, from the products of literals and K3 on
the literals; there is no model computation.

- **`F` on many inputs** (`famK3F`, no decomposition): a hom `f : i :: l → j :: l′` of `Fam_×(M)`
  goes to the comonoid morphism `famObj (i :: l) → famObj (j :: l′)` whose `k`-th projection is
  `F(f.t k) ∘ π_{f.φ k}`, the `decompF` of `(f.φ k, f.t k)` (`famProj_famK3F`). It is the only
  one (`famK3F_eq_iff`), by the products of literals (`famProj_surjective`, `famProj_injective`).
- **Identities** (`famK3F_id`, no decomposition): `πₖ ∘ 1 = πₖ = F(x) ∘ πₖ`, since `F(x) = 1`
  (`unaryF_X`, from `typedClass_X`).
- **Composition** (`famK3F_comp`, no decomposition): on the `k`-th projection,
  `πₖ ∘ F(g) ∘ F(f) = F(g.t k) ∘ π_{g.φ k} ∘ F(f) = F(g.t k) ∘ F(f.t (g.φ k)) ∘ π_{f.φ (g.φ k)}`,
  which is `F((g.t k)[f.t (g.φ k)/x]) ∘ π_{f.φ (g.φ k)} = πₖ ∘ F(g ∘ f)`, by associativity and
  `F(t′) ∘ F(t) = F(t′[t/x])` (`unaryF_comp_unaryF`, from `typedClass_comp`). So `famK3F` is a
  functor from `Fam_×(M)` on the nonempty families to `C`, with `famObj` on the objects.
- **One input** (`famK3F_singleton`, no decomposition): on `[i]`, `famK3F` is `oneInputK3`, as
  `π₀` is the identity of `Yᵢ` (`decompF_singleton`).
- **Bijectivity, given the decomposition** (`famK3F_injective_of`, `famK3F_surjective_of`): two
  homs with the same image have at every output `k` the same `F(f.t k) ∘ π_{f.φ k}`, so the same
  `(f.φ k, f.t k)`, by the injectivity of `decompF`. Conversely, each projection `πₖ ∘ h` of a
  comonoid morphism `h` is some `F(tₖ) ∘ π_{jₖ}`, by the surjectivity of `decompF`; the
  `(jₖ, tₖ)` form a hom of `Fam_×(M)` whose image is `h`, by the uniqueness.
- **The package** (`generalK3_of`): given the decomposition, `famK3F` is a bijection on every
  hom-set and preserves identities and composition. It is a fully faithful functor from `Fam_×(M)`
  on the nonempty families to `C`, onto the full subcategory on the objects `famObj (i :: l)`.

The families are written `i :: l`, so they are nonempty by their shape, as in
`Probe/R00K3Fam.lean`, where the empty family of outputs is shown to fail
(`oneInputK3_nil_fails`). The empty family of inputs fails as well (`famHom_nil_input_fails`):
`FamHom [] (j :: l′)` is empty, as there is no `φ : Fin (j :: l′).length → Fin 0`, while
`C(famObj [], famObj (j :: l′))` is not, `famObj []` being the junk `Y₀`.

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ## K3 on the literals, on `CHom` -/

section Unary

/-- **`F(x)` is the identity**, on `CHom`: `F(x) = 1_{Yᵢ}`. -/
theorem unaryF_X (i : Nat) : unaryF hMGU i i ⟨X, inM_X i⟩ = CHom.id (literalObj hMGU i) :=
  Subtype.ext (typedClass_X hMGU i)

/-- **`F` preserves composition**, on `CHom`: `F(t′) ∘ F(t) = F(t′[t/x])`. -/
theorem unaryF_comp_unaryF {i i' i'' : Nat} (a : {t : Term signature // InM i i' t})
    (b : {t : Term signature // InM i' i'' t}) :
    CHom.comp (unaryF hMGU i' i'' b) (unaryF hMGU i i' a) =
      unaryF hMGU i i'' ⟨substX b.1 a.1, inM_substX a.2 b.2⟩ :=
  Subtype.ext (typedClass_comp hMGU a.2 b.2)

end Unary

/-! ## `F` on many inputs -/

section Functor

/-- **K3 for many inputs, the map**: a hom `f : i :: l → j :: l′` of `Fam_×(M)` goes to the
comonoid morphism `famObj (i :: l) → famObj (j :: l′)` whose `k`-th projection is
`F(f.t k) ∘ π_{f.φ k}`. No decomposition is needed. -/
noncomputable def famK3F (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat)
    (f : FamHom (i :: l) (j :: l')) : CHom hMGU (famObj hMGU (i :: l)) (famObj hMGU (j :: l')) :=
  Classical.choose (famProj_surjective hMGU (famObj hMGU (i :: l)) j l'
    fun k => decompF hMGU i l (j :: l')[k] ⟨f.φ k, ⟨f.t k, f.typed k⟩⟩)

/-- **The projections of `famK3F f`** are the `F(f.t k) ∘ π_{f.φ k}`. -/
theorem famProj_famK3F (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat)
    (f : FamHom (i :: l) (j :: l')) (k : Fin (j :: l').length) :
    (famProj hMGU j l' k).comp (famK3F hMGU i l j l' f) =
      decompF hMGU i l (j :: l')[k] ⟨f.φ k, ⟨f.t k, f.typed k⟩⟩ :=
  congrFun (Classical.choose_spec (famProj_surjective hMGU (famObj hMGU (i :: l)) j l'
    fun k => decompF hMGU i l (j :: l')[k] ⟨f.φ k, ⟨f.t k, f.typed k⟩⟩)) k

/-- **`famK3F f` is the comonoid morphism whose projections are the `F(f.t k) ∘ π_{f.φ k}`**: the
choice in its definition is immaterial. -/
theorem famK3F_eq_iff (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat)
    (f : FamHom (i :: l) (j :: l'))
    (h : CHom hMGU (famObj hMGU (i :: l)) (famObj hMGU (j :: l'))) :
    famK3F hMGU i l j l' f = h ↔
      ∀ k, (famProj hMGU j l' k).comp h =
        decompF hMGU i l (j :: l')[k] ⟨f.φ k, ⟨f.t k, f.typed k⟩⟩ :=
  ⟨fun e k => e ▸ famProj_famK3F hMGU i l j l' f k, fun e =>
    famProj_injective hMGU _ j l'
      (funext fun k => (famProj_famK3F hMGU i l j l' f k).trans (e k).symm)⟩

end Functor

/-! ## Identities, composition and one input -/

section Functoriality

/-- **Identities**: the identity of `i :: l` in `Fam_×(M)` goes to `1_{famObj (i :: l)}`, as
`πₖ ∘ 1 = πₖ = F(x) ∘ πₖ`. -/
theorem famK3F_id (i : Nat) (l : List Nat) :
    famK3F hMGU i l i l (FamHom.id (i :: l)) = CHom.id (famObj hMGU (i :: l)) := by
  refine (famK3F_eq_iff hMGU i l i l _ _).mpr fun k => ?_
  show (famProj hMGU i l k).comp (CHom.id _) =
    CHom.comp (unaryF hMGU (i :: l)[k] (i :: l)[k] ⟨X, inM_X _⟩) (famProj hMGU i l k)
  rw [unaryF_X, CHom.comp_id, CHom.id_comp]

/-- **Composition**: for `f : i :: l → j :: l′` and `g : j :: l′ → m :: l″`, the composite
`g ∘ f` of `Fam_×(M)` goes to `famK3F g ∘ famK3F f`. On the `k`-th projection,
`πₖ ∘ F(g) ∘ F(f) = F(g.t k) ∘ π_{g.φ k} ∘ F(f) = F(g.t k) ∘ F(f.t (g.φ k)) ∘ π_{f.φ (g.φ k)}`,
which is `F((g.t k)[f.t (g.φ k)/x]) ∘ π_{f.φ (g.φ k)}`. -/
theorem famK3F_comp (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) (m : Nat)
    (l'' : List Nat) (f : FamHom (i :: l) (j :: l')) (g : FamHom (j :: l') (m :: l'')) :
    famK3F hMGU i l m l'' (FamHom.comp g f) =
      (famK3F hMGU j l' m l'' g).comp (famK3F hMGU i l j l' f) := by
  refine (famK3F_eq_iff hMGU i l m l'' _ _).mpr fun k => ?_
  rw [CHom.comp_assoc, famProj_famK3F]
  show CHom.comp (CHom.comp (unaryF hMGU (j :: l')[g.φ k] (m :: l'')[k] ⟨g.t k, g.typed k⟩)
      (famProj hMGU j l' (g.φ k))) (famK3F hMGU i l j l' f) = _
  rw [← CHom.comp_assoc, famProj_famK3F]
  show CHom.comp (unaryF hMGU (j :: l')[g.φ k] (m :: l'')[k] ⟨g.t k, g.typed k⟩)
      (CHom.comp (unaryF hMGU (i :: l)[f.φ (g.φ k)] (j :: l')[g.φ k]
        ⟨f.t (g.φ k), f.typed (g.φ k)⟩) (famProj hMGU i l (f.φ (g.φ k)))) = _
  rw [CHom.comp_assoc, unaryF_comp_unaryF]
  rfl

/-- **`decompF` on one input**: `F(t) ∘ π₀ = F(t)`, `π₀` being the identity of `Yᵢ`. -/
theorem decompF_singleton (i γ : Nat) (a : Fin [i].length) (t : Term signature)
    (ht : InM [i][a] γ t) (ht' : InM i γ t) :
    decompF hMGU i [] γ ⟨a, ⟨t, ht⟩⟩ = unaryF hMGU i γ ⟨t, ht'⟩ :=
  match a, ht with
  | ⟨0, _⟩, _ => CHom.comp_id _

/-- **One input**: on `[i]`, `famK3F` is K3 for one input, `oneInputK3`. -/
theorem famK3F_singleton (i j : Nat) (l' : List Nat) (f : FamHom [i] (j :: l')) :
    famK3F hMGU i [] j l' f = oneInputK3 hMGU i j l' f := by
  refine (famK3F_eq_iff hMGU i [] j l' f _).mpr fun k => ?_
  show (famProj hMGU j l' k).comp
      (oneInputF hMGU i j l' fun k => ⟨f.t k, fam_typed_singleton f k⟩) = _
  rw [famProj_oneInputF]
  exact (decompF_singleton hMGU i _ (f.φ k) (f.t k) (f.typed k) (fam_typed_singleton f k)).symm

end Functoriality

/-! ## Bijectivity, given the decomposition -/

section Bijectivity

/-- **Faithfulness, given the decomposition**: two homs of `Fam_×(M)` with the same image have, at
every output `k`, the same `F(f.t k) ∘ π_{f.φ k}`, so the same `(f.φ k, f.t k)`. -/
theorem famK3F_injective_of (D : DecompositionStatement hMGU) (i : Nat) (l : List Nat) (j : Nat)
    (l' : List Nat) : Function.Injective (famK3F hMGU i l j l') := by
  intro f f' e
  have hk : ∀ k : Fin (j :: l').length,
      (⟨f.φ k, ⟨f.t k, f.typed k⟩⟩ : Σ a : Fin (i :: l).length,
        {t : Term signature // InM (i :: l)[a] (j :: l')[k] t}) = ⟨f'.φ k, ⟨f'.t k, f'.typed k⟩⟩ :=
    fun k => (D i l (j :: l')[k]).1 ((famProj_famK3F hMGU i l j l' f k).symm.trans
      ((congrArg (CHom.comp (famProj hMGU j l' k)) e).trans (famProj_famK3F hMGU i l j l' f' k)))
  exact FamHom.ext (funext fun k => congrArg Sigma.fst (hk k))
    (funext fun k => congrArg (fun p => p.2.1) (hk k))

/-- **Fullness, given the decomposition**: every comonoid morphism
`h : famObj (i :: l) → famObj (j :: l′)` is `famK3F f` for a hom `f` of `Fam_×(M)`; at each
output `k`, `(f.φ k, f.t k)` is the decomposition of `πₖ ∘ h`. -/
theorem famK3F_surjective_of (D : DecompositionStatement hMGU) (i : Nat) (l : List Nat) (j : Nat)
    (l' : List Nat) : Function.Surjective (famK3F hMGU i l j l') := by
  intro h
  have hs := fun k : Fin (j :: l').length =>
    (D i l (j :: l')[k]).2 ((famProj hMGU j l' k).comp h)
  refine ⟨⟨fun k => (Classical.choose (hs k)).1, fun k => (Classical.choose (hs k)).2.1,
    fun k => (Classical.choose (hs k)).2.2⟩, (famK3F_eq_iff hMGU i l j l' _ h).mpr fun k => ?_⟩
  exact (Classical.choose_spec (hs k)).symm

end Bijectivity

/-! ## K3 for many inputs -/

/-- **K3 for many inputs, given the decomposition**: on the nonempty families, `famK3F` is a
bijection from the homs `i :: l → j :: l′` of `Fam_×(M)` to the comonoid morphisms
`famObj (i :: l) → famObj (j :: l′)`, and it preserves identities and composition: a fully
faithful functor, `famObj` on the objects. It is characterised by its projections
(`famK3F_eq_iff`); the identities and composition do not need the decomposition. -/
theorem generalK3_of (D : DecompositionStatement hMGU) :
    (∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat),
        Function.Injective (famK3F hMGU i l j l') ∧ Function.Surjective (famK3F hMGU i l j l')) ∧
      (∀ (i : Nat) (l : List Nat),
        famK3F hMGU i l i l (FamHom.id (i :: l)) = CHom.id (famObj hMGU (i :: l))) ∧
      ∀ (i : Nat) (l : List Nat) (j : Nat) (l' : List Nat) (m : Nat) (l'' : List Nat)
        (f : FamHom (i :: l) (j :: l')) (g : FamHom (j :: l') (m :: l'')),
        famK3F hMGU i l m l'' (FamHom.comp g f) =
          (famK3F hMGU j l' m l'' g).comp (famK3F hMGU i l j l' f) :=
  ⟨fun i l j l' => ⟨famK3F_injective_of hMGU D i l j l', famK3F_surjective_of hMGU D i l j l'⟩,
    famK3F_id hMGU, famK3F_comp hMGU⟩

/-! ## The empty family of inputs -/

/-- **Why the inputs are nonempty**: with the junk value `famObj [] = Y₀`, there is no map from
`FamHom [] (j :: l′)`, which is empty, onto `C(Y₀, famObj (j :: l′))`, which has the element
`oneInputK3` of the hom `k ↦ (0, (j :: l′)ₖ·x)` out of `[0]`. -/
theorem famHom_nil_input_fails (j : Nat) (l' : List Nat) :
    ¬ ∃ F : FamHom [] (j :: l') → CHom hMGU (famObj hMGU []) (famObj hMGU (j :: l')),
      Function.Surjective F := by
  rintro ⟨F, hF⟩
  obtain ⟨f, -⟩ := hF (oneInputK3 hMGU 0 j l'
    ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun k => dot (indexTerm (j :: l')[k]) X,
      fun _ => .inr ⟨X, isUnary_X, rfl⟩⟩)
  exact (f.φ ⟨0, Nat.zero_lt_succ _⟩).elim0

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
