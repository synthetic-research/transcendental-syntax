import Probe.R00Composites
import Probe.R00OneStarCut

/-!
# Research probe (#58, C3): K3 on the literals, `C(Yᵢ, Yᵢ′) ≅ M(i, i′)`

**Never merged into main.** Part of the probe of review 29 on the comonoid morphisms and products of
R00, branch `research/c3-r00-products`.

The unary case of K3, unconditionally: `Probe/R00Composites.lean` proves it given the one-star
composite (`OneStarCutStatement`), and `Probe/R00OneStarCut.lean` proves that (`wiredCut_oneStar`).

- `F(t) = [h_t]`, `h_t = [+0(x), −1(t)]`, is a comonoid morphism `Yᵢ → Yᵢ′` for every
  `t ∈ M(i, i′)`: it preserves `ε` and `δ` (`typedClass_presEps`, `typedClass_presDelta`,
  `typedClass_isCMor`).
- Every comonoid morphism `Yᵢ → Yᵢ′` is some `F(t)` (`eq_typedClass_of_isCMor`), and `F` is
  faithful (`typedClass_inj`).
- `F` preserves identities (`typedClass_X`) and composition, by substitution:
  `F(t′) ∘ F(t) = F(t′[t/x])` (`typedClass_comp`).
- So `F : M(i, i′) → C(Yᵢ, Yᵢ′)` is a bijection on hom-sets (`unaryF`, `unaryF_injective`,
  `unaryF_surjective`) that preserves identities and composition: `C` restricted to the `Yᵢ` is
  isomorphic to the category `M` of typed unary terms, composition being substitution.

The labels: [Lean research] for every declaration here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **(M2) for `F(t)`**: `ε_{Yᵢ′} ∘ F(t) = ε_{Yᵢ}`. -/
theorem typedClass_presEps {i i' : Nat} {t : Term signature} (h : InM i i' t) :
    PresEps (literalObj hMGU i) (literalObj hMGU i') (typedClass hMGU h) :=
  typedClass_presEps_of hMGU (wiredCut_oneStar hMGU) h

/-- **(M1) for `F(t)`**: `δ_{Yᵢ′} ∘ F(t) = F(t) ∘₂ (F(t) ∘₁ δ_{Yᵢ})`. -/
theorem typedClass_presDelta {i i' : Nat} {t : Term signature} (h : InM i i' t) :
    PresDelta (literalObj hMGU i) (literalObj hMGU i') (typedClass hMGU h) :=
  typedClass_presDelta_of hMGU (wiredCut_oneStar hMGU) h

/-- **`F(t)` is a comonoid morphism `Yᵢ → Yᵢ′`.** -/
theorem typedClass_isCMor {i i' : Nat} {t : Term signature} (h : InM i i' t) :
    IsCMor (literalObj hMGU i) (literalObj hMGU i') (typedClass hMGU h) :=
  typedClass_isCMor_of hMGU (wiredCut_oneStar hMGU) h

/-- **`F` preserves composition**: composition is substitution, `F(t′) ∘ F(t) = F(t′[t/x])`. -/
theorem typedClass_comp {i i' i'' : Nat} {t t' : Term signature} (h : InM i i' t)
    (h' : InM i' i'' t') :
    (admStar hMGU).ucomp (typedClass hMGU h') (typedClass hMGU h) =
      typedClass hMGU (inM_substX h h') :=
  typedClass_comp_of hMGU (wiredCut_oneStar hMGU) h h'

/-- **Fullness**: every comonoid morphism `Yᵢ → Yᵢ′` is some `F(t)`, `t ∈ M(i, i′)`. -/
theorem eq_typedClass_of_isCMor {i i' : Nat}
    {f : (admStar hMGU).Hom [(admStar hMGU).dual (literalObj hMGU i).carrier,
      (literalObj hMGU i').carrier]}
    (hf : IsCMor (literalObj hMGU i) (literalObj hMGU i') f) :
    ∃ t, ∃ h : InM i i' t, f = typedClass hMGU h :=
  eq_typedClass_of_isCMor_of hMGU (wiredCut_oneStar hMGU) hf

/-- **K3 on the literals**: `F` takes values in the comonoid morphisms, reaches all of them, is
faithful, and preserves identities and composition. -/
theorem unaryK3 :
    (∀ {i i' : Nat} {t : Term signature} (h : InM i i' t),
        IsCMor (literalObj hMGU i) (literalObj hMGU i') (typedClass hMGU h)) ∧
      (∀ {i i' : Nat} (f : (admStar hMGU).Hom [(admStar hMGU).dual (literalObj hMGU i).carrier,
          (literalObj hMGU i').carrier]),
        IsCMor (literalObj hMGU i) (literalObj hMGU i') f →
          ∃ t, ∃ h : InM i i' t, f = typedClass hMGU h) ∧
      (∀ {i i' : Nat} {t t' : Term signature} (h : InM i i' t) (h' : InM i i' t'),
        typedClass hMGU h = typedClass hMGU h' → t = t') ∧
      (∀ i : Nat, typedClass hMGU (inM_X i) = (admStar hMGU).idt (.negAtom i)) ∧
      (∀ {i i' i'' : Nat} {t t' : Term signature} (h : InM i i' t) (h' : InM i' i'' t'),
        (admStar hMGU).ucomp (typedClass hMGU h') (typedClass hMGU h) =
          typedClass hMGU (inM_substX h h')) :=
  unaryK3_of hMGU (wiredCut_oneStar hMGU)

/-- **`F` on a hom-set**: `M(i, i′) → C(Yᵢ, Yᵢ′)`, a typed term to its comonoid morphism. -/
noncomputable def unaryF (i i' : Nat) :
    {t : Term signature // InM i i' t} →
      {f : (admStar hMGU).Hom [(admStar hMGU).dual (literalObj hMGU i).carrier,
        (literalObj hMGU i').carrier] // IsCMor (literalObj hMGU i) (literalObj hMGU i') f} :=
  fun t => ⟨typedClass hMGU t.2, typedClass_isCMor hMGU t.2⟩

/-- **`F` is injective on each hom-set.** -/
theorem unaryF_injective (i i' : Nat) {a b : {t : Term signature // InM i i' t}}
    (e : unaryF hMGU i i' a = unaryF hMGU i i' b) : a = b :=
  Subtype.ext (typedClass_inj hMGU a.2 b.2 (congrArg Subtype.val e))

/-- **`F` is surjective on each hom-set.** -/
theorem unaryF_surjective (i i' : Nat)
    (f : {f : (admStar hMGU).Hom [(admStar hMGU).dual (literalObj hMGU i).carrier,
      (literalObj hMGU i').carrier] // IsCMor (literalObj hMGU i) (literalObj hMGU i') f}) :
    ∃ t, unaryF hMGU i i' t = f := by
  obtain ⟨t, h, e⟩ := eq_typedClass_of_isCMor hMGU f.2
  exact ⟨⟨t, h⟩, Subtype.ext e.symm⟩

/-- **`F` preserves identities and composition on the hom-sets.** -/
theorem unaryF_functor :
    (∀ i : Nat, (unaryF hMGU i i ⟨X, inM_X i⟩).val = (admStar hMGU).idt (.negAtom i)) ∧
      ∀ {i i' i'' : Nat} (a : {t : Term signature // InM i i' t})
        (b : {t : Term signature // InM i' i'' t}),
        (admStar hMGU).ucomp (unaryF hMGU i' i'' b).val (unaryF hMGU i i' a).val =
          (unaryF hMGU i i'' ⟨substX b.1 a.1, inM_substX a.2 b.2⟩).val :=
  ⟨fun i => typedClass_X hMGU i, fun a b => typedClass_comp hMGU a.2 b.2⟩

end TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00
