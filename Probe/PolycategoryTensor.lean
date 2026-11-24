import Probe.PolycategoryLaws

/-!
# Probe (research only, #58 C3): the tensor and the par are a tensor and a cotensor (P4)

Track P, stage P4. The notions are those of Shulman (arXiv 1806.06082, Definition 2.9), read
entries-only, as in `Probe/PolycategoryLaws.lean`: a polyarrow `Γ → Δ` is an arrow over `Γ^⊥, Δ`.
- **A tensor of `A` and `B`** (`IsTensor`) is a colour `P` with an arrow `t` over `P, A^⊥, B^⊥` (in
  the source, `(A, B) → (A ⊠ B)`), such that the composition with `t`, from the arrows over `P^⊥, Λ`
  to those over `A^⊥, B^⊥, Λ` (the precomposition `P(Γ, A ⊠ B; Δ) → P(Γ, A, B; Δ)`), is injective
  and surjective, up to the equality of arrows, for every `Λ`.
- **A cotensor** (`IsCotensor`) has an arrow over `P^⊥, A, B`, and composition with it goes from the
  arrows over `P, Λ` to those over `A, B, Λ`. It is a tensor of the duals (`isCotensor_iff`).

For any model of the laws, as the bijection is a composition, that it is natural in the other
entries is (A1) (`IsTensor.natural`), and in the names (EQ) (`IsTensor.natural_rename`). It does not
matter at which names it is stated (`IsTensor.rename`).

**The admissible arrows.** `C ⊗ D` is a tensor of `C` and `D`, and `C ⅋ D` a cotensor, at any apart
addresses (`tensorArrow_isTensor`, `tensorArrow_isCotensor`). The arrow is the wires of `C` side by
side with those of `D` (`tensorArrow`). At the children of an address it is the canonical identity
of `C ⊗ D`, with its dual end read over `C^⊥, D^⊥` (`tensorWires_isAdmissibleArrow`): by M0 an arrow
over `(C ⊗ D)^⊥` at `x` is an arrow over `C^⊥, D^⊥` at the children of `x` (`isArrow_par_iff`,
`isAdmissibleArrow_par_iff`). There is no other ingredient than M0 and the unit law: the cut of a
tensor with a par (P1) is not used.

**The bijection, for the arrows that are admissible at the entries concerned.** Nothing is asked at
the other entries `Λ`.
- An arrow over `(C ⊗ D)^⊥, Λ` that is admissible at `(C ⊗ D)^⊥`, cut with the tensor's wires, is
  the arrow relocated, **up to presentation** (`tensorWires_comp`, by (U2)).
- So the composition is injective on these arrows (`tensorWires_comp_injective`), and surjective
  onto the arrows over `C^⊥, D^⊥, Λ` that are admissible at `C^⊥` and at `D^⊥`
  (`tensorWires_comp_surjective`, up to presentation: the inverse is the relocation back).
- At an entry of `Λ` the composite is admissible exactly when the arrow is
  (`tensorWires_comp_admissibleAt_iff`). So the bijection restricts to the admissible arrows.

**Without admissibility at the entry.** The equality of M0 is for all arrows: over `C^⊥, D^⊥, Λ` at
the children of `x`, and over `(C ⊗ D)^⊥, Λ` at `x`, they are the same constellations, and a cut
along an entry of `Λ` is the same operation on them. But this bijection is not the composition with
the tensor's wires:
- the composite of an arrow with the wires is the relocated arrow **if and only if** the arrow is
  admissible at `(C ⊗ D)^⊥` (`tensorWires_comp_iff`);
- the composite of every arrow is admissible at `C^⊥` and at `D^⊥` (`tensorWires_comp_admissible`):
  the composition completes these entries. An arrow has the composite of exactly one arrow that is
  admissible at the entry (`tensorWires_comp_completion`);
- on all arrows the composition is neither injective nor surjective
  (`Probe/PolycategoryExamples.lean`).

`hMGU` appears where a composite or M0 does. **Not claimed:** units of the tensor, which do not
exist in this MLL; that an admissible arrow comes from a derivation. Scope: the localised stellar
model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open CyclicOperadLaws (disjoint_of_snd_sublist)
open LocalisedStellar.CutWiring (etaWires relocate_etaWires)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves apart_comm apart_of_index)
open ProbeFrozenCut (placed_perm placedApart_perm placedApart_of_snd_sublist AdmissibleAt
  admissibleAt_iff_leafSign admissibleAt_plainSite admissibleAt_relocate wiredCut exists_moves
  relocate_back)

/-! ## Tensors and cotensors, abstractly -/

section Abstract

variable {Colour Name Arr Ren : Type}

/-- **A tensor of the colours `A` and `B`** (Shulman, Definition 2.9, entries only): a colour `P`
and an arrow `t` over `P` and the duals of `A` and `B`, such that the composition with it, from the
arrows over `dual P, Λ` to those over `dual A, dual B, Λ`, is injective and surjective, up to the
equality of arrows, for every `Λ`. -/
structure IsTensor (D : CyclicOperadData Colour Name Arr Ren) (A B P : Colour) (a b p : Name)
    (t : Arr) : Prop where
  over : D.Over [(P, p), (D.dual A, a), (D.dual B, b)] t
  injective : ∀ {v Λ h h'},
    D.Disjoint ((P, p) :: (D.dual P, v) :: (D.dual A, a) :: (D.dual B, b) :: Λ) →
    D.Over ((D.dual P, v) :: Λ) h → D.Over ((D.dual P, v) :: Λ) h' →
      D.Same (D.comp P p v t h) (D.comp P p v t h') → D.Same h h'
  surjective : ∀ {v Λ k},
    D.Disjoint ((P, p) :: (D.dual P, v) :: (D.dual A, a) :: (D.dual B, b) :: Λ) →
    D.Over ((D.dual A, a) :: (D.dual B, b) :: Λ) k →
      ∃ h, D.Over ((D.dual P, v) :: Λ) h ∧ D.Same (D.comp P p v t h) k

/-- **A cotensor of `A` and `B`**: an arrow `t` over `dual P` and `A` and `B`, such that the
composition with it, from the arrows over `P, Λ` to those over `A, B, Λ`, is injective and
surjective. -/
structure IsCotensor (D : CyclicOperadData Colour Name Arr Ren) (A B P : Colour) (a b p : Name)
    (t : Arr) : Prop where
  over : D.Over [(D.dual P, p), (A, a), (B, b)] t
  injective : ∀ {v Λ h h'}, D.Disjoint ((D.dual P, p) :: (P, v) :: (A, a) :: (B, b) :: Λ) →
    D.Over ((P, v) :: Λ) h → D.Over ((P, v) :: Λ) h' →
      D.Same (D.comp (D.dual P) p v t h) (D.comp (D.dual P) p v t h') → D.Same h h'
  surjective : ∀ {v Λ k}, D.Disjoint ((D.dual P, p) :: (P, v) :: (A, a) :: (B, b) :: Λ) →
    D.Over ((A, a) :: (B, b) :: Λ) k →
      ∃ h, D.Over ((P, v) :: Λ) h ∧ D.Same (D.comp (D.dual P) p v t h) k

variable {D : CyclicOperadData Colour Name Arr Ren} (L : CyclicOperadLaws D) {A B C P : Colour}
  {a b p a' b' p' v v' u z : Name} {Λ Ξ : List (Colour × Name)} {t g h : Arr} {ρ τ σ : Ren}

include L

/-- **A cotensor is a tensor of the duals.** -/
theorem isCotensor_iff :
    IsCotensor D A B P a b p t ↔ IsTensor D (D.dual A) (D.dual B) (D.dual P) a b p t := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [L.dual_dual, L.dual_dual]
      exact h₁
    · intro v Λ h h'
      rw [L.dual_dual, L.dual_dual, L.dual_dual]
      exact h₂
    · intro v Λ k
      rw [L.dual_dual, L.dual_dual, L.dual_dual]
      exact h₃
  · rintro ⟨h₁, h₂, h₃⟩
    rw [L.dual_dual, L.dual_dual] at h₁
    simp only [L.dual_dual] at h₂ h₃
    exact ⟨h₁, h₂, h₃⟩

/-- **The composition with a tensor's arrow is an arrow over the duals.** -/
theorem IsTensor.comp_over (T : IsTensor D A B P a b p t)
    (hap : D.Disjoint ((P, p) :: (D.dual P, v) :: (D.dual A, a) :: (D.dual B, b) :: Λ))
    (hh : D.Over ((D.dual P, v) :: Λ) h) :
    D.Over ((D.dual A, a) :: (D.dual B, b) :: Λ) (D.comp P p v t h) :=
  L.comp_over (Γ := [(D.dual A, a), (D.dual B, b)]) hap T.over hh

/-- **The bijection is natural in the other entries**: it commutes with the composition with any
arrow, along any entry of `Λ`. This is (A1), as the bijection is a composition. -/
theorem IsTensor.natural (T : IsTensor D A B P a b p t)
    (hap : D.Disjoint ((P, p) :: (D.dual P, v) :: (C, u) :: (D.dual C, z) ::
      ([(D.dual A, a), (D.dual B, b)] ++ (Λ ++ Ξ))))
    (hh : D.Over ((D.dual P, v) :: (C, u) :: Λ) h) (hg : D.Over ((D.dual C, z) :: Ξ) g) :
    D.Same (D.comp C u z (D.comp P p v t h) g) (D.comp P p v t (D.comp C u z h g)) :=
  L.assoc hap T.over hh hg

/-- **And in the names**: it commutes with renaming. This is (EQ). -/
theorem IsTensor.natural_rename (T : IsTensor D A B P a b p t)
    (hap : D.Disjoint ((P, p) :: (D.dual P, v) :: (D.dual A, a) :: (D.dual B, b) :: Λ))
    (hap' : D.Disjoint ((P, p') :: (D.dual P, v') :: (D.dual A, a') :: (D.dual B, b') :: Ξ))
    (hh : D.Over ((D.dual P, v) :: Λ) h)
    (hρ : D.Moves ρ [(P, p), (D.dual A, a), (D.dual B, b)]
      [(P, p'), (D.dual A, a'), (D.dual B, b')])
    (hτ : D.Moves τ ((D.dual P, v) :: Λ) ((D.dual P, v') :: Ξ))
    (hσ : D.Moves σ ((D.dual A, a) :: (D.dual B, b) :: Λ)
      ((D.dual A, a') :: (D.dual B, b') :: Ξ)) :
    D.Same (D.comp P p' v' (D.rename ρ t) (D.rename τ h)) (D.rename σ (D.comp P p v t h)) :=
  L.equivariance (Γ := [(D.dual A, a), (D.dual B, b)])
    (Γ' := [(D.dual A, a'), (D.dual B, b')]) hap hap' T.over hh hρ hτ hσ

/-- **Being a tensor's arrow respects the equality.** -/
theorem IsTensor.congr {t t' : Arr} (e : D.Same t t') (T : IsTensor D A B P a b p t) :
    IsTensor D A B P a b p t' where
  over := (L.over_congr e).mp T.over
  injective hap hh hh' e' := T.injective hap hh hh'
    (L.trans (L.comp_congr e (L.refl _)) (L.trans e' (L.comp_congr (L.symm e) (L.refl _))))
  surjective hap hk := by
    obtain ⟨h, hh, e'⟩ := T.surjective hap hk
    exact ⟨h, hh, L.trans (L.comp_congr (L.symm e) (L.refl _)) e'⟩

/-- **A fresh copy of the other entries**, apart from the entries of the tensor's arrow. -/
theorem IsTensor.exists_fresh_copy (T : IsTensor D A B P a b p t) (l : List Colour) :
    ∃ v₀ Λ₀, Λ₀.map Prod.fst = l ∧
      D.Disjoint ((P, p) :: (D.dual P, v₀) :: (D.dual A, a) :: (D.dual B, b) :: Λ₀) := by
  obtain ⟨Ξ, hΞ, hd⟩ := L.exists_fresh (D.dual P :: l) (L.over_disjoint T.over)
  match Ξ, hΞ with
  | (E, v₀) :: Λ₀, hΞ =>
    simp only [List.map_cons, List.cons.injEq] at hΞ
    obtain ⟨rfl, hΛ₀⟩ := hΞ
    refine ⟨v₀, Λ₀, hΛ₀, L.disjoint_perm (.cons _ ?_) hd⟩
    exact (List.perm_middle (a := (D.dual P, v₀)) (l₁ := [(D.dual A, a), (D.dual B, b)])
      (l₂ := Λ₀))

/-- **A tensor's arrow, renamed, is a tensor's arrow**: so it does not matter at which names the
bijection is stated. -/
theorem IsTensor.rename (T : IsTensor D A B P a b p t)
    (hρ : D.Moves ρ [(P, p), (D.dual A, a), (D.dual B, b)]
      [(P, p'), (D.dual A, a'), (D.dual B, b')]) :
    IsTensor D A B P a' b' p' (D.rename ρ t) := by
  -- a copy of the other entries that is apart from the old names, and the renamings to and fro
  have key : ∀ {v : Name} {Λ : List (Colour × Name)},
      D.Disjoint ((P, p') :: (D.dual P, v) :: (D.dual A, a') :: (D.dual B, b') :: Λ) →
      ∃ v₀ Λ₀ τ τ' σ σ', D.Disjoint ((P, p) :: (D.dual P, v₀) :: (D.dual A, a) ::
          (D.dual B, b) :: Λ₀) ∧
        D.Moves τ ((D.dual P, v₀) :: Λ₀) ((D.dual P, v) :: Λ) ∧
        D.Moves τ' ((D.dual P, v) :: Λ) ((D.dual P, v₀) :: Λ₀) ∧
        D.Moves σ ((D.dual A, a) :: (D.dual B, b) :: Λ₀)
          ((D.dual A, a') :: (D.dual B, b') :: Λ) ∧
        D.Moves σ' ((D.dual A, a') :: (D.dual B, b') :: Λ)
          ((D.dual A, a) :: (D.dual B, b) :: Λ₀) := by
    intro v Λ hap'
    obtain ⟨v₀, Λ₀, hΛ, hap⟩ := IsTensor.exists_fresh_copy L T (Λ.map Prod.fst)
    have d₁ : D.Disjoint ((D.dual P, v₀) :: Λ₀) :=
      disjoint_of_snd_sublist (by
        simp only [List.map_cons]
        exact .cons _ (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _))))) hap
    have d₂ : D.Disjoint ((D.dual P, v) :: Λ) :=
      disjoint_of_snd_sublist (by
        simp only [List.map_cons]
        exact .cons _ (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _))))) hap'
    have d₃ : D.Disjoint ((D.dual A, a) :: (D.dual B, b) :: Λ₀) :=
      disjoint_of_snd_sublist (by
        simp only [List.map_cons]
        exact .cons _ (.cons _ (List.Sublist.refl _))) hap
    have d₄ : D.Disjoint ((D.dual A, a') :: (D.dual B, b') :: Λ) :=
      disjoint_of_snd_sublist (by
        simp only [List.map_cons]
        exact .cons _ (.cons _ (List.Sublist.refl _))) hap'
    obtain ⟨τ, hτ⟩ := L.exists_moves (by simp only [List.map_cons, hΛ]) d₁ d₂
    obtain ⟨τ', hτ'⟩ := L.exists_moves (by simp only [List.map_cons, hΛ]) d₂ d₁
    obtain ⟨σ, hσ⟩ := L.exists_moves (by simp only [List.map_cons, hΛ]) d₃ d₄
    obtain ⟨σ', hσ'⟩ := L.exists_moves (by simp only [List.map_cons, hΛ]) d₄ d₃
    exact ⟨v₀, Λ₀, τ, τ', σ, σ', hap, hτ, hτ', hσ, hσ'⟩
  refine ⟨L.rename_over hρ T.over, ?_, ?_⟩
  · intro v Λ h h' hap' hh hh' e
    obtain ⟨v₀, Λ₀, τ, τ', σ, σ', hap, hτ, hτ', hσ, hσ'⟩ := key hap'
    have h₀ := L.rename_over hτ' hh
    have h₀' := L.rename_over hτ' hh'
    -- the two composites, as renamed composites of the copies
    have n := IsTensor.natural_rename L T hap hap' h₀ hρ hτ hσ
    have n' := IsTensor.natural_rename L T hap hap' h₀' hρ hτ hσ
    have b₁ := L.comp_congr (A := P) (w := p') (v := v) (L.refl (D.rename ρ t))
      (L.rename_back hτ' hτ hh)
    have b₁' := L.comp_congr (A := P) (w := p') (v := v) (L.refl (D.rename ρ t))
      (L.rename_back hτ' hτ hh')
    have e₁ : D.Same (D.rename σ (D.comp P p v₀ t (D.rename τ' h)))
        (D.rename σ (D.comp P p v₀ t (D.rename τ' h'))) :=
      L.trans (L.trans (L.symm n) (L.trans b₁ (L.trans e (L.symm b₁')))) n'
    have c := IsTensor.comp_over L T hap h₀
    have c' := IsTensor.comp_over L T hap h₀'
    have e₂ : D.Same (D.comp P p v₀ t (D.rename τ' h)) (D.comp P p v₀ t (D.rename τ' h')) :=
      L.trans (L.symm (L.rename_back hσ hσ' c))
        (L.trans (L.rename_congr e₁) (L.rename_back hσ hσ' c'))
    have e₃ := T.injective hap h₀ h₀' e₂
    exact L.trans (L.symm (L.rename_back hτ' hτ hh))
      (L.trans (L.rename_congr e₃) (L.rename_back hτ' hτ hh'))
  · intro v Λ k hap' hk
    obtain ⟨v₀, Λ₀, τ, τ', σ, σ', hap, hτ, hτ', hσ, hσ'⟩ := key hap'
    obtain ⟨h, hh, e⟩ := T.surjective hap (L.rename_over hσ' hk)
    exact ⟨D.rename τ h, L.rename_over hτ hh,
      L.trans (IsTensor.natural_rename L T hap hap' hh hρ hτ hσ)
        (L.trans (L.rename_congr e) (L.rename_back hσ' hσ hk))⟩

end Abstract

/-! ## The par and the tensor of the model -/

section Connectives

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {C D : Formula} {w : SequentVertex} {Γ : Placement} {Φ : RawConstellation signature}

/-- **Admissibility at a par is admissibility at its two premises.** -/
theorem admissibleAt_par_iff : AdmissibleAt (.par C D) w Φ ↔
    AdmissibleAt C (child w .left) Φ ∧ AdmissibleAt D (child w .right) Φ := by
  rw [admissibleAt_iff_leafSign, admissibleAt_iff_leafSign, admissibleAt_iff_leafSign]
  constructor
  · intro h
    exact ⟨fun ℓ hℓ s => by rw [h ℓ (Or.inl hℓ) s, (leafSign_left (D := D) hℓ).2],
      fun ℓ hℓ s => by rw [h ℓ (Or.inr hℓ) s, (leafSign_right (C := C) hℓ).2]⟩
  · rintro ⟨h₁, h₂⟩ ℓ (hℓ | hℓ) s
    · rw [h₁ ℓ hℓ s, (leafSign_left (D := D) hℓ).2]
    · rw [h₂ ℓ hℓ s, (leafSign_right (C := C) hℓ).2]

/-- **And at a tensor.** -/
theorem admissibleAt_tensor_iff : AdmissibleAt (.tensor C D) w Φ ↔
    AdmissibleAt C (child w .left) Φ ∧ AdmissibleAt D (child w .right) Φ := by
  rw [admissibleAt_iff_leafSign, admissibleAt_iff_leafSign, admissibleAt_iff_leafSign]
  constructor
  · intro h
    exact ⟨fun ℓ hℓ s => by rw [h ℓ (Or.inl hℓ) s, (leafSign_left (D := D) hℓ).1],
      fun ℓ hℓ s => by rw [h ℓ (Or.inr hℓ) s, (leafSign_right (C := C) hℓ).1]⟩
  · rintro ⟨h₁, h₂⟩ ℓ (hℓ | hℓ) s
    · rw [h₁ ℓ hℓ s, (leafSign_left (D := D) hℓ).1]
    · rw [h₂ ℓ hℓ s, (leafSign_right (C := C) hℓ).1]

include hMGU in
/-- **The arrows over the premises of a par, at its children, are the arrows over the par**: the
same constellations (M0). -/
theorem isArrow_par_iff : IsArrow ((C, child w .left) :: (D, child w .right) :: Γ) Φ ↔
    IsArrow ((.par C D, w) :: Γ) Φ := by
  constructor
  · rintro ⟨hap, hm⟩
    have hap' : PlacedApart ((.par C D, w) :: Γ) := placedApart_children_iff.mp hap
    exact ⟨hap', by rw [← placed_par_cons hMGU hap']; exact hm⟩
  · rintro ⟨hap, hm⟩
    exact ⟨placedApart_children hap, by rw [placed_par_cons hMGU hap]; exact hm⟩

include hMGU in
/-- **The admissible ones too.** -/
theorem isAdmissibleArrow_par_iff :
    IsAdmissibleArrow ((C, child w .left) :: (D, child w .right) :: Γ) Φ ↔
      IsAdmissibleArrow ((.par C D, w) :: Γ) Φ := by
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨(isArrow_par_iff hMGU).mp ha, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact admissibleAt_par_iff.mpr ⟨h _ List.mem_cons_self,
        h _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · exact h c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
  · rintro ⟨ha, h⟩
    have hp := admissibleAt_par_iff.mp (h _ List.mem_cons_self)
    refine ⟨(isArrow_par_iff hMGU).mpr ha, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hp.1
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact hp.2
      · exact h c (List.mem_cons_of_mem _ hc)

end Connectives

/-! ## The bijection of the tensor, for the arrows that are admissible at the entries concerned -/

section Tensor

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {C D : Formula} {x t v : SequentVertex} {Λ : Placement} {h h' k : RawConstellation signature}
  {ρ : SiteRelocation}

include hMGU in
/-- **The arrow of the tensor**: the tensor's wires, which are the canonical identity of `C ⊗ D`,
with its dual end read over two formulas. It is admissible. -/
theorem tensorWires_isAdmissibleArrow (hap : MLL.Apart (Below x) (Below t)) :
    IsAdmissibleArrow [(.tensor C D, t), (C.dual, child x .left), (D.dual, child x .right)]
      (tensorWires C D x t) := by
  have e : IsAdmissibleArrow ((.par C.dual D.dual, x) :: [(.tensor C D, t)])
      (tensorWires C D x t) := etaWires_isAdmissibleArrow (.tensor C D) hap
  refine ((isAdmissibleArrow_par_iff hMGU).mpr e).perm ?_
  exact List.perm_append_comm (l₁ := [(C.dual, child x .left), (D.dual, child x .right)])
    (l₂ := [(.tensor C D, t)])

/-- The entries of the composition with the tensor's wires, with those of the identity first. -/
theorem tensorWires_apart (hap : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
    (.tensor C D, x) :: Λ)) :
    PlacedApart (((Formula.tensor C D).dual, v) :: ((Formula.tensor C D).dual, t) ::
      ((Formula.tensor C D).dual, x) :: Λ) := by
  refine placedApart_of_snd_sublist ?_ (placedApart_perm (List.Perm.swap _ _ _) hap)
  exact List.Sublist.refl _

/-- **The composition with the tensor's wires is the relocation**, up to presentation: for an arrow
`h` over `(C ⊗ D)^⊥, Λ` that is admissible at `(C ⊗ D)^⊥`, the composite is `h`, with that entry
relocated to `x`. Nothing is asked at `Λ`. By (U2): the wires are a canonical identity. -/
theorem tensorWires_comp (hap : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
      (.tensor C D, x) :: Λ))
    (hh : IsArrow (((Formula.tensor C D).dual, v) :: Λ) h)
    (hA : AdmissibleAt (Formula.tensor C D).dual v h)
    (hρ : Moves ρ (((Formula.tensor C D).dual, v) :: Λ) (((Formula.tensor C D).dual, x) :: Λ)) :
    (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h).PresentationEquivalent
      (ρ.relocate h) := by
  have e := identity_comp hMGU (A := (Formula.tensor C D).dual) (x := t) (y := x) (w := v)
    (tensorWires_apart hap) hh hA hρ
  rw [← etaWires_dual (.tensor C D) x t, Formula.dual_dual] at e
  exact e

/-- The entries of the composition, with the tensor's wires read over two formulas. -/
theorem tensorWires_apart_children (hap : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
    (.tensor C D, x) :: Λ)) :
    PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
      ([(C.dual, child x .left), (D.dual, child x .right)] ++ Λ)) := by
  have p : ((.tensor C D, t) :: (.tensor C D, v) :: (.tensor C D, x) :: Λ : Placement).Perm
      ((.tensor C D, x) :: (.tensor C D, t) :: (.tensor C D, v) :: Λ) :=
    ((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)
  have h₁ := placedApart_children (C := C.dual) (D := D.dual) (placedApart_perm p hap)
  refine placedApart_perm ?_ h₁
  exact (List.perm_append_comm (l₁ := [(C.dual, child x .left), (D.dual, child x .right)])
    (l₂ := [(.tensor C D, t), (.tensor C D, v)])).append_right Λ

/-- **The composite with the tensor's wires is an arrow over `C^⊥, D^⊥, Λ`**, for every arrow. -/
theorem tensorWires_comp_isArrow (hap : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
      (.tensor C D, x) :: Λ))
    (hh : IsArrow (((Formula.tensor C D).dual, v) :: Λ) h) :
    IsArrow ((C.dual, child x .left) :: (D.dual, child x .right) :: Λ)
      (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h) :=
  IsArrow.comp hMGU (Γ := [(C.dual, child x .left), (D.dual, child x .right)])
    (tensorWires_apart_children hap)
    (tensorWires_isAdmissibleArrow hMGU (apart_comm
      (hap.head _ (List.mem_cons_of_mem _ List.mem_cons_self)))).arrow hh

/-- **It is admissible at `C^⊥` and at `D^⊥`, for every arrow `h`**, admissible or not: the
composition with the tensor's wires completes these entries. -/
theorem tensorWires_comp_admissible (hap : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
      (.tensor C D, x) :: Λ))
    (hh : IsArrow (((Formula.tensor C D).dual, v) :: Λ) h) :
    AdmissibleAt C.dual (child x .left)
        (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h) ∧
      AdmissibleAt D.dual (child x .right)
        (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h) := by
  have T := tensorWires_isAdmissibleArrow (C := C) (D := D) hMGU (apart_comm
    (hap.head _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have key : ∀ c ∈ [(C.dual, child x .left), (D.dual, child x .right)],
      AdmissibleAt c.1 c.2 (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h) := fun c hc =>
    (admissibleAt_wiredCut_left hMGU (tensorWires_apart_children hap) T.arrow.mem hh.mem hc).mpr
      (T.admissible c (List.mem_cons_of_mem _ hc))
  exact ⟨key _ List.mem_cons_self, key _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- **At the other entries it is admissible exactly when `h` is.** -/
theorem tensorWires_comp_admissibleAt_iff (hap : PlacedApart ((.tensor C D, t) ::
      (.tensor C D, v) :: (.tensor C D, x) :: Λ))
    (hh : IsArrow (((Formula.tensor C D).dual, v) :: Λ) h) {c : Formula × SequentVertex}
    (hc : c ∈ Λ) :
    AdmissibleAt c.1 c.2 (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h) ↔
      AdmissibleAt c.1 c.2 h := by
  have T := tensorWires_isAdmissibleArrow (C := C) (D := D) hMGU (apart_comm
    (hap.head _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  exact admissibleAt_wiredCut_right hMGU (tensorWires_apart_children hap) T.arrow.mem hh.mem hc

/-- **The exact domain**: for an arrow `h` over `(C ⊗ D)^⊥, Λ`, the composite with the tensor's
wires is the relocated arrow if and only if `h` is admissible at `(C ⊗ D)^⊥`. -/
theorem tensorWires_comp_iff (hap : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
      (.tensor C D, x) :: Λ))
    (hh : IsArrow (((Formula.tensor C D).dual, v) :: Λ) h)
    (hρ : Moves ρ (((Formula.tensor C D).dual, v) :: Λ) (((Formula.tensor C D).dual, x) :: Λ)) :
    PlainSiteEquivalent (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h)
        (ρ.relocate h) ↔ AdmissibleAt (Formula.tensor C D).dual v h := by
  refine ⟨fun e => ?_, fun hA => PlainSiteEquivalent.of_equivalent
    (tensorWires_comp hMGU hap hh hA hρ)⟩
  have h₁ : AdmissibleAt (Formula.par C.dual D.dual) x
      (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h) :=
    admissibleAt_par_iff.mpr (tensorWires_comp_admissible hMGU hap hh)
  have h₂ := (admissibleAt_plainSite e).mp h₁
  cases hρ with
  | cons _ hv _ => exact (admissibleAt_relocate hh.mem.1.2 hv).mp h₂

/-- The relocations of `(C ⊗ D)^⊥` from `v` to `x` and back, with `Λ` kept. -/
theorem tensorWires_moves (hap : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
      (.tensor C D, x) :: Λ)) (E : Formula) :
    ∃ ρ σ : SiteRelocation, Moves ρ ((E, v) :: Λ) ((E, x) :: Λ) ∧
      Moves σ ((E, x) :: Λ) ((E, v) :: Λ) := by
  have h₁ : PlacedApart ((E, v) :: Λ) := by
    refine placedApart_of_snd_sublist ?_ hap
    exact .cons _ (.cons_cons _ (.cons _ (List.Sublist.refl _)))
  have h₂ : PlacedApart ((E, x) :: Λ) := by
    refine placedApart_of_snd_sublist ?_ hap
    exact .cons _ (.cons _ (.cons_cons _ (List.Sublist.refl _)))
  obtain ⟨ρ, hρ⟩ := exists_moves (Θ := (E, v) :: Λ) (Θ' := (E, x) :: Λ) rfl h₁ h₂
  obtain ⟨σ, hσ⟩ := exists_moves (Θ := (E, x) :: Λ) (Θ' := (E, v) :: Λ) rfl h₂ h₁
  exact ⟨ρ, σ, hρ, hσ⟩

/-- **Injective**, on the arrows over `(C ⊗ D)^⊥, Λ` that are admissible at `(C ⊗ D)^⊥`. -/
theorem tensorWires_comp_injective (hap : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
      (.tensor C D, x) :: Λ))
    (hh : IsArrow (((Formula.tensor C D).dual, v) :: Λ) h)
    (hA : AdmissibleAt (Formula.tensor C D).dual v h)
    (hh' : IsArrow (((Formula.tensor C D).dual, v) :: Λ) h')
    (hA' : AdmissibleAt (Formula.tensor C D).dual v h')
    (e : PlainSiteEquivalent (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h)
      (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h')) :
    PlainSiteEquivalent h h' := by
  obtain ⟨ρ, σ, hρ, hσ⟩ := tensorWires_moves hap (Formula.tensor C D).dual
  have e₁ := PlainSiteEquivalent.of_equivalent (tensorWires_comp hMGU hap hh hA hρ)
  have e₂ := PlainSiteEquivalent.of_equivalent (tensorWires_comp hMGU hap hh' hA' hρ)
  have e₃ := ((e₁.symm.trans e).trans e₂).relocate σ
  rwa [relocate_back hρ hσ hh.mem.1.2, relocate_back hρ hσ hh'.mem.1.2] at e₃

/-- **Surjective**, onto the arrows over `C^⊥, D^⊥, Λ` that are admissible at `C^⊥` and at `D^⊥`:
each is the composite of an arrow that is admissible at `(C ⊗ D)^⊥`, its relocation, as a
presentation. -/
theorem tensorWires_comp_surjective (hap : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
      (.tensor C D, x) :: Λ))
    (hk : IsArrow ((C.dual, child x .left) :: (D.dual, child x .right) :: Λ) k)
    (hC : AdmissibleAt C.dual (child x .left) k) (hD : AdmissibleAt D.dual (child x .right) k) :
    ∃ h, IsArrow (((Formula.tensor C D).dual, v) :: Λ) h ∧
      AdmissibleAt (Formula.tensor C D).dual v h ∧
      (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h).PresentationEquivalent k := by
  obtain ⟨ρ, σ, hρ, hσ⟩ := tensorWires_moves hap (Formula.tensor C D).dual
  have hk' : IsArrow (((Formula.tensor C D).dual, x) :: Λ) k := (isArrow_par_iff hMGU).mp hk
  have hA : AdmissibleAt (Formula.tensor C D).dual x k := admissibleAt_par_iff.mpr ⟨hC, hD⟩
  have hA' : AdmissibleAt (Formula.tensor C D).dual v (σ.relocate k) := by
    cases hσ with
    | cons _ hx _ => exact (admissibleAt_relocate hk'.mem.1.2 hx).mpr hA
  have e := tensorWires_comp hMGU hap (hk'.relocate hσ) hA' hρ
  rw [relocate_back hσ hρ hk'.mem.1.2] at e
  exact ⟨_, hk'.relocate hσ, hA', e⟩

/-- **Every arrow has the composite of one that is admissible at the entry**: for every arrow `h`
over `(C ⊗ D)^⊥, Λ` there is one that is admissible at `(C ⊗ D)^⊥`, with the same composite with the
tensor's wires. It is unique up to equality (`tensorWires_comp_injective`). So on all arrows the
composition is not injective, as soon as some arrow is not admissible at that entry. -/
theorem tensorWires_comp_completion (hap : PlacedApart ((.tensor C D, t) :: (.tensor C D, v) ::
      (.tensor C D, x) :: Λ))
    (hh : IsArrow (((Formula.tensor C D).dual, v) :: Λ) h) :
    ∃ h', IsArrow (((Formula.tensor C D).dual, v) :: Λ) h' ∧
      AdmissibleAt (Formula.tensor C D).dual v h' ∧
      (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h').PresentationEquivalent
        (wiredCut hMGU (.tensor C D) t v (tensorWires C D x t) h) := by
  have hA := tensorWires_comp_admissible hMGU hap hh
  exact tensorWires_comp_surjective hMGU hap (tensorWires_comp_isArrow hMGU hap hh) hA.1 hA.2

end Tensor

/-! ## The tensor and the cotensor of the admissible arrows -/

section Representable

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {C D : Formula} {x t : SequentVertex}

/-- The entries of the composition, from those at the children. -/
theorem apart_of_tensorWires_children {v : SequentVertex} {Λ : Placement} {E E₁ E₂ E₃ : Formula}
    (hap : PlacedApart ((E, t) :: (E₁, v) :: (E₂, child x .left) :: (E₃, child x .right) :: Λ)) :
    PlacedApart ((.tensor C D, t) :: (.tensor C D, v) :: (.tensor C D, x) :: Λ) := by
  have p : ((E, t) :: (E₁, v) :: (E₂, child x .left) :: (E₃, child x .right) :: Λ : Placement).Perm
      ((E₂, child x .left) :: (E₃, child x .right) :: (E, t) :: (E₁, v) :: Λ) :=
    (List.perm_append_comm (l₁ := [(E, t), (E₁, v)])
      (l₂ := [(E₂, child x .left), (E₃, child x .right)])).append_right Λ
  have h₁ : PlacedApart ((.tensor C D, x) :: (E, t) :: (E₁, v) :: Λ) :=
    placedApart_children_iff.mp (placedApart_perm p hap)
  have q : ((.tensor C D, x) :: (E, t) :: (E₁, v) :: Λ : Placement).Perm
      ((E, t) :: (E₁, v) :: (.tensor C D, x) :: Λ) :=
    (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)
  refine placedApart_of_snd_sublist ?_ (placedApart_perm q h₁)
  exact List.Sublist.refl _

/-- **`C ⊗ D` is a tensor of `C` and `D`**, for the admissible arrows: the arrow is the tensor's
wires, at the children of `x`. -/
theorem tensorWires_isTensor (hxt : MLL.Apart (Below x) (Below t)) :
    IsTensor (arrowData hMGU IsAdmissibleArrow) C D (.tensor C D) (child x .left) (child x .right) t
      (tensorWires C D x t) where
  over := tensorWires_isAdmissibleArrow hMGU hxt
  injective := by
    intro v Λ h h' hap hh hh' e
    exact tensorWires_comp_injective hMGU (apart_of_tensorWires_children hap) hh.arrow
      (hh.admissible _ List.mem_cons_self) hh'.arrow (hh'.admissible _ List.mem_cons_self) e
  surjective := by
    intro v Λ k hap hk
    have hap' := apart_of_tensorWires_children (C := C) (D := D) hap
    obtain ⟨h, hh, hA, e⟩ := tensorWires_comp_surjective hMGU hap' hk.arrow
      (hk.admissible _ List.mem_cons_self)
      (hk.admissible _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have e' := PlainSiteEquivalent.of_equivalent e
    refine ⟨h, ⟨hh, fun c hc => ?_⟩, e'⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hA
    · exact (tensorWires_comp_admissibleAt_iff hMGU hap' hh hc).mp ((admissibleAt_plainSite e').mpr
        (hk.admissible _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))))

/-- **The arrow of the tensor**, at any addresses: the wires of `C`, from `C^⊥` at `a` to the left
child of `p`, and those of `D`, from `D^⊥` at `b` to the right child of `p`. -/
noncomputable def tensorArrow (C D : Formula) (a b p : SequentVertex) :
    RawConstellation signature :=
  (etaWires C.dual a (child p .left)).disjointUnion (etaWires D.dual b (child p .right))

/-- **`C ⊗ D` is a tensor of `C` and `D`**, for the admissible arrows, at any apart addresses. -/
theorem tensorArrow_isTensor {a b p : SequentVertex}
    (hap : PlacedApart [(.tensor C D, p), (C.dual, a), (D.dual, b)]) :
    IsTensor (arrowData hMGU IsAdmissibleArrow) C D (.tensor C D) a b p
      (tensorArrow C D a b p) := by
  -- the wires at the children of a fresh address
  have hxp : MLL.Apart (Below ((p.1 + 1, []) : SequentVertex)) (Below p) :=
    apart_of_index (Nat.succ_ne_self p.1)
  have T := tensorWires_isTensor (C := C) (D := D) hMGU hxp
  have hap₀ := T.over.arrow.apart
  -- relocated
  obtain ⟨ρ, hρ⟩ := exists_moves (Θ := [(.tensor C D, p), (C.dual, child (p.1 + 1, []) .left),
    (D.dual, child (p.1 + 1, []) .right)]) (Θ' := [(.tensor C D, p), (C.dual, a), (D.dual, b)]) rfl
    hap₀ hap
  have T' := IsTensor.rename (isAdmissibleArrow_closed hMGU).laws T
    ((arrowData_moves hMGU).mpr hρ)
  refine IsTensor.congr (isAdmissibleArrow_closed hMGU).laws ?_ T'
  -- the relocated wires
  cases hρ with
  | cons _ hp t =>
    cases t with
    | cons _ ha t =>
      cases t with
      | cons _ hb _ =>
        have e := (PlainSiteEquivalent.of_equivalent
          (tensorWires_equivalent C D (p.1 + 1, []) p)).relocate ρ
        rw [SiteRelocation.relocate_disjointUnion, relocate_etaWires C.dual ha (hp.child .left),
          relocate_etaWires D.dual hb (hp.child .right)] at e
        exact e

/-- **`C ⅋ D` is a cotensor of `C` and `D`**, for the admissible arrows, at any apart addresses: the
arrow is the wires of `C`, from `C` at `a` to the left child of `p`, where `(C ⅋ D)^⊥` is, and those
of `D`. -/
theorem tensorArrow_isCotensor {a b p : SequentVertex}
    (hap : PlacedApart [((Formula.par C D).dual, p), (C, a), (D, b)]) :
    IsCotensor (arrowData hMGU IsAdmissibleArrow) C D (.par C D) a b p
      (tensorArrow C.dual D.dual a b p) := by
  refine (isCotensor_iff (isAdmissibleArrow_closed hMGU).laws).mpr ?_
  refine tensorArrow_isTensor (C := C.dual) (D := D.dual) hMGU ?_
  refine placedApart_of_snd_sublist ?_ hap
  exact List.Sublist.refl _

end Representable

end TranscendentalSyntax.MLL.ProbeMultiplicative
