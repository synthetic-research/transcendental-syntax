import Probe.ResidualKernelArrows
import Probe.PolycategoryExamples

/-!
# Probe (research only, #58 C3): `⊗` and `⅋` are representable up to `~N` on all arrows (R2, §6.3)

Track P4 (`Probe/PolycategoryTensor.lean`) states representability (`IsTensor`, `IsCotensor`, after
Shulman, Definition 2.9, entries only) for a model of the laws, whose equality `Same` is one
relation on all arrows. In the model it is `PlainSiteEquivalent`. There, `⊗` and `⅋` are
representable on the admissible arrows (`tensorWires_isTensor`, `tensorArrow_isTensor`,
`tensorArrow_isCotensor`) and not on all arrows (`tensorWires_not_isTensor`).

`~N` (`KerNorm`) is not one relation on all arrows: it compares arrows over a placement, by `N` over
that placement. So P4's predicates cannot take it as their `Same`, and they are left unchanged.
`IsTensorN` and `IsCotensorN` are the same predicates for the arrows of the model, field for field,
with `~N` over the placement of the arrows compared in place of `Same`.

**Representability up to `~N`, from representability on the admissible arrows**
(`isTensorN_of_isTensor`, `isCotensorN_of_isCotensor`). If `t` is a tensor's arrow for the
admissible arrows, up to `PlainSiteEquivalent`, then it is one for all arrows, up to `~N`.
- *Injective.* `N (t ; h)` is `t ; N h` (`norm_wiredCut`, and `N t ≅ t` since `t` is admissible,
  `norm_equivalent`). So `t ; h ~N t ; h'` gives `t ; N h ~ps t ; N h'`, and `N h ~ps N h'` by
  injectivity on the admissible arrows, `N h` being admissible (`norm_isAdmissibleArrow`).
- *Surjective.* `N k` is admissible, hence `t ; h ~ps N k` for some admissible `h`; and
  `N (N k) ≅ N k` (`norm_idem`), so `t ; h ~N k`.

**Instances.** `C ⊗ D` is a tensor and `C ⅋ D` a cotensor of `C` and `D`, up to `~N`, for all
arrows: through the tensor's wires at the children of an address (`tensorWires_isTensorN`), and at
any apart addresses (`tensorArrow_isTensorN`, `tensorArrow_isCotensorN`). The cotensor predicate is
the tensor one of the duals (`isCotensorN_iff`), as in P4.

**The example of P4** (`inertStar_composite_kerNorm`). The star with an inert ray, an arrow over
`Xᵢ, Xⱼ^⊥` at the children of `x`, is the composite with the wires of `Xᵢ^⊥ ⊗ Xⱼ` of no arrow up to
`PlainSiteEquivalent` (`inertStar_not_composite`), and of some arrow up to `~N`.

`hMGU` is an argument of the composites. Scope: the localised stellar model of
`Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeResidual

open SourceStellar LocalisedStellar ProbeFrozenCut
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent)
open ProbeNormalisation (norm norm_congr norm_idem norm_equivalent norm_isArrow
  norm_isAdmissibleArrow norm_wiredCut)
open ProbeMultiplicative (IsArrow IsAdmissibleArrow IsTensor IsCotensor arrowData tensorWires
  tensorArrow tensorWires_isTensor tensorArrow_isTensor tensorArrow_isCotensor inertStar_isArrow
  inertStar_not_composite placedApart_children_iff)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-! ## The predicates, up to `~N` -/

section Predicates

/-- **A tensor of `A` and `B` up to `~N`**, for all arrows: P4's `IsTensor` for the arrows of the
model, with `~N` over the placement of the arrows compared in place of `Same`. A colour `P` with an
arrow `t` over `P, A^⊥, B^⊥`, such that the composition with `t`, from the arrows over `P^⊥, Λ` to
those over `A^⊥, B^⊥, Λ`, is injective and surjective up to `~N`, for every `Λ`. -/
structure IsTensorN (A B P : Formula) (a b p : SequentVertex) (t : RawConstellation signature) :
    Prop where
  over : IsArrow [(P, p), (A.dual, a), (B.dual, b)] t
  injective : ∀ {v : SequentVertex} {Λ : Placement} {h h' : RawConstellation signature},
    PlacedApart ((P, p) :: (P.dual, v) :: (A.dual, a) :: (B.dual, b) :: Λ) →
    IsArrow ((P.dual, v) :: Λ) h → IsArrow ((P.dual, v) :: Λ) h' →
    KerNorm hMGU ((A.dual, a) :: (B.dual, b) :: Λ) (wiredCut hMGU P p v t h)
      (wiredCut hMGU P p v t h') → KerNorm hMGU ((P.dual, v) :: Λ) h h'
  surjective : ∀ {v : SequentVertex} {Λ : Placement} {k : RawConstellation signature},
    PlacedApart ((P, p) :: (P.dual, v) :: (A.dual, a) :: (B.dual, b) :: Λ) →
    IsArrow ((A.dual, a) :: (B.dual, b) :: Λ) k →
      ∃ h, IsArrow ((P.dual, v) :: Λ) h ∧
        KerNorm hMGU ((A.dual, a) :: (B.dual, b) :: Λ) (wiredCut hMGU P p v t h) k

/-- **A cotensor of `A` and `B` up to `~N`**, for all arrows: P4's `IsCotensor` in the same way. An
arrow `t` over `P^⊥, A, B`, such that the composition with it, from the arrows over `P, Λ` to those
over `A, B, Λ`, is injective and surjective up to `~N`. -/
structure IsCotensorN (A B P : Formula) (a b p : SequentVertex) (t : RawConstellation signature) :
    Prop where
  over : IsArrow [(P.dual, p), (A, a), (B, b)] t
  injective : ∀ {v : SequentVertex} {Λ : Placement} {h h' : RawConstellation signature},
    PlacedApart ((P.dual, p) :: (P, v) :: (A, a) :: (B, b) :: Λ) →
    IsArrow ((P, v) :: Λ) h → IsArrow ((P, v) :: Λ) h' →
    KerNorm hMGU ((A, a) :: (B, b) :: Λ) (wiredCut hMGU P.dual p v t h)
      (wiredCut hMGU P.dual p v t h') → KerNorm hMGU ((P, v) :: Λ) h h'
  surjective : ∀ {v : SequentVertex} {Λ : Placement} {k : RawConstellation signature},
    PlacedApart ((P.dual, p) :: (P, v) :: (A, a) :: (B, b) :: Λ) →
    IsArrow ((A, a) :: (B, b) :: Λ) k →
      ∃ h, IsArrow ((P, v) :: Λ) h ∧
        KerNorm hMGU ((A, a) :: (B, b) :: Λ) (wiredCut hMGU P.dual p v t h) k

/-- **A cotensor is a tensor of the duals**, up to `~N` as in P4 (`isCotensor_iff`). -/
theorem isCotensorN_iff {A B P : Formula} {a b p : SequentVertex}
    {t : RawConstellation signature} :
    IsCotensorN hMGU A B P a b p t ↔ IsTensorN hMGU A.dual B.dual P.dual a b p t := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Formula.dual_dual] using h₁
    · intro v Λ h h'
      simpa only [Formula.dual_dual] using @h₂ v Λ h h'
    · intro v Λ k
      simpa only [Formula.dual_dual] using @h₃ v Λ k
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Formula.dual_dual] using h₁
    · intro v Λ h h'
      simpa only [Formula.dual_dual] using @h₂ v Λ h h'
    · intro v Λ k
      simpa only [Formula.dual_dual] using @h₃ v Λ k

end Predicates

/-! ## From the admissible arrows, up to `PlainSiteEquivalent`, to all arrows, up to `~N` -/

section Transfer

variable {A B P : Formula} {a b p : SequentVertex} {t : RawConstellation signature}

/-- **`N` of a composite with an admissible arrow is the composite with `N`**:
`N (t ; h) ~ps t ; N h` when `t` is admissible. -/
theorem norm_wiredCut_admissible {Γ Δ : Placement} {w v : SequentVertex}
    {h : RawConstellation signature} (hap : PlacedApart ((P, w) :: (P, v) :: (Γ ++ Δ)))
    (ht : IsAdmissibleArrow ((P, w) :: Γ) t) (hh : IsArrow ((P.dual, v) :: Δ) h) :
    PlainSiteEquivalent (norm hMGU (Γ ++ Δ) (wiredCut hMGU P w v t h))
      (wiredCut hMGU P w v t (norm hMGU ((P.dual, v) :: Δ) h)) :=
  (norm_wiredCut hMGU hap ht.arrow hh).trans (comp_congr hMGU
    (PlainSiteEquivalent.of_equivalent (norm_equivalent hMGU ht)) (PlainSiteEquivalent.refl _))

/-- **Representability on the admissible arrows, up to `PlainSiteEquivalent`, is representability
on all arrows, up to `~N`.** -/
theorem isTensorN_of_isTensor (T : IsTensor (arrowData hMGU IsAdmissibleArrow) A B P a b p t) :
    IsTensorN hMGU A B P a b p t where
  over := T.over.arrow
  injective := by
    intro v Λ h h' hap hh hh' e
    have hcut : PlacedApart ((P, p) :: (P, v) :: ([(A.dual, a), (B.dual, b)] ++ Λ)) := by
      refine placedApart_of_snd_sublist ?_ hap
      exact List.Sublist.refl _
    have e₁ := norm_wiredCut_admissible hMGU hcut T.over hh
    have e₂ := norm_wiredCut_admissible hMGU hcut T.over hh'
    exact T.injective hap (norm_isAdmissibleArrow hMGU hh) (norm_isAdmissibleArrow hMGU hh')
      ((e₁.symm.trans e).trans e₂)
  surjective := by
    intro v Λ k hap hk
    obtain ⟨h, hh, e⟩ := T.surjective hap (norm_isAdmissibleArrow hMGU hk)
    exact ⟨h, hh.arrow, (norm_congr hMGU e).trans
      (PlainSiteEquivalent.of_equivalent (norm_idem hMGU hk))⟩

/-- **The same for a cotensor.** -/
theorem isCotensorN_of_isCotensor
    (T : IsCotensor (arrowData hMGU IsAdmissibleArrow) A B P a b p t) :
    IsCotensorN hMGU A B P a b p t where
  over := T.over.arrow
  injective := by
    intro v Λ h h' hap hh hh' e
    have hcut : PlacedApart ((P.dual, p) :: (P.dual, v) :: ([(A, a), (B, b)] ++ Λ)) := by
      refine placedApart_of_snd_sublist ?_ hap
      exact List.Sublist.refl _
    have hd : ∀ {g : RawConstellation signature}, IsArrow ((P, v) :: Λ) g →
        IsArrow ((P.dual.dual, v) :: Λ) g := fun hg => by rwa [Formula.dual_dual]
    have e₁ := norm_wiredCut_admissible hMGU hcut T.over (hd hh)
    have e₂ := norm_wiredCut_admissible hMGU hcut T.over (hd hh')
    have hN : ∀ {g : RawConstellation signature},
        norm hMGU ((P.dual.dual, v) :: Λ) g = norm hMGU ((P, v) :: Λ) g := by
      intro g
      rw [Formula.dual_dual]
    rw [hN] at e₁ e₂
    exact T.injective hap (norm_isAdmissibleArrow hMGU hh) (norm_isAdmissibleArrow hMGU hh')
      ((e₁.symm.trans e).trans e₂)
  surjective := by
    intro v Λ k hap hk
    obtain ⟨h, hh, e⟩ := T.surjective hap (norm_isAdmissibleArrow hMGU hk)
    exact ⟨h, hh.arrow, (norm_congr hMGU e).trans
      (PlainSiteEquivalent.of_equivalent (norm_idem hMGU hk))⟩

end Transfer

/-! ## `⊗` and `⅋` up to `~N`, on all arrows -/

section Instances

variable {C D : Formula} {x t : SequentVertex}

/-- **`C ⊗ D` is a tensor of `C` and `D` up to `~N`, for all arrows**: the arrow is the tensor's
wires, at the children of `x`. -/
theorem tensorWires_isTensorN (hxt : MLL.Apart (Below x) (Below t)) :
    IsTensorN hMGU C D (.tensor C D) (child x .left) (child x .right) t (tensorWires C D x t) :=
  isTensorN_of_isTensor hMGU (tensorWires_isTensor hMGU hxt)

/-- **At any apart addresses.** -/
theorem tensorArrow_isTensorN {a b p : SequentVertex}
    (hap : PlacedApart [(.tensor C D, p), (C.dual, a), (D.dual, b)]) :
    IsTensorN hMGU C D (.tensor C D) a b p (tensorArrow C D a b p) :=
  isTensorN_of_isTensor hMGU (tensorArrow_isTensor hMGU hap)

/-- **`C ⅋ D` is a cotensor of `C` and `D` up to `~N`, for all arrows**, at any apart addresses. -/
theorem tensorArrow_isCotensorN {a b p : SequentVertex}
    (hap : PlacedApart [((Formula.par C D).dual, p), (C, a), (D, b)]) :
    IsCotensorN hMGU C D (.par C D) a b p (tensorArrow C.dual D.dual a b p) :=
  isCotensorN_of_isCotensor hMGU (tensorArrow_isCotensor hMGU hap)

/-- **P4's example, up to `~N`.** The star with an inert ray, an arrow over `Xᵢ, Xⱼ^⊥` at the
children of `x`, is the composite with the wires of `Xᵢ^⊥ ⊗ Xⱼ` of some arrow up to `~N`, and of
none up to `PlainSiteEquivalent` (`inertStar_not_composite`). -/
theorem inertStar_composite_kerNorm (i j : Nat) {v : SequentVertex}
    (hap : PlacedApart [(.tensor (.negAtom i) (.atom j), t), (.tensor (.negAtom i) (.atom j), v),
      (.tensor (.negAtom i) (.atom j), x)]) :
    (∃ h, IsArrow [((Formula.tensor (.negAtom i) (.atom j)).dual, v)] h ∧
        KerNorm hMGU [(.atom i, child x .left), (.negAtom j, child x .right)]
          (wiredCut hMGU (.tensor (.negAtom i) (.atom j)) t v
            (tensorWires (.negAtom i) (.atom j) x t) h)
          (inertStar (child x .left) (child x .right) j)) ∧
      ∀ h, IsArrow [((Formula.tensor (.negAtom i) (.atom j)).dual, v)] h →
        ¬ PlainSiteEquivalent
          (wiredCut hMGU (.tensor (.negAtom i) (.atom j)) t v
            (tensorWires (.negAtom i) (.atom j) x t) h)
          (inertStar (child x .left) (child x .right) j) := by
  have hxt : MLL.Apart (Below x) (Below t) :=
    FrozenCutRelocation.apart_comm (hap.head _ (List.mem_cons_of_mem _ List.mem_cons_self))
  -- the entries of the composition, at the children of `x`
  have hx : PlacedApart [(.tensor (.negAtom i) (.atom j), x), (.tensor (.negAtom i) (.atom j), t),
      (.tensor (.negAtom i) (.atom j), v)] :=
    placedApart_perm (List.perm_middle (l₁ := [(_, t), (_, v)]) (l₂ := [])).symm.symm hap
  have hc : PlacedApart [(Formula.atom i, child x .left), (Formula.negAtom j, child x .right),
      (.tensor (.negAtom i) (.atom j), t), (.tensor (.negAtom i) (.atom j), v)] :=
    placedApart_children_iff.mpr hx
  have hap' : PlacedApart [(.tensor (.negAtom i) (.atom j), t),
      ((Formula.tensor (.negAtom i) (.atom j)).dual, v), ((Formula.negAtom i).dual, child x .left),
      ((Formula.atom j).dual, child x .right)] := by
    refine placedApart_of_snd_perm hc ?_
    exact List.perm_append_comm (l₁ := [child x .left, child x .right]) (l₂ := [t, v])
  refine ⟨(tensorWires_isTensorN hMGU hxt).surjective (Λ := []) hap'
    (inertStar_isArrow i j x).1, fun h hh => inertStar_not_composite hMGU i j hap hh⟩

end Instances

end TranscendentalSyntax.MLL.ProbeResidual
