import Experiments.CaseTyped.CentralComparisonGate

/-!
# R_c⁺: the inverse of the normalisation, a pseudofunctor twisted by a cochain

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module defines the twist of pseudofunctor data into
`B²(Z/m)` by a cochain on the 1-cells, `twist F B = F − δB`, and proves its laws: it is the
inverse of H8-13c's normalisation `N` (`CentralTwoCategories.normalise`), which #567's
`CaseTyped.CentralComparisonGate` proves an invertible icon. Its laws hold for every strict
2-groupoid `Γ` with a strict action `A` on groupoids, and so at every decoded table; no table is
read here. No statement, definition or existing module changes.

**What it proves.**
1. *The twist keeps normal units* (`CentralComparisonTwist.twist_normalUnit`): on a strict
   2-category, the twist of normal-unit data by a cochain that is `0` at the identities is
   normal-unit, each law `F`'s with the coboundary `δB` cancelling.
2. *It inverts the normalisation* on `∫_Γ A`, for a factorisation-normal `F` and a cochain `B`
   that vanishes at the vertical arrows and the lifts (`CentralComparisonTwist.Vanishes`):
   the correcting cochain of `twist F B` is `B` (`correction_twist`), and `N (twist F B) = F`
   (`normalise_twist`); and for all data `β`, `twist (N β) (correction β) = β`
   (`twist_normalise`), the correction of a normal-unit `β` vanishing
   (`vanishes_correction`, by #567's `CentralComparisonGate.correction_vertical` and
   `correction_lift`).
3. *So the normal-unit `β` over a factorisation-normal `F` are its twists*
   (`CentralComparisonTwist.normalise_eq_iff`): `N β = F` iff `β = twist F B` for a cochain `B`
   that vanishes; and two twists are equal only with equal data and cochains (`twist_inj`).

**Source contract.**
- H8-13 (#58 record 7341828593), §c, l. 29: "Normalize by cochain B(f)=C(V_h,L_u(a));
  C_N=C+δB, L_N(θ:f⇒g)=L(θ)+B(f)-B(g). B vanishes on pure lift and pure vertical arrows, and
  C_N(V_h,L_u)=0. B is the invertible icon Nβ⇒β; (f,z)↦(f,z+B(f)) is isomorphism of lifted
  extensions over T. N²=N". The twist is this isomorphism read backwards.
- H8-12 (#58 record 7341647813), §e, l. 23: "Normalization N has c_N((0,x),(g,0))=0, since
  factorization vertical after lift. For F2 coefficients define cochain b(g,x)=c((0,x),(g,0));
  c_N=c+δb"; and l. 31, "normalization yields eight triples, each with two original tables, two
  distinct coboundaries".
- Porter H8G's report on #567, "What is left" (h8g-report-left.md, ll. 4–7): "A proof needs an
  inverse "twist" of the normalisation (generic: twist F B normal-unit, N(twist F B) = F,
  correction(twist F B) = B, twist (N β) (correction β) = β)".
- The review of #556 (review 6177271465), item 6: "arbitrary normal-unit pseudofunctors require
  normalization with an invertible icon, not literal equality or automatic quotient by icons".
- `CaseTyped.CentralTwoCategories`: `PseudofunctorData`, `NormalUnit`, `FactorisationNormal`,
  `correction`, `normalise`, `total`, `TotalArrow.vertical` and `TotalArrow.lift`, as stated.
  #563's `CaseTyped.CentralComparisonProofs`: `factor`, `vertical_id`,
  `PseudofunctorData.eq_of_values` and the residues of `Z/m`. #567's
  `CaseTyped.CentralComparisonGate`: the linear identities (`eqMod_val_add` and its companions)
  and `correction_vertical`, `correction_lift`.

**What is not claimed.**
- An equality of `β` and `N β`, or a quotient by icons: `β` is recovered from `N β` and the
  cochain, and the normal units and the factorisation stay two predicates.
- That the twist is an icon or an equivalence of anything: it is an operation on data, with the
  laws above; no comparison of mapping bicategories, nothing for an arbitrary target `W`, no
  classification up to icons or cohomology.
- Any fixture: H8-12e's mixed cocycle is proved in `CaseTyped.CentralComparisonMixedCalibration`.
- Stellar execution; anything about dependent or higher types, identity types or univalence. It
  closes none of C3, B1.5 or H8.

**Choices made here.**
- *The twist is defined on any 2-category's data*, and its normal units proved on any strict one;
  only its laws with the normalisation are on the total category, where `N` is defined.
- *The sign*: `twist F B = F − δB`, the compositor `C(g, f) − B(g) − B(f) + B(g ∘ f)` and the
  2-action `L(θ) − B(f) + B(f′)`, so that `N (twist F B) = F` with #563's `N β = β + δB`.
- *A cochain vanishes* at the vertical arrows and the lifts (`CentralComparisonTwist.Vanishes`),
  where the correcting cochain of a normal-unit pseudofunctor does; it then vanishes at the
  identities, which are vertical.
- *Linear identities through congruences*, as in #567's `CaseTyped.CentralComparisonGate`: each
  identity of residues is read as integers modulo `m`, closed by `omega`; no `simp`.

**Choice.** No declaration of this module uses `Classical.choice`.

**Ledger** (plan §4). Scope: base. Support: the twist and `Vanishes` (L.encoding, lean target, as
definitions are), and the laws (L.encoding, proved). No generated row and no target.

**Imports.** `CaseTyped.CentralComparisonGate`, for #567's normalisation lemmas and linear
identities, and through it #563's `CaseTyped.CentralComparisonProofs` and the independent data.
No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

namespace CentralComparisonTwist

open CentralLaws CentralTwoCategories CentralComparison CentralComparisonGate

/-! ## 1. The twist, on any strict 2-category -/

section Twist

variable {K : TwoCategoryData} {m : Nat}

/-- **The twist of pseudofunctor data by a cochain** (support; ledger L.encoding; H8-13c, l. 29:
"C_N=C+δB, L_N(θ:f⇒g)=L(θ)+B(f)-B(g)", read backwards; porter H8G's report: "an inverse "twist"
of the normalisation"): for data `F` into `B²(Z/m)` and a cochain `B` on the 1-cells, `F − δB`,
the compositor `C(g, f) − B(g) − B(f) + B(g ∘ f)` and the 2-action `L(θ) − B(f) + B(f′)` for
`θ : f ⇒ f′`. -/
def twist (F : PseudofunctorData K m) (B : K.Cell1 → Fin m) : PseudofunctorData K m where
  compositor g f h := F.compositor g f h - B g - B f + B (K.comp1 g f)
  action θ := F.action θ - B (K.src2 θ) + B (K.tgt2 θ)

/-- **The twist of normal-unit data is normal-unit** (support; ledger L.encoding; H8-13c, l. 29;
porter H8G's report: "twist F B normal-unit"): on a strict 2-category, for a cochain that is `0`
at the identities, each law of `twist F B` is the same law of `F`, the coboundary `δB`
cancelling, as in #567's `CentralComparisonGate.normalise_normalUnit`. -/
theorem twist_normalUnit (hK : K.IsStrict) (F : PseudofunctorData K m) (B : K.Cell1 → Fin m)
    (hF : F.NormalUnit) (hB : ∀ x, (B (K.id1 x)).val = 0) : (twist F B).NormalUnit where
  unit_left f h := by
    show (F.compositor _ f h - B (K.id1 (K.tgt1 f)) - B f +
      B (K.comp1 (K.id1 (K.tgt1 f)) f)).val = 0
    rw [hK.id1_comp1 f]
    exact val_zero_of_sum (eqMod_val_add (eqMod_val_sub (eqMod_val_sub
      (eqMod_val_zero (hF.unit_left f h)) (eqMod_val_zero (hB _))) (EqMod.refl _ _))
      (EqMod.refl _ _)) (by omega)
  unit_right f h := by
    show (F.compositor f _ h - B f - B (K.id1 (K.src1 f)) +
      B (K.comp1 f (K.id1 (K.src1 f)))).val = 0
    rw [hK.comp1_id1 f]
    exact val_zero_of_sum (eqMod_val_add (eqMod_val_sub (eqMod_val_sub
      (eqMod_val_zero (hF.unit_right f h)) (EqMod.refl _ _)) (eqMod_val_zero (hB _)))
      (EqMod.refl _ _)) (by omega)
  action_id2 f := by
    show (F.action (K.id2 f) - B (K.src2 (K.id2 f)) + B (K.tgt2 (K.id2 f))).val = 0
    rw [hK.src2_id2, hK.tgt2_id2]
    exact val_zero_of_sum (eqMod_val_add (eqMod_val_sub (eqMod_val_zero (hF.action_id2 f))
      (EqMod.refl _ _)) (EqMod.refl _ _)) (by omega)
  assoc e g f heg hgf h₁ h₂ := by
    show F.compositor g f hgf - B g - B f + B (K.comp1 g f) +
        (F.compositor e (K.comp1 g f) h₁ - B e - B (K.comp1 g f) +
          B (K.comp1 e (K.comp1 g f))) =
      F.compositor e g heg - B e - B g + B (K.comp1 e g) +
        (F.compositor (K.comp1 e g) f h₂ - B (K.comp1 e g) - B f +
          B (K.comp1 (K.comp1 e g) f))
    rw [hK.comp1_assoc e g f heg hgf]
    obtain ⟨q, hq⟩ := dvd_of_eqMod (eqMod_of_add_eq_add (hF.assoc e g f heg hgf h₁ h₂)
      (EqMod.refl _ _) (EqMod.refl _ _) (EqMod.refl _ _) (EqMod.refl _ _))
    exact fin_eq_of_sum_dvd
      (eqMod_val_add (eqMod_val_add (eqMod_val_sub (eqMod_val_sub (EqMod.refl _ _)
        (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)) (eqMod_val_add (eqMod_val_sub
          (eqMod_val_sub (EqMod.refl _ _) (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)))
      (eqMod_val_add (eqMod_val_add (eqMod_val_sub (eqMod_val_sub (EqMod.refl _ _)
        (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)) (eqMod_val_add (eqMod_val_sub
          (eqMod_val_sub (EqMod.refl _ _) (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)))
      ⟨q, by omega⟩
  vertical η θ hc := by
    show F.action (K.vcomp η θ) - B (K.src2 (K.vcomp η θ)) + B (K.tgt2 (K.vcomp η θ)) =
      F.action η - B (K.src2 η) + B (K.tgt2 η) + (F.action θ - B (K.src2 θ) + B (K.tgt2 θ))
    rw [hK.src2_vcomp η θ hc, hK.tgt2_vcomp η θ hc, hF.vertical η θ hc, hc]
    exact fin_eq_of_sum
      (eqMod_val_add (eqMod_val_sub (eqMod_val_add (EqMod.refl _ _) (EqMod.refl _ _))
        (EqMod.refl _ _)) (EqMod.refl _ _))
      (eqMod_val_add (eqMod_val_add (eqMod_val_sub (EqMod.refl _ _) (EqMod.refl _ _))
        (EqMod.refl _ _)) (eqMod_val_add (eqMod_val_sub (EqMod.refl _ _) (EqMod.refl _ _))
          (EqMod.refl _ _))) (by omega)
  horizontal φ θ hs ht := by
    show F.action (K.hcomp φ θ) - B (K.src2 (K.hcomp φ θ)) + B (K.tgt2 (K.hcomp φ θ)) +
        (F.compositor (K.src2 φ) (K.src2 θ) hs - B (K.src2 φ) - B (K.src2 θ) +
          B (K.comp1 (K.src2 φ) (K.src2 θ))) =
      F.compositor (K.tgt2 φ) (K.tgt2 θ) ht - B (K.tgt2 φ) - B (K.tgt2 θ) +
          B (K.comp1 (K.tgt2 φ) (K.tgt2 θ)) +
        (F.action φ - B (K.src2 φ) + B (K.tgt2 φ)) + (F.action θ - B (K.src2 θ) + B (K.tgt2 θ))
    rw [hK.src2_hcomp φ θ hs, hK.tgt2_hcomp φ θ hs]
    obtain ⟨q, hq⟩ := dvd_of_eqMod (eqMod_of_add_eq_add_add (hF.horizontal φ θ hs ht)
      (EqMod.refl _ _) (EqMod.refl _ _) (EqMod.refl _ _) (EqMod.refl _ _) (EqMod.refl _ _))
    exact fin_eq_of_sum_dvd
      (eqMod_val_add (eqMod_val_add (eqMod_val_sub (EqMod.refl _ _) (EqMod.refl _ _))
        (EqMod.refl _ _)) (eqMod_val_add (eqMod_val_sub (eqMod_val_sub (EqMod.refl _ _)
          (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)))
      (eqMod_val_add (eqMod_val_add (eqMod_val_add (eqMod_val_sub (eqMod_val_sub
        (EqMod.refl _ _) (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _))
          (eqMod_val_add (eqMod_val_sub (EqMod.refl _ _) (EqMod.refl _ _)) (EqMod.refl _ _)))
        (eqMod_val_add (eqMod_val_sub (EqMod.refl _ _) (EqMod.refl _ _)) (EqMod.refl _ _)))
      ⟨q, by omega⟩

end Twist

/-! ## 2. The twist inverts the normalisation, on the total category -/

section Total

variable {G : TwoCategoryData} {A : ActionData G} {m : Nat}

/-- **A cochain that vanishes at the canonical arrows** (support; ledger L.encoding; H8-13c,
l. 29: "B vanishes on pure lift and pure vertical arrows"): `0` at every vertical arrow `V_h` and
every lift `ℓ_u(a)` of `∫_Γ A`. -/
def Vanishes (hG : G.IsStrict) (hA : A.IsStrict) (B : TotalArrow G A → Fin m) : Prop :=
  (∀ h : A.Arrow, (B (TotalArrow.vertical hG hA h)).val = 0) ∧
    ∀ (u : G.Cell1) (a : A.Point) (ha : A.over a = G.src1 u),
      (B (TotalArrow.lift hA u a ha)).val = 0

/-- **A cochain that vanishes is `0` at the identities** (support; ledger L.encoding): the
identity of `a` is the vertical arrow `V_(1_a)`, as in #563's `vertical_id`. -/
theorem Vanishes.id1 {hG : G.IsStrict} {hA : A.IsStrict} {B : TotalArrow G A → Fin m}
    (hB : Vanishes hG hA B) (a : A.Point) : (B (TotalArrow.identity hG hA a)).val = 0 := by
  have e : TotalArrow.vertical hG hA (A.id a) = TotalArrow.identity hG hA a :=
    TotalArrow.ext (hA.src_id a) (by
      show G.id1 (A.over (A.src (A.id a))) = G.id1 (A.over a)
      rw [hA.src_id]) rfl
  rw [← e]
  exact hB.1 _

variable [DecidableEq A.Point] [DecidableEq G.Cell1] [DecidableEq A.Arrow] {hG : G.IsStrict}
  {hA : A.IsStrict}

/-- **The correcting cochain of a normal-unit pseudofunctor vanishes** (support; ledger
L.encoding; H8-13c, l. 29: "B vanishes on pure lift and pure vertical arrows"): #567's
`CentralComparisonGate.correction_vertical` and `correction_lift`. -/
theorem vanishes_correction (β : PseudofunctorData (total G A hG hA) m) (hN : β.NormalUnit) :
    Vanishes hG hA (correction β) :=
  ⟨correction_vertical β hN, fun u a ha => correction_lift β hN u a ha⟩

/-- **The correcting cochain of a twist is the cochain** (support; ledger L.encoding; porter
H8G's report: "correction(twist F B) = B"): at `(u, h) = V_h ∘ ℓ_u(a)`, the compositor of
`twist F B` is `C_F(V_h, ℓ_u(a)) − B(V_h) − B(ℓ_u(a)) + B(u, h)`, whose first three terms are
`0` for a factorisation-normal `F` and a cochain that vanishes. -/
theorem correction_twist (F : PseudofunctorData (total G A hG hA) m) (B : TotalArrow G A → Fin m)
    (hF : F.FactorisationNormal) (hB : Vanishes hG hA B) (f : TotalArrow G A) :
    correction (twist F B) f = B f := by
  show F.compositor (TotalArrow.vertical hG hA f.arrow)
      (TotalArrow.lift hA f.cell f.point f.over_point) (TotalArrow.factor_composable hG hA f) -
    B (TotalArrow.vertical hG hA f.arrow) - B (TotalArrow.lift hA f.cell f.point f.over_point) +
    B ((total G A hG hA).comp1 (TotalArrow.vertical hG hA f.arrow)
      (TotalArrow.lift hA f.cell f.point f.over_point)) = B f
  rw [factor hG hA f]
  exact fin_eq_of_sum (eqMod_val_add (eqMod_val_sub (eqMod_val_sub (eqMod_val_zero (hF f))
    (eqMod_val_zero (hB.1 _))) (eqMod_val_zero (hB.2 _ _ _))) (EqMod.refl _ _)) (EqMod.refl _ _)
    (by omega)

/-- **The normalisation of a twist is the data twisted** (support; ledger L.encoding; porter
H8G's report: "N(twist F B) = F"): `N (twist F B) = twist F B + δB = F`, the correcting cochain
being `B` (`correction_twist`). *An equality of pseudofunctor data*. -/
theorem normalise_twist (F : PseudofunctorData (total G A hG hA) m) (B : TotalArrow G A → Fin m)
    (hF : F.FactorisationNormal) (hB : Vanishes hG hA B) : normalise (twist F B) = F := by
  apply PseudofunctorData.eq_of_values
  · intro g f h
    show (twist F B).compositor g f h + correction (twist F B) g + correction (twist F B) f -
      correction (twist F B) ((total G A hG hA).comp1 g f) = F.compositor g f h
    rw [correction_twist F B hF hB g, correction_twist F B hF hB f,
      correction_twist F B hF hB ((total G A hG hA).comp1 g f)]
    show F.compositor g f h - B g - B f + B ((total G A hG hA).comp1 g f) + B g + B f -
      B ((total G A hG hA).comp1 g f) = F.compositor g f h
    exact fin_eq_of_sum (eqMod_val_sub (eqMod_val_add (eqMod_val_add (eqMod_val_add
      (eqMod_val_sub (eqMod_val_sub (EqMod.refl _ _) (EqMod.refl _ _)) (EqMod.refl _ _))
        (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)
      (by omega)
  · intro Θ
    show (twist F B).action Θ + correction (twist F B) Θ.source -
      correction (twist F B) Θ.target = F.action Θ
    rw [correction_twist F B hF hB Θ.source, correction_twist F B hF hB Θ.target]
    show F.action Θ - B Θ.source + B Θ.target + B Θ.source - B Θ.target = F.action Θ
    exact fin_eq_of_sum (eqMod_val_sub (eqMod_val_add (eqMod_val_add (eqMod_val_sub
      (EqMod.refl _ _) (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _))
      (EqMod.refl _ _) (by omega)

/-- **The twist of the normalisation by the correcting cochain is the pseudofunctor** (support;
ledger L.encoding; porter H8G's report: "twist (N β) (correction β) = β"; H8-12e, l. 23:
"c_N=c+δb"): `N β − δB = β + δB − δB`. *An equality of pseudofunctor data*, for all data. -/
theorem twist_normalise (β : PseudofunctorData (total G A hG hA) m) :
    twist (normalise β) (correction β) = β := by
  apply PseudofunctorData.eq_of_values
  · intro g f h
    show β.compositor g f h + correction β g + correction β f -
        correction β ((total G A hG hA).comp1 g f) - correction β g - correction β f +
      correction β ((total G A hG hA).comp1 g f) = β.compositor g f h
    exact fin_eq_of_sum (eqMod_val_add (eqMod_val_sub (eqMod_val_sub (eqMod_val_sub
      (eqMod_val_add (eqMod_val_add (EqMod.refl _ _) (EqMod.refl _ _)) (EqMod.refl _ _))
        (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)
      (by omega)
  · intro Θ
    show β.action Θ + correction β Θ.source - correction β Θ.target - correction β Θ.source +
      correction β Θ.target = β.action Θ
    exact fin_eq_of_sum (eqMod_val_add (eqMod_val_sub (eqMod_val_sub (eqMod_val_add
      (EqMod.refl _ _) (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _)) (EqMod.refl _ _))
      (EqMod.refl _ _) (by omega)

/-- **The normal-unit pseudofunctors over a factorisation-normal one are its twists** (support;
ledger L.encoding; H8-12e, l. 31: "normalization yields eight triples, each with two original
tables, two distinct coboundaries"): for a factorisation-normal `F` and a normal-unit `β`,
`N β = F` iff `β = twist F B` for a cochain `B` that vanishes, the correcting cochain of `β`
(`twist_normalise`, `normalise_twist`). -/
theorem normalise_eq_iff {F β : PseudofunctorData (total G A hG hA) m}
    (hF : F.FactorisationNormal) (hβ : β.NormalUnit) :
    normalise β = F ↔ ∃ B, Vanishes hG hA B ∧ β = twist F B :=
  ⟨fun e => ⟨correction β, vanishes_correction β hβ, by rw [← e]; exact (twist_normalise β).symm⟩,
    fun ⟨B, hB, e⟩ => by rw [e]; exact normalise_twist F B hF hB⟩

/-- **Twists are equal only with equal data and cochains** (support; ledger L.encoding): for
factorisation-normal data and cochains that vanish, the normalisation recovers the data
(`normalise_twist`) and the correcting cochain the cochain (`correction_twist`). -/
theorem twist_inj {F F' : PseudofunctorData (total G A hG hA) m}
    {B B' : TotalArrow G A → Fin m} (hF : F.FactorisationNormal) (hF' : F'.FactorisationNormal)
    (hB : Vanishes hG hA B) (hB' : Vanishes hG hA B') (e : twist F B = twist F' B') :
    F = F' ∧ B = B' :=
  ⟨(normalise_twist F B hF hB).symm.trans ((congrArg normalise e).trans
      (normalise_twist F' B' hF' hB')),
    funext fun f => (correction_twist F B hF hB f).symm.trans
      ((congrArg (fun β => correction β f) e).trans (correction_twist F' B' hF' hB' f))⟩

end Total

end CentralComparisonTwist

end TranscendentalSyntax.MLL.CaseTyped
