import Probe.PolycategoryTensor
import Probe.MultiplicativeExamples

/-!
# Probe (research only, #58 C3): the tensor's wires on all arrows (P4, examples)

The composition with the tensor's wires is a bijection on the admissible arrows
(`tensorWires_isTensor`), and not on all arrows. Here is a pair of formulas for which it is neither
injective nor surjective on all arrows, with no other entries: `Xᵢ^⊥` and `Xⱼ`, so that the arrows
over the duals are those over `Xᵢ, Xⱼ^⊥`. The witness is the star with an inert ray of
`Probe/AtomIdentities.lean`, an arrow over `Xᵢ, Xⱼ^⊥` with an active ray of the tests' sign at
`Xⱼ^⊥`.
- It is not the composite of any arrow (`inertStar_not_composite`).
- Read over the par of the two formulas and relocated, it has the same composite as an arrow that is
  admissible at that entry, and they are not equal (`exists_same_composite`).
So the wires are not a tensor's arrow for all arrows (`tensorWires_not_isTensor`). What holds for
all arrows is that those over the two formulas are those over their par (`isArrow_par_iff`).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent)
open ProbeFrozenCut (AdmissibleAt admissibleAt_plainSite wiredCut inertStar)

section Inert

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {x t v : SequentVertex} (i j : Nat)

/-- **The star with an inert ray is an arrow over `Xᵢ, Xⱼ^⊥`**, not admissible at `Xⱼ^⊥`. -/
theorem inertStar_isArrow (x : SequentVertex) :
    IsArrow [(.atom i, child x .left), (.negAtom j, child x .right)]
        (inertStar (child x .left) (child x .right) j) ∧
      ¬ AdmissibleAt (.negAtom j) (child x .right)
        (inertStar (child x .left) (child x .right) j) := by
  obtain ⟨h, hn⟩ := inertStar_isMorphism_at (u := child x .left) (v := child x .right) i j
    (apart_children x)
  exact ⟨isMorphism_iff_isArrow.mp h, hn⟩

/-- **It is not the composite of any arrow with the tensor's wires.** -/
theorem inertStar_not_composite {h : RawConstellation signature}
    (hap : PlacedApart [(.tensor (.negAtom i) (.atom j), t), (.tensor (.negAtom i) (.atom j), v),
      (.tensor (.negAtom i) (.atom j), x)])
    (hh : IsArrow [((Formula.tensor (.negAtom i) (.atom j)).dual, v)] h) :
    ¬ PlainSiteEquivalent
      (wiredCut hMGU (.tensor (.negAtom i) (.atom j)) t v
        (tensorWires (.negAtom i) (.atom j) x t) h)
      (inertStar (child x .left) (child x .right) j) := fun e =>
  (inertStar_isArrow i j x).2 ((admissibleAt_plainSite e).mp
    (tensorWires_comp_admissible hMGU hap hh).2)

/-- **Two arrows that are not equal, with the same composite.** -/
theorem exists_same_composite
    (hap : PlacedApart [(.tensor (.negAtom i) (.atom j), t), (.tensor (.negAtom i) (.atom j), v),
      (.tensor (.negAtom i) (.atom j), x)]) :
    ∃ h h', IsArrow [((Formula.tensor (.negAtom i) (.atom j)).dual, v)] h ∧
      IsArrow [((Formula.tensor (.negAtom i) (.atom j)).dual, v)] h' ∧
      (wiredCut hMGU (.tensor (.negAtom i) (.atom j)) t v
        (tensorWires (.negAtom i) (.atom j) x t) h').PresentationEquivalent
        (wiredCut hMGU (.tensor (.negAtom i) (.atom j)) t v
          (tensorWires (.negAtom i) (.atom j) x t) h) ∧
      ¬ PlainSiteEquivalent h h' := by
  -- the star, read over the par at `v`
  obtain ⟨hk, hn⟩ := inertStar_isArrow i j v
  have hh : IsArrow [((Formula.tensor (.negAtom i) (.atom j)).dual, v)]
      (inertStar (child v .left) (child v .right) j) :=
    (isArrow_par_iff (C := .atom i) (D := .negAtom j) hMGU (Γ := [])).mp hk
  obtain ⟨h', hh', hA, e⟩ := tensorWires_comp_completion hMGU hap hh
  refine ⟨_, h', hh, hh', e, fun e' => hn ?_⟩
  have hA' : AdmissibleAt (Formula.par (.atom i) (.negAtom j)) v h' := hA
  exact (admissibleAt_plainSite e').mpr (admissibleAt_par_iff.mp hA').2

/-- **So the tensor's wires are not a tensor's arrow for all arrows.** -/
theorem tensorWires_not_isTensor :
    ¬ IsTensor (arrowData hMGU IsArrow) (.negAtom i) (.atom j)
      (.tensor (.negAtom i) (.atom j)) (child x .left) (child x .right) t
      (tensorWires (.negAtom i) (.atom j) x t) := by
  intro T
  obtain ⟨v, Λ, hΛ, hap⟩ := IsTensor.exists_fresh_copy (arrow_laws hMGU) T []
  have hΛ' : Λ = [] := List.map_eq_nil_iff.mp hΛ
  subst hΛ'
  obtain ⟨h, hh, e⟩ := T.surjective hap (inertStar_isArrow i j x).1
  exact inertStar_not_composite hMGU i j (apart_of_tensorWires_children hap) hh e

end Inert

end TranscendentalSyntax.MLL.ProbeMultiplicative
