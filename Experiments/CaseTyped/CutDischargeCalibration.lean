import Experiments.CaseTyped.CutDischarge

/-!
# R_c⁺: cut discharge, calibrated (H3c.3, and H3c.2's regressions)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. (The full module docstring is written with the last step.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## The blank bystander (H3c.3) -/

/-- **`id_1` with a blank bystander** (calibration; ledger G1.comp; #58 record 7327471280, H3c.3:
"Adding a blank bystander"): the closed star `[+i(⋆), −o(⋆)]` and the blank star `[]`, at `0` and
`1`. The blank star has no input and no output, so the constellation is outside the per-star
arrow-shaped fragment (`not_plainArrowShape_calBystander`). -/
def calBystander : RawConstellation signature :=
  RawConstellation.ofList [groundStar unitTerm unitTerm, blankStar]

/-- **The table of `id_1`, `[+i(⋆), −o(⋆)]`** (calibration; ledger G1.comp): the one row `(⋆, ⋆)`.
-/
def calIdOne : List (Term signature × Term signature) := [(unitTerm, unitTerm)]

/-- **The bystander has no ray** (support; ledger S0.sequent). -/
theorem rayRef_calBystander_one (p : Nat) : calBystander.rayRef 1 p = none := by
  simp [RawConstellation.rayRef, calBystander, RawConstellation.ofList, blankStar]

/-- **`id_1` with a blank bystander is outside the fragment** (calibration; ledger G1.comp): its
blank star has no input. -/
theorem not_plainArrowShape_calBystander : ¬ PlainArrowShape calBystander := fun h => by
  obtain ⟨p, π, hp⟩ := h.shape.input 1 rfl
  rw [rayRef_calBystander_one] at hp
  cases hp

namespace Fixtures

/-- **The statement: a blank bystander discharges the cut and misses the boundary** (H3c.3; stated
before its proof, `Fixtures.blankBystanderDischarges_holds`; #58 record 7327471280, H3c.3: "Adding a
blank bystander gives a saturated singleton with no free cut ray, hence it discharges vacuously
but fails external boundary coverage … shows why a general execution rule cannot simply be
CutDischarged alone"): the counterexample to "cut discharge alone is an execution rule". In the
cut union of `id_1` with a blank bystander (`calBystander`) against `id_1`, at the relocations of
a composite, some correct saturated diagram discharges the cut, and no free port carries the input
`+(0)` or the output `−(1)`: off the fragment, the equivalence of `cutUnionDischarge` fails. -/
def blankBystanderDischarges : Prop :=
  ∀ (b : Nat) (ρ₀ ρ₁ : SiteRelocation), CompositeRelocations ρ₀ ρ₁ →
    ∃ δ : LinkDiagram (compositeUnion b ρ₀ ρ₁ calBystander (rowTable calIdOne)) DualD,
      δ.CorrectSaturated ∧ δ.CutDischarged (cutSites (.negAtom b) (2, []) (3, [])) ∧
      (¬ ∃ q ∈ δ.freePorts, SiteRayAt (δ.starAt q.1) q.2 true (rootSite 0)) ∧
      ¬ ∃ q ∈ δ.freePorts, SiteRayAt (δ.starAt q.1) q.2 false (rootSite 1)

end Fixtures

section Bystander

variable {b : Nat} {ρ₀ ρ₁ : SiteRelocation} {g : RawConstellation signature}

/-- **The bystander's star in the cut union has no ray** (support; ledger S0.exec): at `4 · 1`,
relocated, still blank. -/
theorem rayRef_calBystander_union (p : Nat) :
    (compositeUnion b ρ₀ ρ₁ calBystander g).rayRef (4 * 1) p = none := by
  rw [compositeUnion_rayRef_first]
  change (calBystander.mapRays ρ₀.ray).rayRef 1 p = none
  rw [RawConstellation.rayRef_mapRays, rayRef_calBystander_one]
  rfl

/-- **The bystander alone is a correct saturated diagram with no port** (support; ledger S0.exec):
no equation, and no ray to link or to leave free. -/
theorem calBystander_single :
    (LinkDiagram.single (compositeUnion b ρ₀ ρ₁ calBystander g) DualD (4 * 1)
        (compositeUnion_isSome_first (j := 1) rfl)).CorrectSaturated ∧
      ((LinkDiagram.single (compositeUnion b ρ₀ ρ₁ calBystander g) DualD (4 * 1)
        (compositeUnion_isSome_first (j := 1) rfl)).Port → False) := by
  have noRay : ∀ (k : Nat) (r : IndexedRay (compositeUnion b ρ₀ ρ₁ calBystander g) k),
      k = 4 * 1 → False := fun k r hk => by
    subst hk
    have e := r.rayRef_eq
    rw [rayRef_calBystander_union] at e
    cases e
  refine ⟨⟨LinkDiagram.single_correct _ _, LinkDiagram.single_saturated _ fun d =>
    ⟨fun h => noRay _ d.left h, fun h => noRay _ d.right h⟩⟩, fun q => ?_⟩
  · have e := LinkDiagram.rayRef_starAt _ q.1 q.2
    rw [show (LinkDiagram.single (compositeUnion b ρ₀ ρ₁ calBystander g) DualD (4 * 1)
        (compositeUnion_isSome_first (j := 1) rfl)).map.vertex q.1 = 4 * 1 from rfl,
      rayRef_calBystander_union] at e
    cases e

end Bystander

/-- **A blank bystander discharges the cut and misses the boundary** (H3c.3; calibration; ledger
G1.comp, given S0.*; the statement `Fixtures.blankBystanderDischarges`): the bystander alone
(`calBystander_single`) is correct and saturated, and has no port at all, so no free cut ray, and
no free input or output. -/
theorem Fixtures.blankBystanderDischarges_holds : Fixtures.blankBystanderDischarges := by
  intro b ρ₀ ρ₁ _
  obtain ⟨hcs, hnoport⟩ := calBystander_single (b := b) (ρ₀ := ρ₀) (ρ₁ := ρ₁)
    (g := rowTable calIdOne)
  exact ⟨_, hcs, fun q _ => (hnoport q).elim, fun ⟨q, _, _⟩ => hnoport q,
    fun ⟨q, _, _⟩ => hnoport q⟩

end TranscendentalSyntax.MLL.CaseTyped
