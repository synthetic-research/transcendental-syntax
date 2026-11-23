import Experiments.LocalisedStellar.Associativity

/-!
# The localised stellar model: examples of the two-conclusion par

Instances of `LocalisedStellar.Associativity` ((V0) in #58, C3) at the axiom, with no metatheory of
their own. Like `LocalisedStellar.Examples`, they live in `Experiments` beside the model (role X):
`Calibration` calibrates the published sources, and does not import experimental modules.

- **The axiom in the local par.** For two conclusions the sequent interpretation is the local par
  of its formulas (`sequent_two`), so the polarised vehicle of the axiom `⊢ Xᵢ, Xᵢ^⊥` is a member
  of `⟦Xᵢ⟧ ⅋ ⟦Xᵢ^⊥⟧` at the roots (`ax_oneVehicle_mem_par`), and for `i ≠ j` the vehicle of the
  one-pair linking of `⊢ Xᵢ, Xⱼ^⊥` is not a member of `⟦Xᵢ⟧ ⅋ ⟦Xⱼ^⊥⟧`
  (`mistyped_vehicle_not_mem_par`). These are the two cases of `LocalisedStellar.AtomsExamples`,
  read through the local par instead of the n-ary interpretation.

Scope: the localised stellar model of `LocalisedStellar.Core`, under the hypotheses H1–H4 that its
header states with their support; counting classes, on the library's ray-injective execution. Not
ES2022 as printed, and no equivalence with ES2022's semantics is claimed.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellarExamples

open SourceStellar LocalisedStellar

/-- **The axiom's polarised vehicle is a member of `⟦Xᵢ⟧ ⅋ ⟦Xᵢ^⊥⟧`**, the local par of the two
conclusions at the roots. -/
theorem ax_oneVehicle_mem_par (i : Nat) :
    par (formulaSites (.atom i) (0, [])) (formulaSites (.negAtom i) (1, []))
      (interp (.atom i) (0, [])) (interp (.negAtom i) (1, [])) (Derivation.ax i).oneVehicle :=
  sequent_two (.atom i) (.negAtom i) ▸ typed_realised (u := (0, [])) (v := (1, [])) (by decide) i

/-- **The vehicle of the mistyped linking of `⊢ Xᵢ, Xⱼ^⊥` is not a member of `⟦Xᵢ⟧ ⅋ ⟦Xⱼ^⊥⟧`**,
for `i ≠ j`. -/
theorem mistyped_vehicle_not_mem_par {i j : Nat} (hij : i ≠ j) :
    ¬ par (formulaSites (.atom i) (0, [])) (formulaSites (.negAtom j) (1, []))
      (interp (.atom i) (0, [])) (interp (.negAtom j) (1, []))
      (vehicle [.atom i, .negAtom j] [((0, []), (1, []))]) :=
  sequent_two (.atom i) (.negAtom j) ▸
    mistyped_rejected (u := (0, [])) (v := (1, [])) (by decide) hij

end TranscendentalSyntax.MLL.LocalisedStellarExamples
