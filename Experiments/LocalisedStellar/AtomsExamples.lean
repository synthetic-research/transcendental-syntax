import Experiments.LocalisedStellar.Atoms

/-!
# The localised stellar model: examples of atomic typing

Instances of `LocalisedStellar.Atoms` ((V0) in #58, C3) at the root placement of a sequent, with
no metatheory of their own. Like `LocalisedStellar.Examples`, they live in `Experiments` beside
the model (role X): `Calibration` calibrates the published sources, and does not import
experimental modules.

- **The axiom.** The polarised vehicle of the axiom `⊢ Xᵢ, Xᵢ^⊥` is a member of
  `⟦⊢ Xᵢ, Xᵢ^⊥⟧ᵒ` (`ax_oneVehicle_mem_sequent`), and so it is for all colours, ES2022's default
  selection (`ax_oneVehicle_mem_sequentFor_all`).
- **A mistyped linking.** For `i ≠ j`, the vehicle of the one-pair linking of `⊢ Xᵢ, Xⱼ^⊥`, the
  wire from the leaf of `Xᵢ` to that of `Xⱼ^⊥`, is not a member of `⟦⊢ Xᵢ, Xⱼ^⊥⟧ᵒ`
  (`mistyped_vehicle_not_mem_sequent`). In the main library's (c), over its basis `atomBasis`,
  the polarised vehicle of that linking of `⊢ X₀, X₁^⊥` is a member of `⟦⊢ X₀, X₁^⊥⟧¹`
  (`LocatedOneClassCompletenessExamples.mistyped_sequent`): there the atom indices are not
  checked.

Scope: the localised stellar model of `LocalisedStellar.Core`, under the hypotheses H1–H4 that its
header states with their support; counting classes, on the library's ray-injective execution. Not
ES2022 as printed, and no equivalence with ES2022's semantics is claimed.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellarExamples

open SourceStellar LocalisedStellar

/-- **The axiom's polarised vehicle is a member of `⟦⊢ Xᵢ, Xᵢ^⊥⟧ᵒ`**: the typed axiom at the root
placement. -/
theorem ax_oneVehicle_mem_sequent (i : Nat) :
    sequent [.atom i, .negAtom i] (Derivation.ax i).oneVehicle :=
  typed_realised (u := (0, [])) (v := (1, [])) (by decide) i

/-- **It is a member for all colours**, ES2022's default selection. -/
theorem ax_oneVehicle_mem_sequentFor_all (i : Nat) :
    sequentFor (fun _ _ => True) [.atom i, .negAtom i] (Derivation.ax i).oneVehicle :=
  typed_realisedFor (u := (0, [])) (v := (1, [])) selectsSites_all (by decide) i

/-- **The vehicle of the mistyped linking of `⊢ Xᵢ, Xⱼ^⊥` is not a member of its sequent**, for
`i ≠ j`. -/
theorem mistyped_vehicle_not_mem_sequent {i j : Nat} (hij : i ≠ j) :
    ¬ sequent [.atom i, .negAtom j] (vehicle [.atom i, .negAtom j] [((0, []), (1, []))]) :=
  mistyped_rejected (u := (0, [])) (v := (1, [])) (by decide) hij

end TranscendentalSyntax.MLL.LocalisedStellarExamples
