import Experiments.LocalisedStellar.Completeness

/-!
# The localised stellar model: examples of polarised completeness

Instances of `LocalisedStellar.Completeness` ((V0) in #58, C3) at three one-formula sequents, each
with the one link from the leaf of the formula's left operand, a leaf of `X₀`, to the leaf of its
right operand, a negative literal: so the linking is polarised. They have no metatheory of their
own. Like the model's other examples, they live in `Experiments` beside the model (role X):
`Calibration` calibrates the published sources, and does not import experimental modules.

- **A typed, correct linking is accepted.** In `⊢ X₀ ⅋ X₀^⊥` the link joins dual atoms and the
  structure is `CorrectMLL`, so its polarised vehicle is a member of `⟦⊢ X₀ ⅋ X₀^⊥⟧ᵒ`
  (`typed_par_mem_sequent`): the converse direction of `oneLinkingVehicle_mem_sequent_iff`, which
  is soundness.
- **A typed, incorrect linking is rejected**, by the switching tests (obligation B). In
  `⊢ X₀ ⊗ X₀^⊥` the same link joins dual atoms, but with the tensor it closes a cycle: the
  structure is not `CorrectMLL`, so the vehicle is not a member (`incorrect_tensor_not_mem_sequent`,
  through `correctMLL_of_mem_sequent`).
- **A correct, mistyped linking is rejected**, by the tests (obligation A). In `⊢ X₀ ⅋ X₁^⊥` the
  structure is `CorrectMLL`, but the link joins `X₀` to `X₁^⊥`, not to `X₀^⊥`: the linking does
  not join dual atoms, so the vehicle is not a member (`mistyped_par_not_mem_sequent`, through
  `joinsDual_of_mem_sequent`). The axiom's case, `⊢ Xᵢ, Xⱼ^⊥`, is
  `mistyped_vehicle_not_mem_sequent` (`LocalisedStellar.AtomsExamples`), from atomic typing; here
  the indices are compared under a par, through the adapted switching tests.

The structures' correctness and incorrectness are checked by `decide`, the linkings by `decide` on
`IsLinking`'s permutation.

Scope: the localised stellar model of `LocalisedStellar.Core`, under the hypotheses H1–H4 that its
header states with their support; counting classes, on the library's ray-injective execution. Not
ES2022 as printed, and no equivalence with ES2022's semantics is claimed. These instances are new:
the research probe `Probe/V0Completeness.lean` has none of its polarised theorem.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellarExamples

open SourceStellar LocalisedStellar
open ProofLikeStructure (JoinsDual)

/-- **The typed linking of `⊢ X₀ ⅋ X₀^⊥` is accepted**: its polarised vehicle is a member of the
sequent's interpretation, since the link joins dual atoms and the structure is `CorrectMLL`. -/
theorem typed_par_mem_sequent :
    sequent [.par (.atom 0) (.negAtom 0)] (oneLinkingVehicle [((0, [.left]), (0, [.right]))]) :=
  (oneLinkingVehicle_mem_sequent_iff (List.cons_ne_nil _ _) (by unfold IsLinking; decide)
      fun _ he => by
        obtain rfl := List.mem_singleton.mp he
        exact ⟨⟨0, _, rfl, rfl⟩, 0, _, rfl, rfl⟩).mpr
    ⟨fun _ he => by
        obtain rfl := List.mem_singleton.mp he
        exact ⟨.atom 0, ⟨_, rfl, rfl⟩, rfl, _, rfl, rfl⟩,
      by decide⟩

/-- **A typed, incorrect linking is rejected**: in `⊢ X₀ ⊗ X₀^⊥` the link joins dual atoms, but
the structure is not `CorrectMLL`, and the polarised vehicle is not a member. -/
theorem incorrect_tensor_not_mem_sequent :
    JoinsDual [.tensor (.atom 0) (.negAtom 0)] [((0, [.left]), (0, [.right]))] ∧
      (structureOf [.tensor (.atom 0) (.negAtom 0)] [((0, [.left]), (0, [.right]))]).CorrectMLL =
        false ∧
      ¬ sequent [.tensor (.atom 0) (.negAtom 0)]
        (oneLinkingVehicle [((0, [.left]), (0, [.right]))]) := by
  have hc : (structureOf [.tensor (.atom 0) (.negAtom 0)]
      [((0, [.left]), (0, [.right]))]).CorrectMLL = false := by decide
  refine ⟨fun _ he => ?_, hc, fun h => ?_⟩
  · obtain rfl := List.mem_singleton.mp he
    exact ⟨.atom 0, ⟨_, rfl, rfl⟩, rfl, _, rfl, rfl⟩
  · have := correctMLL_of_mem_sequent (by unfold IsLinking; decide) (fun _ he => by
      obtain rfl := List.mem_singleton.mp he
      exact ⟨⟨0, _, rfl, rfl⟩, 0, _, rfl, rfl⟩) h
    rw [hc] at this
    cases this

/-- **A correct, mistyped linking is rejected**: in `⊢ X₀ ⅋ X₁^⊥` the structure is `CorrectMLL`,
but the link does not join dual atoms, and the polarised vehicle is not a member. -/
theorem mistyped_par_not_mem_sequent :
    ¬ JoinsDual [.par (.atom 0) (.negAtom 1)] [((0, [.left]), (0, [.right]))] ∧
      (structureOf [.par (.atom 0) (.negAtom 1)] [((0, [.left]), (0, [.right]))]).CorrectMLL =
        true ∧
      ¬ sequent [.par (.atom 0) (.negAtom 1)]
        (oneLinkingVehicle [((0, [.left]), (0, [.right]))]) := by
  have hd : ¬ JoinsDual [.par (.atom 0) (.negAtom 1)] [((0, [.left]), (0, [.right]))] := by
    intro h
    obtain ⟨C, ⟨B, hB, hC⟩, -, ⟨B', hB', hC'⟩⟩ := h _ (List.mem_singleton.mpr rfl)
    cases hB; cases hB'; cases hC; cases hC'
  refine ⟨hd, by decide, fun h => hd ?_⟩
  exact joinsDual_of_mem_sequent (by unfold IsLinking; decide) (fun _ he => by
    obtain rfl := List.mem_singleton.mp he
    exact ⟨⟨0, _, rfl, rfl⟩, 1, _, rfl, rfl⟩) h

end TranscendentalSyntax.MLL.LocalisedStellarExamples
