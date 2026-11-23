import Experiments.LocalisedStellar.SourceUniverse

/-!
# The localised stellar model: examples outside its universe

Instances of `LocalisedStellar.SourceUniverse` ((V0) in #58, C3) at the root placement of the
axiom `⊢ Xᵢ, Xᵢ^⊥`, and its transplanted notions against the library's, with no metatheory of
their own. Like the model's other examples, they live in `Experiments` beside the model (role X):
`Calibration` calibrates the published sources, and does not import experimental modules.

- **The transplanted notions are the library's.** Orthogonality over all constellations is
  Def 5.1's `⊥^1`, counting classes, for all colours (`orthogonalUniv_eq`), and the joint par is
  the library's par relative to the joint universe, `PreBehaviour.parIn`
  (`jointPar_eq_parIn`), both by definition.
- **Def 5.14 at the axiom, in the model and over all constellations.** For all colours, ES2022's
  default, the tests of the two conclusions of `⊢ Xᵢ, Xᵢ^⊥` share no variable in the strictest
  reading of Def 3.15, while their counterparts over all constellations do share one
  (`ax_tests_disjoint_not_univ`).
- **The axiom's vehicle in the local and in the joint par.** The polarised vehicle of
  `⊢ Xᵢ, Xᵢ^⊥` is a member of `⟦⊢ Xᵢ, Xᵢ^⊥⟧ᵒ`, whose par negates each conclusion at its own site,
  and not of the joint par of `⟦Xᵢ⟧` and `⟦Xᵢ^⊥⟧` at the root addresses
  (`ax_oneVehicle_sequent_not_jointPar`).

Scope: the localised stellar model of `LocalisedStellar.Core`, under the hypotheses H1–H4 that its
header states with their support, and its counterparts over all constellations and in the joint
universe; counting classes, on the library's ray-injective execution; Def 3.15 in the two readings
of `SharedVariables`, neither claimed to be the published definition. Not ES2022 as printed, and
no equivalence with ES2022's semantics is claimed.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellarExamples

open SourceStellar LocalisedStellar

/-- **Orthogonality over all constellations is Def 5.1's `⊥^1` for all colours**, counting classes,
by definition. -/
theorem orthogonalUniv_eq : OrthogonalUniv = OrthogonalOneClasses fun _ _ => True := rfl

/-- **The joint par is the library's par relative to the joint universe**, by definition: every
orthogonal taken in `𝒰ᵒ_{u,v}`. -/
theorem jointPar_eq_parIn (u v : SequentVertex) (A B : PreBehaviour signature) :
    jointPar u v A B =
      PreBehaviour.parIn (Universe (jointSites u v)) (Orthogonal (jointSites u v)) A B :=
  rfl

/-- **Def 5.14 at the tests of `⊢ Xᵢ, Xᵢ^⊥`**, for all colours, in the strictest reading: in the
model the tests of its two conclusions are disjoint, and their counterparts over all
constellations are not. -/
theorem ax_tests_disjoint_not_univ (i : Nat) :
    PreBehaviour.VariableDisjoint SharedStrict (fun _ _ => True) (tests (.atom i) (0, []))
        (tests (.negAtom i) (1, [])) ∧
      ¬ PreBehaviour.VariableDisjoint SharedStrict (fun _ _ => True)
        (negUniv (basisUniv i (.address (0, []))))
        (negUniv (negUniv (basisUniv i (.address (1, []))))) :=
  ⟨(conclusions_variableDisjoint_strict (.atom i) (.negAtom i) (by decide) _).2,
    (axiom_not_disjoint_all (u := (0, [])) (v := (1, [])) (by decide) i).1⟩

/-- **The axiom's polarised vehicle is in `⟦⊢ Xᵢ, Xᵢ^⊥⟧ᵒ` and not in the joint par** of its two
conclusions at the root addresses. -/
theorem ax_oneVehicle_sequent_not_jointPar (i : Nat) :
    sequent [.atom i, .negAtom i] (Derivation.ax i).oneVehicle ∧
      ¬ jointPar (0, []) (1, []) (interp (.atom i) (0, [])) (interp (.negAtom i) (1, []))
        (Derivation.ax i).oneVehicle :=
  ⟨typed_realised (u := (0, [])) (v := (1, [])) (by decide) i,
    wire_not_jointPar (u := (0, [])) (v := (1, [])) (by decide) i⟩

end TranscendentalSyntax.MLL.LocalisedStellarExamples
