import TranscendentalSyntax.TrackBTemplateFanFreePort
import TranscendentalSyntax.TrackBFinitePushforward

/-!
# Track B — exact 2022-style template-simple ground output fibre

For Φ = [a,+c]+[-c]₁+[-c]₂, the template-simple source domain
has one saturated class: the common two-edge fan. This module
qualifies that class by correct2022 and an actual principal solution
with a genuinely free ground-a ray, independently of the earlier
ray-injective (2020-style) qualified two-class carrier.

Thus the COMPLETE selected domains have different output-witness
counts even though the residual ground value is the same.

No theorem here identifies either selected source carrier with
published Ex, its derivation-history indexing, or its orthogonality.
-/

namespace TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity

/-- A concrete free-ray witness at the canonical fan's neutral a port.
The source ray is an actual indexed ray, not an extensional residual
invented for the counting example. -/
private def fanGroundRay : templateFan.FreeRayWitness where
  port := ⟨(0 : Fin 3), 0⟩
  ray := {
    count := 2
    star := centre
    found := by rfl
    index := 0
  }
  position_eq := rfl
  free := template_fan_a_free

/-- Any principal solution, including one different from the
explicitly displayed identity principal solution, fixes the neutral
ground a ray. -/
theorem fanEveryPrincipalActualisesGroundA
    (u : templateFan.PrincipalProblemSolution) :
    u.actualiseAt fanGroundRay =
      ScopedTerm.fromTerm (0 : Fin 3) a := by
  change ScopedTerm.subst u.substitution
    (ScopedTerm.fromTerm (0 : Fin 3) a) =
    ScopedTerm.fromTerm (0 : Fin 3) a
  simp [a, ScopedTerm.fromTerm, ScopedTerm.subst]
  all_goals
    apply congrArg (ScopedTerm.app (.plain 1))
    funext i
    exact Fin.elim0 i

/-- The free port of every concrete fan free-ray witness is the
canonical neutral port; no new output occurrence is contributed
by alternative proofs of raw ray lookup. -/
theorem fanEveryPrincipalEveryFreeRayActualisesGroundA
    (u : templateFan.PrincipalProblemSolution)
    (w : templateFan.FreeRayWitness) :
    u.actualiseAt w =
      ScopedTerm.fromTerm (0 : Fin 3) a := by
  let pw : {p : RayPort templateFan.diagram.presentation.graph //
    FreePort templateFan p} := ⟨w.port, w.free⟩
  let pa : {p : RayPort templateFan.diagram.presentation.graph //
    FreePort templateFan p} := ⟨fanGroundRay.port, fanGroundRay.free⟩
  have hp : pw = pa := by
    apply Subtype.ext
    exact templateFan_only_free w.port w.free
  have hv : u.actualisation pw = u.actualisation pa :=
    congrArg u.actualisation hp
  have hw : u.actualiseAt w = u.actualisation pw :=
    (u.actualisation_witness w).symm
  have ha : u.actualisation pa = u.actualiseAt fanGroundRay :=
    u.actualisation_witness fanGroundRay
  exact (hw.trans hv).trans
    (ha.trans (fanEveryPrincipalActualisesGroundA u))

/-- A chosen source-class-indexed candidate output occurrence in
the 2022-style template-simple diagram domain. Representatives,
principal solutions, and free rays are existential *evidence*, not
separately counted output positions. -/
def TemplateQualifiedGroundA
    (d : SourceDiagram (quotientOfRaw Φ) C) : Prop :=
  TemplateSimpleGroundSaturated d ∧ d.correct2022 ∧
    ∃ δ : DiagramOver (quotientOfRaw Φ) C,
      sourceDiagramOf δ = d ∧
      ∃ (u : δ.PrincipalProblemSolution) (w : δ.FreeRayWitness),
        u.actualiseAt w = ScopedTerm.fromTerm w.port.vertex a

/-- Exact global 2022-style candidate census: a source class is
qualified by correct saturation and a principal ground-a residual
IFF it is the unique canonical two-edge fan class. There is no
finite-candidate or source graph-size hypothesis in this theorem. -/
theorem templateQualifiedGroundA_iff_fan
    (d : SourceDiagram (quotientOfRaw Φ) C) :
    TemplateQualifiedGroundA d ↔
      d = sourceDiagramOf templateFan := by
  constructor
  · intro hd
    exact (ground_templateSimple_saturated_iff_fan d).mp hd.1
  · intro h
    rw [h]
    refine ⟨templateFan_templateSimpleGroundSaturated,
      template_fan_correct2022, templateFan, rfl,
      templateFanPrincipal, fanGroundRay, ?_⟩
    exact fanEveryPrincipalActualisesGroundA templateFanPrincipal

/-- A nonempty singleton family of exact qualified diagram classes
for the 2022-style template-simple ground fragment. -/
abbrev TemplateGroundWitness :=
  {d : SourceDiagram (quotientOfRaw Φ) C // TemplateQualifiedGroundA d}

def canonicalTemplateGroundWitness : TemplateGroundWitness :=
  ⟨sourceDiagramOf templateFan,
    (templateQualifiedGroundA_iff_fan _).mpr rfl⟩

theorem templateGroundWitness_subsingleton
    (u v : TemplateGroundWitness) : u = v := by
  apply Subtype.ext
  exact (templateQualifiedGroundA_iff_fan u.val).mp u.property |>.trans
    ((templateQualifiedGroundA_iff_fan v.val).mp v.property).symm

/-- No injective function can map the entire exact two-element
ray-injective qualified witness family to the entire singleton
template-simple qualified family. This is a mathematically explicit
failure of preserving **source witness multiplicity** when changing
the diagram admissibility domain, not an assertion about published
execution output multiplicity. -/
theorem noInjectiveRayQualifiedToTemplateQualified :
    ¬ ∃ f : QualifiedGroundWitness → TemplateGroundWitness,
      Function.Injective f := by
  rintro ⟨f, hf⟩
  have heq : witnessOfBool true = witnessOfBool false :=
    hf (templateGroundWitness_subsingleton
      (f (witnessOfBool true)) (f (witnessOfBool false)))
  exact Bool.noConfusion ((witnessOfBool_bijective.1 heq))

end TranscendentalSyntax.SourceStellar.TrackBWitnessMultiplicity
