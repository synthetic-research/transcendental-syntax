import TranscendentalSyntax.FiniteModel.LinkOrderResidual

/-!
# Study 21 — Alpha-class invariance under equation reordering

A link permutation may change the unifier's trace but not the
principal result or the alpha-class of the ordered residual.
-/

namespace TranscendentalSyntax
namespace AlphaOutputPermutation

variable {Symbol : Type}

theorem actualiseAlpha_eq_of_perm [DecidableEq Symbol]
    (catalog : List (Star Symbol))
    (d e : OccurrenceDiagram)
    (hinstances : d.instances = e.instances)
    (hwiring : d.wiring.Perm e.wiring) :
    AlphaClass.actualiseAlpha catalog d =
      AlphaClass.actualiseAlpha catalog e := by
  have hconstraints :=
    PermutedUnification.constraints_perm
      catalog d e hinstances hwiring
  have hsame : DiagramEquivalence.SameLinks d e :=
    ⟨hinstances, fun link => hwiring.mem_iff⟩
  unfold AlphaClass.actualiseAlpha
  cases hd : TotalExecutableUnifier.solve
      (ScopedUnification.constraints catalog d) with
  | solved μ dcert =>
      cases he : TotalExecutableUnifier.solve
          (ScopedUnification.constraints catalog e) with
      | solved ν ecert =>
          have hμ : FiniteUnification.Principal
              (ScopedUnification.constraints catalog e) μ :=
            (PermutedUnification.principal_perm _ _
              hconstraints μ).mp
                (FiniteUnification.Derivation.principal dcert)
          have hν : FiniteUnification.Principal
              (ScopedUnification.constraints catalog e) ν :=
            FiniteUnification.Derivation.principal ecert
          have hclass :=
            AlphaClass.principal_alpha_class_invariant
              catalog e μ ν hμ hν
          have hres :=
            LinkOrderResidual.residualWith_sameLinks catalog hsame
              (fun occ x => μ (ScopedUnification.encode occ x))
          change some (AlphaClass.alphaClassOf
              (OccurrenceResidual.residualWith catalog d
                (fun occ x => μ (ScopedUnification.encode occ x)))) =
            some (AlphaClass.alphaClassOf
              (OccurrenceResidual.residualWith catalog e
                (fun occ x => ν (ScopedUnification.encode occ x))))
          rw [hres,hclass]
      | impossible refutation =>
          have hμ : FiniteUnification.Principal
              (ScopedUnification.constraints catalog e) μ :=
            (PermutedUnification.principal_perm _ _
              hconstraints μ).mp
                (FiniteUnification.Derivation.principal dcert)
          exact False.elim (refutation μ hμ.1)
  | impossible refutation =>
      cases he : TotalExecutableUnifier.solve
          (ScopedUnification.constraints catalog e) with
      | solved ν ecert =>
          have hν : FiniteUnification.Principal
              (ScopedUnification.constraints catalog d) ν :=
            (PermutedUnification.principal_perm _ _
              hconstraints ν).mpr
                (FiniteUnification.Derivation.principal ecert)
          exact False.elim (refutation ν hν.1)
      | impossible _ => rfl

end AlphaOutputPermutation
end TranscendentalSyntax
