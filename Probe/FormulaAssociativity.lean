import Probe.AssocLeft

/-!
# Probe (research only, #58 C3): the local par is associative on formulas

The target of the formula-associativity probes (stage F7, branch
`research/c3-v0-formula-associativity`). For all MLL formulas `C₁`, `C₂`, `C₃` at the root placement
of `⊢ C₁, C₂, C₃` (addresses `(0, [])`, `(1, [])`, `(2, [])`), under `hMGU`:

`⟦C₁⟧ ⅋ (⟦C₂⟧ ⅋ ⟦C₃⟧) = ⟦⊢ C₁, C₂, C₃⟧ᵒ = (⟦C₁⟧ ⅋ ⟦C₂⟧) ⅋ ⟦C₃⟧`,

equalities of pre-behaviours (`sequent_eq_rootRight`, `sequent_eq_rootLeft`, `par_assoc`): the local
par of the localised stellar model is associative on the interpretations of formulas, and the
n-ary interpretation of a three-formula sequent is its iterated par, either way. On arbitrary
behaviours at apart sites the local par is not associative (`LocalisedStellar.par_not_assoc`: with
`¬{∅}^⊥⊥` as one operand, which is no formula's interpretation, a black hole lies in one bracketing
and not the other).

**The proof, in outline** (#58 issuecomment-7124299562 and its follow-ups). The two inclusions of
the sequent in the bracketings are new; the others are `right_subset_sequent` and
`left_subset_sequent`. For a member `Φ` of the sequent and a test `t₁` of `C₁`, the contraction of
`Φ ⊎ t₁` at `C₁`'s sites (track C's `contracted`, an explicit `Ex_{L₁}(Φ ⊎ t₁)`), frozen there
(track C's `freeze`), is a member of `P₂₃` (preservation); and every test `u` of `P₂₃` orthogonal to
it is orthogonal to `Φ ⊎ t₁` (reflection). Both rest on trees: the normal forms of the members of a
sequent (stages 1–7), track B's partition theorem at the root placement, and the gluing of
partitions; and on track C's execution of solvable forests, with no link lost. The left bracketing
contracts `C₃`'s sites instead.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL formulas
without units, at the root placement of a three-formula sequent. `hMGU` (the library's standing
assumption: principal unifiers for single equations) is the only hypothesis. The tensor follows by
duality (`Probe.TensorAssociativity`). Not claimed here: sequents of four or more formulas, and
other placements.
-/

namespace TranscendentalSyntax.MLL.ProbeFormulaAssociativity

open SourceStellar LocalisedStellar
open LocalisedStellar.RelocPar (rootRight rootLeft)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **F7: the two bracketings are equal**, `⟦C₁⟧ ⅋ (⟦C₂⟧ ⅋ ⟦C₃⟧) = (⟦C₁⟧ ⅋ ⟦C₂⟧) ⅋ ⟦C₃⟧` at the
root placement, under `hMGU`. -/
theorem rootRight_eq_rootLeft (C₁ C₂ C₃ : Formula) : rootRight C₁ C₂ C₃ = rootLeft C₁ C₂ C₃ :=
  (sequent_eq_rootRight hMGU C₁ C₂ C₃).symm.trans (sequent_eq_rootLeft hMGU C₁ C₂ C₃)

include hMGU in
/-- **F7, with the local pars written out**: the local par is associative on the interpretations
of formulas at the root placement, each operand negated at its own sites. -/
theorem par_assoc (C₁ C₂ C₃ : Formula) :
    par (formulaSites C₁ (0, [])) (sitesUnion (formulaSites C₂ (1, [])) (formulaSites C₃ (2, [])))
        (interp C₁ (0, []))
        (par (formulaSites C₂ (1, [])) (formulaSites C₃ (2, [])) (interp C₂ (1, []))
          (interp C₃ (2, []))) =
      par (sitesUnion (formulaSites C₁ (0, [])) (formulaSites C₂ (1, []))) (formulaSites C₃ (2, []))
        (par (formulaSites C₁ (0, [])) (formulaSites C₂ (1, [])) (interp C₁ (0, []))
          (interp C₂ (1, [])))
        (interp C₃ (2, [])) :=
  rootRight_eq_rootLeft hMGU C₁ C₂ C₃

include hMGU in
/-- **The n-ary interpretation of `⊢ C₁, C₂, C₃` is its iterated par, both ways**:
`⟦C₁⟧ ⅋ (⟦C₂⟧ ⅋ ⟦C₃⟧) = ⟦⊢ C₁, C₂, C₃⟧ᵒ = (⟦C₁⟧ ⅋ ⟦C₂⟧) ⅋ ⟦C₃⟧`. -/
theorem rootRight_eq_sequent_eq_rootLeft (C₁ C₂ C₃ : Formula) :
    rootRight C₁ C₂ C₃ = sequent [C₁, C₂, C₃] ∧ sequent [C₁, C₂, C₃] = rootLeft C₁ C₂ C₃ :=
  ⟨(sequent_eq_rootRight hMGU C₁ C₂ C₃).symm, sequent_eq_rootLeft hMGU C₁ C₂ C₃⟩

end TranscendentalSyntax.MLL.ProbeFormulaAssociativity
