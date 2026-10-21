import TranscendentalSyntax.ContractionVariableForm
import TranscendentalSyntax.DiagramCorrectness

/-!
# Exact constellations have only correct diagrams

ES2022 Def 3.9 calls a constellation **exact** when every equation induced by
an edge of its dependency graph has the shape `t = t`. Lemma 3.13 states
`Diags_A(Φ) = CSatDiags_A(Φ)` for an exact Φ. Its proof shows that every
diagram is correct: each equation equates two renamings of one term, so the
diagram's solution "must always be a renaming".

What the proof needs is weaker than exactness: that the two sides of each
equation have the same skeleton (`ScopedTerm.VariableSkeleton`). Then the
substitution sending every variable to one variable solves every equation at
once (`DiagramOver.correct2022_of_skeletons`), and exactness is a special case
(`DiagramOver.correct2022_of_exact`).

Source scope:
- **Exactness** is stated on a raw presentation of the constellation
  (`RawConstellation.Exact`), as Def 3.9 reads literally: the two rays of each
  dependency edge have the same underlying term, in their stars' own variable
  names. Since stars are taken up to α, that reading depends on the
  representatives; the skeleton condition does not.
- **What Lemma 3.13 states** is more than its proof shows. Taken literally,
  `Diags_A(Φ) = CSatDiags_A(Φ)` says every diagram is also saturated, which
  fails. In the exact constellation with `[+c]` at index `0` and `[−c]` at every
  other index, the one-vertex diagram `[+c]` is correct but not saturated: it
  extends to the diagram linking it to the `[−c]` at index `1`
  (`SaturationExamples.lemma3_13_statement_fails`).
  The result here is the proof's content: every diagram is correct (ES2022
  Def 2.23).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-- An **exact** constellation (ES2022 Def 3.9), on a raw presentation: the two
rays of every dependency edge have the same underlying term. -/
def RawConstellation.Exact (Φ : RawConstellation σ) (A : Bool → Nat → Prop) : Prop :=
  ∀ d : DependencyEdge Φ A, Term.underlying d.left.value = Term.underlying d.right.value

variable {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- **A diagram whose equations each have two sides with the same skeleton is
correct**: sending every variable to one variable solves them all. -/
theorem DiagramOver.correct2022_of_skeletons (δ : DiagramOver Ψ A)
    (h : ∀ e, ScopedTerm.VariableSkeleton (δ.underlyingEquation e).lhs =
      ScopedTerm.VariableSkeleton (δ.underlyingEquation e).rhs) :
    δ.correct2022 := by
  obtain ⟨hpos, -⟩ := δ.diagram.connected
  let anchor : Fin δ.diagram.presentation.graph.vertexCount := ⟨0, hpos⟩
  refine ⟨fun _ _ => ScopedTerm.var anchor 0, fun e => ?_⟩
  change ScopedTerm.subst (fun _ _ => ScopedTerm.var anchor 0) (δ.underlyingEquation e).lhs =
    ScopedTerm.subst (fun _ _ => ScopedTerm.var anchor 0) (δ.underlyingEquation e).rhs
  rw [ScopedTerm.subst_constant_eq_skeleton anchor, ScopedTerm.subst_constant_eq_skeleton anchor,
    h e]

/-- **ES2022 Lemma 3.13, the content of its proof**: every diagram over an exact
constellation is correct. -/
theorem DiagramOver.correct2022_of_exact (δ : DiagramOver Ψ A)
    (h : δ.raw.Exact A) : δ.correct2022 :=
  δ.correct2022_of_skeletons fun e => by
    change ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm _ _) =
      ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm _ _)
    rw [h (δ.diagram.presentation.map.edge e)]
    exact ScopedTerm.variableSkeleton_fromTerm _ _ _

end TranscendentalSyntax.SourceStellar
