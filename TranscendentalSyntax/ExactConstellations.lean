import TranscendentalSyntax.ContractionVariableForm
import TranscendentalSyntax.DiagramCorrectness
import TranscendentalSyntax.PresentationTransport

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
  representatives (`Calibration.ExactPresentations`); the skeleton condition
  does not (`RawConstellation.SkeletonExact.rename`), nor on the order of each
  star's rays or the indices of the occurrences: any equivalence of
  presentations keeps it (`RawConstellation.SkeletonExact.presentationEquiv`,
  `Constellation.SkeletonExact.of_presentationEquivalent`). So it descends to
  constellations (`Constellation.SkeletonExact`), and if some presentation of a
  constellation is exact, every diagram over it is correct, whatever
  presentation the diagram is built on
  (`DiagramOver.correct2022_of_exactPresentation`). Skeleton-exactness is a
  sufficient condition for correctness, and no converse is claimed: a
  skeleton-exact constellation need not have an exact presentation
  (`ExactPresentations.sharedApart_no_exact_representative`).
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

/-! ## Exactness that does not depend on the representatives -/

/-- A **skeleton-exact** presentation: the two rays of every dependency edge have
the same skeleton (`ScopedTerm.VariableSkeleton`). Unlike `RawConstellation.Exact`,
it does not depend on the stars' variables (`SkeletonExact.rename`). -/
def RawConstellation.SkeletonExact (Φ : RawConstellation σ) (A : Bool → Nat → Prop) : Prop :=
  ∀ d : DependencyEdge Φ A,
    ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm () (Term.underlying d.left.value)) =
      ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm () (Term.underlying d.right.value))

/-- An exact presentation is skeleton-exact. -/
theorem RawConstellation.Exact.skeletonExact {Φ : RawConstellation σ} {A : Bool → Nat → Prop}
    (h : Φ.Exact A) : Φ.SkeletonExact A := fun d => by rw [h d]

/-- Renaming a term's variables does not change its skeleton. -/
private theorem variableSkeleton_fromTerm_rename (ρ : Nat → Nat) (t : Term σ) :
    ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm () (Term.rename ρ t)) =
      ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm () t) := by
  induction t with
  | var => rfl
  | app head args ih => exact congrArg (ScopedTerm.app head) (funext ih)

/-- **Skeleton-exactness does not depend on the stars' variables.** -/
theorem RawConstellation.SkeletonExact.rename {Φ : RawConstellation σ} {A : Bool → Nat → Prop}
    (h : Φ.SkeletonExact A) (ρ : Nat → VariablePermutation) :
    (renameRawConstellation ρ Φ).SkeletonExact A := fun d => by
  have hd := h (d.unrename Φ A ρ)
  change ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm ()
      (Term.underlying (Term.rename (ρ d.source).backward d.left.value))) =
    ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm ()
      (Term.underlying (Term.rename (ρ d.target).backward d.right.value))) at hd
  rw [Term.underlying_rename, Term.underlying_rename, variableSkeleton_fromTerm_rename,
    variableSkeleton_fromTerm_rename] at hd
  exact hd

/-- **Skeleton-exactness does not depend on the presentation**: an equivalence of
presentations, which can also reorder each star's rays and reindex the
occurrences, keeps it. Each edge of the new presentation pulls back to one of
the old, whose rays are the new ones renamed. -/
theorem RawConstellation.SkeletonExact.presentationEquiv {Φ Φ' : RawConstellation σ}
    {A : Bool → Nat → Prop} (h : Φ.SkeletonExact A) (e : Φ.PresentationEquiv Φ') :
    Φ'.SkeletonExact A := fun d => by
  have hd := h (e.symm.edge d)
  change ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm ()
      (Term.underlying (e.symm.ray d.left).value)) =
    ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm ()
      (Term.underlying (e.symm.ray d.right).value)) at hd
  rw [e.symm.ray_value, e.symm.ray_value, Term.underlying_rename, Term.underlying_rename,
    variableSkeleton_fromTerm_rename, variableSkeleton_fromTerm_rename] at hd
  exact hd

/-- A constellation is **skeleton-exact** when some presentation of it is. Then
every presentation is (`DiagramOver.raw_skeletonExact`). -/
def Constellation.SkeletonExact (Ψ : Constellation σ) (A : Bool → Nat → Prop) : Prop :=
  ∃ Φ : RawConstellation σ, quotientOfRaw Φ = Ψ ∧ Φ.SkeletonExact A

variable {Ψ : Constellation σ} {A : Bool → Nat → Prop}

/-- **Equivalent presentations are skeleton-exact together.** -/
theorem Constellation.SkeletonExact.of_presentationEquivalent {Ψ Ψ' : Constellation σ}
    {A : Bool → Nat → Prop} (h : Ψ.SkeletonExact A) (he : Ψ.PresentationEquivalent Ψ') :
    Ψ'.SkeletonExact A := by
  obtain ⟨Φ, Φ', hΦ, hΦ', ⟨e⟩⟩ := he
  obtain ⟨Φ₀, hΦ₀, hex⟩ := h
  obtain ⟨ρ, hρ⟩ := (quotientOfRaw_eq_iff_renaming Φ₀ Φ).mp (hΦ₀.trans hΦ.symm)
  exact ⟨Φ', hΦ', (hρ ▸ hex.rename ρ).presentationEquiv e⟩

theorem Constellation.skeletonExact_iff_of_presentationEquivalent {Ψ Ψ' : Constellation σ}
    {A : Bool → Nat → Prop} (he : Ψ.PresentationEquivalent Ψ') :
    Ψ.SkeletonExact A ↔ Ψ'.SkeletonExact A :=
  ⟨fun h => h.of_presentationEquivalent he, fun h => h.of_presentationEquivalent he.symm⟩

/-- Every diagram's own presentation of a skeleton-exact constellation is
skeleton-exact. -/
theorem DiagramOver.raw_skeletonExact (δ : DiagramOver Ψ A) (h : Ψ.SkeletonExact A) :
    δ.raw.SkeletonExact A := by
  obtain ⟨Φ, hΦ, hex⟩ := h
  obtain ⟨ρ, hρ⟩ := (quotientOfRaw_eq_iff_renaming Φ δ.raw).mp (hΦ.trans δ.identifies.symm)
  rw [← hρ]
  exact hex.rename ρ

/-- **Every diagram over a skeleton-exact constellation is correct**, whatever
the presentation it is built on. -/
theorem DiagramOver.correct2022_of_skeletonExact (δ : DiagramOver Ψ A)
    (h : Ψ.SkeletonExact A) : δ.correct2022 :=
  δ.correct2022_of_skeletons fun e => by
    have hd := δ.raw_skeletonExact h (δ.diagram.presentation.map.edge e)
    change ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm _ _) =
      ScopedTerm.VariableSkeleton (ScopedTerm.fromTerm _ _)
    rw [ScopedTerm.variableSkeleton_fromTerm (δ.diagram.presentation.graph.source e) (),
      ScopedTerm.variableSkeleton_fromTerm (δ.diagram.presentation.graph.target e) ()]
    exact hd

/-- **ES2022 Lemma 3.13's content, for any presentation**: if some presentation
of a constellation is exact, every diagram over it is correct. -/
theorem DiagramOver.correct2022_of_exactPresentation (δ : DiagramOver Ψ A)
    {Φ : RawConstellation σ} (hΦ : quotientOfRaw Φ = Ψ) (hex : Φ.Exact A) : δ.correct2022 :=
  δ.correct2022_of_skeletonExact ⟨Φ, hΦ, hex.skeletonExact⟩

end TranscendentalSyntax.SourceStellar
