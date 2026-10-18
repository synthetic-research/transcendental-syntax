import TranscendentalSyntax.SourceStellarCorrectnessVariants

/-!
# Independent α-invariance lemmas for underlying equations

A source star may be renamed bijectively and independently at each
constellation index. In a diagram, each *vertex occurrence* must use
its own renamed variable scope. This file establishes the relevant
term- and equation-level transport independently of the finite solver.

The graph-isomorphism theorem and full descent to source-diagram
classes remain separate obligations; no quotient invariance is
asserted until those are proved.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Colour erasure commutes with bijective or arbitrary variable
renaming. This is required before transporting any source equation. -/
theorem Term.underlying_rename {σ : Signature}
    (ρ : Nat → Nat) (t : Term σ) :
    Term.underlying (Term.rename ρ t) =
      Term.rename ρ (Term.underlying t) := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app (.plain head.underlying)
        (fun i => Term.underlying (Term.rename ρ (args i))) =
        Term.app (.plain head.underlying)
        (fun i => Term.rename ρ (Term.underlying (args i)))
      apply congrArg (Term.app (.plain head.underlying))
      funext i
      exact ih i

/-- Rename names independently at each *diagram vertex*, not at
the raw template index. The same source star can appear many times. -/
def ScopedTerm.renameLocal {σ : Signature} {ι : Type}
    (ρ : ι → VariablePermutation) : ScopedTerm σ ι → ScopedTerm σ ι
  | .var v x => .var v ((ρ v).forward x)
  | .app head args =>
      .app head (fun i => renameLocal ρ (args i))

/-- Moving the diagram vertex into the syntax before or after a local
source-variable renaming has the same result. -/
theorem ScopedTerm.renameLocal_fromTerm
    {σ : Signature} {ι : Type}
    (ρ : ι → VariablePermutation) (v : ι) (t : Term σ) :
    ScopedTerm.renameLocal ρ (ScopedTerm.fromTerm v t) =
      ScopedTerm.fromTerm v (Term.rename (ρ v).forward t) := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.renameLocal ρ
          (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head
        (fun i => ScopedTerm.fromTerm v
          (Term.rename (ρ v).forward (args i)))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- Pull a solution of an unrenamed equation backward along a
bijection of every local variable supply. No MGU or algorithm is used. -/
theorem ScopedTerm.subst_renameLocal
    {σ : Signature} {ι : Type}
    (ρ : ι → VariablePermutation)
    (θ : ι → Nat → ScopedTerm σ ι)
    (t : ScopedTerm σ ι) :
    ScopedTerm.subst
      (fun v x => θ v ((ρ v).backward x))
      (ScopedTerm.renameLocal ρ t) =
    ScopedTerm.subst θ t := by
  induction t with
  | var v x =>
      change θ v ((ρ v).backward ((ρ v).forward x)) = θ v x
      rw [(ρ v).leftInv]
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.subst
          (fun v x => θ v ((ρ v).backward x))
          (ScopedTerm.renameLocal ρ (args i))) =
        ScopedTerm.app head
        (fun i => ScopedTerm.subst θ (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- The inverse local variable renaming really is inverse
(on terms), so solvability transport works in *both* directions. -/
theorem ScopedTerm.renameLocal_symm
    {σ : Signature} {ι : Type}
    (ρ : ι → VariablePermutation)
    (t : ScopedTerm σ ι) :
    ScopedTerm.renameLocal (fun v => (ρ v).symm)
      (ScopedTerm.renameLocal ρ t) = t := by
  induction t with
  | var v x =>
      change ScopedTerm.var v ((ρ v).backward ((ρ v).forward x)) =
        ScopedTerm.var v x
      rw [(ρ v).leftInv]
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.renameLocal (fun v => (ρ v).symm)
          (ScopedTerm.renameLocal ρ (args i))) =
        ScopedTerm.app head args
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- A generic equation family and the family obtained by independently
renaming every occurrence-local variable. The underlying finite link
index is kept, so multiplicities are not silently collapsed. -/
def ScopedEquation.renameLocal {σ : Signature} {ι : Type}
    (ρ : ι → VariablePermutation) (q : ScopedEquation σ ι) :
    ScopedEquation σ ι :=
  ⟨ScopedTerm.renameLocal ρ q.lhs,
   ScopedTerm.renameLocal ρ q.rhs⟩

def ScopedEquation.FamilySolvable {σ : Signature}
    {ι κ : Type} (P : κ → ScopedEquation σ ι) : Prop :=
  ∃ θ : ι → Nat → ScopedTerm σ ι,
    ∀ e, ScopedEquation.Satisfied θ (P e)

/-- Every simultaneous bijective local renaming preserves and reflects
solvability of *any* indexed equation family. -/
theorem ScopedEquation.familySolvable_renameLocal_iff
    {σ : Signature} {ι κ : Type}
    (ρ : ι → VariablePermutation)
    (P : κ → ScopedEquation σ ι) :
    ScopedEquation.FamilySolvable
      (fun e => ScopedEquation.renameLocal ρ (P e)) ↔
    ScopedEquation.FamilySolvable P := by
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨fun v x => θ v ((ρ v).forward x), ?_⟩
    intro e
    have h := hθ e
    change ScopedTerm.subst θ (ScopedTerm.renameLocal ρ (P e).lhs) =
      ScopedTerm.subst θ (ScopedTerm.renameLocal ρ (P e).rhs) at h
    change ScopedTerm.subst (fun v x => θ v ((ρ v).forward x)) (P e).lhs =
      ScopedTerm.subst (fun v x => θ v ((ρ v).forward x)) (P e).rhs
    have hfun :
        (fun v x => θ v ((ρ v).forward ((ρ v).backward x))) = θ := by
      funext v x
      rw [(ρ v).rightInv]
    have hleft := ScopedTerm.subst_renameLocal ρ
      (fun v x => θ v ((ρ v).forward x)) (P e).lhs
    have hright := ScopedTerm.subst_renameLocal ρ
      (fun v x => θ v ((ρ v).forward x)) (P e).rhs
    change ScopedTerm.subst
      (fun v x => θ v ((ρ v).forward ((ρ v).backward x)))
      (ScopedTerm.renameLocal ρ (P e).lhs) =
      ScopedTerm.subst (fun v x => θ v ((ρ v).forward x)) (P e).lhs at hleft
    change ScopedTerm.subst
      (fun v x => θ v ((ρ v).forward ((ρ v).backward x)))
      (ScopedTerm.renameLocal ρ (P e).rhs) =
      ScopedTerm.subst (fun v x => θ v ((ρ v).forward x)) (P e).rhs at hright
    rw [hfun] at hleft hright
    rw [← hleft, ← hright]
    exact h
  · rintro ⟨θ, hθ⟩
    refine ⟨fun v x => θ v ((ρ v).backward x), ?_⟩
    intro e
    unfold ScopedEquation.Satisfied ScopedEquation.renameLocal
    rw [ScopedTerm.subst_renameLocal, ScopedTerm.subst_renameLocal]
    exact hθ e


/-- The actual equation attached to each diagram edge transforms
by per-occurrence renaming when the source stars are independently
alpha-renamed. This is not an abstract family with assumed equations. -/
theorem underlyingEquation_renameRaw
    {σ : Signature} (Φ : RawConstellation σ)
    (A : Bool → Nat → Prop)
    (ρ : Nat → VariablePermutation)
    (δ : PresentedDiagram Φ A)
    (e : Fin δ.presentation.graph.edgeCount) :
    (presentedDiagramOver (δ.rename Φ A ρ)).underlyingEquation e =
      ScopedEquation.renameLocal
        (fun v => ρ (δ.presentation.map.vertex v))
        ((presentedDiagramOver δ).underlyingEquation e) := by
  apply ScopedEquation.ext
  · dsimp [DiagramOver.underlyingEquation, ScopedEquation.renameLocal,
      presentedDiagramOver, PresentedDiagram.rename,
      DiagramPresentation.rename, GraphHomomorphism.rename,
      DependencyEdge.rename, IndexedRay.rename, IndexedRay.value]
    simp only [renameStar]
    rw [Term.underlying_rename]
    rw [ScopedTerm.renameLocal_fromTerm]
    rw [← δ.presentation.map.preservesSource e]
  · dsimp [DiagramOver.underlyingEquation, ScopedEquation.renameLocal,
      presentedDiagramOver, PresentedDiagram.rename,
      DiagramPresentation.rename, GraphHomomorphism.rename,
      DependencyEdge.rename, IndexedRay.rename, IndexedRay.value]
    simp only [renameStar]
    rw [Term.underlying_rename]
    rw [ScopedTerm.renameLocal_fromTerm]
    rw [← δ.presentation.map.preservesTarget e]


/-- Independent source-star alpha-renamings preserve *solvability of
the actual source diagram's underlying problem*, not merely
solvability of arbitrary syntactically renamed equation lists.

Both diagrams have the same finite vertex and edge occurrences; the
ambient alpha constellation is unchanged by \`quotientOfRaw_rename\`.
Graph *reindexing* is an independent theorem still required before
this property descends to the full source-diagram quotient. -/
theorem equationsSolvable_renameRaw
    {σ : Signature} (Φ : RawConstellation σ)
    (A : Bool → Nat → Prop)
    (ρ : Nat → VariablePermutation)
    (δ : PresentedDiagram Φ A) :
    (presentedDiagramOver (δ.rename Φ A ρ)).equationsSolvable ↔
      (presentedDiagramOver δ).equationsSolvable := by
  let ν : Fin δ.presentation.graph.vertexCount →
      VariablePermutation :=
    fun v => ρ (δ.presentation.map.vertex v)
  let d := presentedDiagramOver δ
  let dr := presentedDiagramOver (δ.rename Φ A ρ)
  have heq : (fun e => dr.underlyingEquation e) =
      (fun e => ScopedEquation.renameLocal ν (d.underlyingEquation e)) := by
    funext e
    exact underlyingEquation_renameRaw Φ A ρ δ e
  change ScopedEquation.FamilySolvable (fun e => dr.underlyingEquation e) ↔
    ScopedEquation.FamilySolvable (fun e => d.underlyingEquation e)
  rw [heq]
  exact ScopedEquation.familySolvable_renameLocal_iff ν _

end TranscendentalSyntax.SourceStellar
