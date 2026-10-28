import TranscendentalSyntax.DiagramQuotient

/-!
# Source-style occurrence-scoped underlying equations

Eng–Seiller (2020), Definition 22; Eng–Seiller (2022),
Definition 2.21. These independently specify one equation for every
selected graph link, after making every *diagram vertex* a distinct
scope of first-order variables. The source's intended `X_v`
renaming is represented intrinsically by variables (v, X), rather
than by an arbitrary pairing/encoding into natural numbers.

This mathematical equation family is defined directly from the
source graph homomorphism and ray terms. It does not import the old
FiniteModel unifier, does not implement fusion, and does not claim
that equations descend to the source-diagram quotient without
an explicit variable-transport equivalence.

The indexed family retains edge multiplicity even when two equations
happen to be syntactically equal; the paper's unordered equation
*set* is its image. This difference is explicit.
-/

namespace TranscendentalSyntax.SourceStellar

/-- First-order terms with an **occurrence-scoped** variable supply.
    An element (v, x) denotes local variable x in diagram vertex v.
    Keeping v in the variable's type makes freshness structural. -/
inductive ScopedTerm (σ : Signature) (ι : Type) where
  | var (scope : ι) (name : Nat)
  | app (head : Head σ) (args : Fin head.arity → ScopedTerm σ ι)

/-- Tag every source-local variable in a term by its diagram vertex. -/
def ScopedTerm.fromTerm {σ : Signature} {ι : Type}
    (v : ι) : Term σ → ScopedTerm σ ι
  | .var x => .var v x
  | .app head args =>
      .app head (fun i => fromTerm v (args i))

/-- Transport the scope part of variables under a graph-vertex map. -/
def ScopedTerm.mapScope {σ : Signature} {ι κ : Type}
    (f : ι → κ) : ScopedTerm σ ι → ScopedTerm σ κ
  | .var v x => .var (f v) x
  | .app head args =>
      .app head (fun i => mapScope f (args i))

theorem ScopedTerm.mapScope_fromTerm
    {σ : Signature} {ι κ : Type}
    (f : ι → κ) (v : ι) (t : Term σ) :
    ScopedTerm.mapScope f (ScopedTerm.fromTerm v t) =
      ScopedTerm.fromTerm (f v) t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.mapScope f (ScopedTerm.fromTerm v (args i))) =
        ScopedTerm.app head
        (fun i => ScopedTerm.fromTerm (f v) (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- No two distinct occurrences can accidentally share a variable,
    even if their original stars have the same source index and name. -/
theorem ScopedTerm.variables_disjoint
    {σ : Signature} {ι : Type}
    {v w : ι} {x y : Nat} (h : v ≠ w) :
    (ScopedTerm.var v x : ScopedTerm σ ι) ≠
      ScopedTerm.var w y := by
  intro heq
  cases heq
  exact h rfl

/-- A first-order substitution on occurrence-scoped variables.
    This is a mathematical function, not a decision procedure. -/
def ScopedTerm.subst {σ : Signature} {ι : Type}
    (θ : ι → Nat → ScopedTerm σ ι) : ScopedTerm σ ι → ScopedTerm σ ι
  | .var v x => θ v x
  | .app head args =>
      .app head (fun i => subst θ (args i))

/-- The left/right data of an equation remains *ordered* as written
    by a selected edge, while satisfaction is symmetric in them. -/
@[ext]
structure ScopedEquation (σ : Signature) (ι : Type) where
  lhs : ScopedTerm σ ι
  rhs : ScopedTerm σ ι

def ScopedEquation.Satisfied {σ : Signature} {ι : Type}
    (θ : ι → Nat → ScopedTerm σ ι) (q : ScopedEquation σ ι) : Prop :=
  ScopedTerm.subst θ q.lhs = ScopedTerm.subst θ q.rhs

theorem ScopedEquation.satisfied_swap
    {σ : Signature} {ι : Type}
    (θ : ι → Nat → ScopedTerm σ ι)
    (q : ScopedEquation σ ι) :
    ScopedEquation.Satisfied θ q ↔
      ScopedEquation.Satisfied θ ⟨q.rhs, q.lhs⟩ := by
  exact eq_comm

/-- The source's underlying equation at an edge, Definitions 22
    (2020) and 2.21 (2022). Both endpoints' *uncoloured terms* are
    copied into disjoint per-vertex namespaces. -/
def DiagramOver.underlyingEquation {σ : Signature}
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    ScopedEquation σ (Fin δ.diagram.presentation.graph.vertexCount) :=
  { lhs := ScopedTerm.fromTerm (δ.diagram.presentation.graph.source e)
      (Term.underlying ((δ.diagram.presentation.map.edge e).left.value))
    rhs := ScopedTerm.fromTerm (δ.diagram.presentation.graph.target e)
      (Term.underlying ((δ.diagram.presentation.map.edge e).right.value)) }

/-- The *indexed* underlying problem P(delta). Repeated equations
    remain attached to different graph-edge identities. -/
def DiagramOver.underlyingProblem {σ : Signature}
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) :=
  fun e : Fin δ.diagram.presentation.graph.edgeCount =>
    δ.underlyingEquation e

/-- An indexed family of equations is solvable when one substitution
    satisfies every equation of the family. -/
def ScopedEquation.FamilySolvable {σ : Signature}
    {ι κ : Type} (P : κ → ScopedEquation σ ι) : Prop :=
  ∃ θ : ι → Nat → ScopedTerm σ ι,
    ∀ e, ScopedEquation.Satisfied θ (P e)

/-- The exact unification constraint judgement for this source-level
    equation family: the edge-indexed family of underlying equations is
    solvable (`ScopedEquation.FamilySolvable`). We quantify over all
    mathematical substitutions and use no executable solver, MGU, finite
    fuel or validator. -/
def DiagramOver.equationsSolvable {σ : Signature}
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) : Prop :=
  ScopedEquation.FamilySolvable δ.underlyingEquation

/-- The edge-indexed problem is empty on a zero-edge source diagram:
    it is satisfiable without requiring any free-ray property.
    This is a source mathematical fact, not an execution result. -/
theorem equationsSolvable_of_no_edges {σ : Signature}
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A)
    (hzero : δ.diagram.presentation.graph.edgeCount = 0) :
    δ.equationsSolvable := by
  refine ⟨fun v x => ScopedTerm.var v x, ?_⟩
  intro e
  have h : e.val < 0 := by
    simpa [hzero] using e.isLt
  omega

end TranscendentalSyntax.SourceStellar
