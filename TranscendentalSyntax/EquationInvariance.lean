import TranscendentalSyntax.UnderlyingEquations
import TranscendentalSyntax.DiagramCorrectness

/-!
# Invariance of underlying equations

Underlying equations (ES2022 Def 2.21) are invariant under α-renaming of the
stars and under graph isomorphism, with variable scopes transported along
vertex reindexing. So solvability, and both editions' correctness, descend to
source diagrams.

This module merges `EquationRenaming`, `EquationTransport`, `EquationInvariance` (batch 3 of the
ownership blueprint, #82). Their module docstrings follow as sections, and
their declarations are unchanged.
-/

/-!
## Independent α-invariance lemmas for underlying equations

A source star may be renamed bijectively and independently at each
constellation index. In a diagram, each *vertex occurrence* must use
its own renamed variable scope. This section establishes the relevant
term- and equation-level transport independently of the finite solver.

Invariance under graph isomorphism is proved in the last section
(`DiagramOverIsomorphism.equationsSolvable_iff`), and with it the descent of
both editions' correctness to source-diagram classes
(`SourceDiagram.correct2022`, `SourceDiagram.correct2020`).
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

/-- Substituting after a local renaming is substituting with the renamed
substitution: the forward form of `ScopedTerm.subst_renameLocal`. -/
theorem ScopedTerm.subst_renameLocal_forward
    {σ : Signature} {ι : Type}
    (ρ : ι → VariablePermutation)
    (η : ι → Nat → ScopedTerm σ ι)
    (t : ScopedTerm σ ι) :
    ScopedTerm.subst η (ScopedTerm.renameLocal ρ t) =
    ScopedTerm.subst (fun v x => η v ((ρ v).forward x)) t := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.subst η (ScopedTerm.renameLocal ρ (args i))) =
        ScopedTerm.app head
        (fun i => ScopedTerm.subst (fun v x => η v ((ρ v).forward x)) (args i))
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
ambient alpha constellation is unchanged by `quotientOfRaw_rename`.
Graph reindexing is treated separately; with it, solvability is invariant
under diagram isomorphism (`DiagramOverIsomorphism.equationsSolvable_iff`)
and descends to source-diagram classes. -/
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


/-!
## Transport of source equations under graph-vertex reindexing

An undirected source graph has no preferred vertex indices. Its
equation variables are occurrence-scoped, so graph reindexing changes
the scope *type* and requires mathematical transport of substitutions.
The theorems here establish that transport without assuming unification
algorithm correctness or treating variables from different occurrences
as interchangeable.

The next section shows that the actual edge equations of a diagram
isomorphism are related this way, up to reversing each undirected edge
(`DiagramOverIsomorphism.equation_correspondence`,
`ScopedEquation.familySolvable_pointwise_swap_iff`).
-/

namespace TranscendentalSyntax.SourceStellar

/-- A bijective change of scope indices has a genuine inverse
on the entire first-order term, not only at variable leaves. -/
theorem ScopedTerm.mapScope_inverse
    {σ : Signature} {ι κ : Type}
    (f : IndexBijection ι κ) (t : ScopedTerm σ ι) :
    ScopedTerm.mapScope f.backward
      (ScopedTerm.mapScope f.forward t) = t := by
  induction t with
  | var v x =>
      change ScopedTerm.var (f.backward (f.forward v)) x =
        ScopedTerm.var v x
      rw [f.leftInv]
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.mapScope f.backward
          (ScopedTerm.mapScope f.forward (args i))) =
        ScopedTerm.app head args
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- Transport a mathematical substitution across a bijection of
diagram vertex indices. This is a full first-order substitution:
its outputs, as well as its input variables, are reindexed. -/
def ScopedTerm.transportSubst
    {σ : Signature} {ι κ : Type}
    (f : IndexBijection ι κ)
    (θ : ι → Nat → ScopedTerm σ ι) :
    κ → Nat → ScopedTerm σ κ :=
  fun w x => ScopedTerm.mapScope f.forward (θ (f.backward w) x)

theorem ScopedTerm.subst_mapScope
    {σ : Signature} {ι κ : Type}
    (f : IndexBijection ι κ)
    (θ : ι → Nat → ScopedTerm σ ι)
    (t : ScopedTerm σ ι) :
    ScopedTerm.subst (ScopedTerm.transportSubst f θ)
      (ScopedTerm.mapScope f.forward t) =
    ScopedTerm.mapScope f.forward (ScopedTerm.subst θ t) := by
  induction t with
  | var v x =>
      change ScopedTerm.mapScope f.forward
          (θ (f.backward (f.forward v)) x) =
        ScopedTerm.mapScope f.forward (θ v x)
      rw [f.leftInv]
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.subst
          (ScopedTerm.transportSubst f θ)
          (ScopedTerm.mapScope f.forward (args i))) =
        ScopedTerm.app head
        (fun i => ScopedTerm.mapScope f.forward
          (ScopedTerm.subst θ (args i)))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- An edge equation with its variable scopes reindexed. -/
def ScopedEquation.mapScope
    {σ : Signature} {ι κ : Type}
    (f : ι → κ) (q : ScopedEquation σ ι) :
    ScopedEquation σ κ :=
  ⟨ScopedTerm.mapScope f q.lhs, ScopedTerm.mapScope f q.rhs⟩

/-- Reindexing an equation system's variable scopes preserves existence
of a solution; the proof transports the substitution itself. -/
theorem ScopedEquation.familySolvable_mapScope_forward
    {σ : Signature} {ι κ η : Type}
    (f : IndexBijection ι κ) (P : η → ScopedEquation σ ι)
    (h : ScopedEquation.FamilySolvable P) :
    ScopedEquation.FamilySolvable
      (fun e => ScopedEquation.mapScope f.forward (P e)) := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨ScopedTerm.transportSubst f θ, ?_⟩
  intro e
  change ScopedTerm.subst (ScopedTerm.transportSubst f θ)
      (ScopedTerm.mapScope f.forward (P e).lhs) =
    ScopedTerm.subst (ScopedTerm.transportSubst f θ)
      (ScopedTerm.mapScope f.forward (P e).rhs)
  rw [ScopedTerm.subst_mapScope, ScopedTerm.subst_mapScope]
  exact congrArg (ScopedTerm.mapScope f.forward) (hθ e)

/-- Solvability is an invariant of a bijection of diagram occurrences.
Both directions are genuine solution transports. -/
theorem ScopedEquation.familySolvable_mapScope_iff
    {σ : Signature} {ι κ η : Type}
    (f : IndexBijection ι κ) (P : η → ScopedEquation σ ι) :
    ScopedEquation.FamilySolvable
      (fun e => ScopedEquation.mapScope f.forward (P e)) ↔
    ScopedEquation.FamilySolvable P := by
  constructor
  · intro h
    have h' := ScopedEquation.familySolvable_mapScope_forward
      f.symm (fun e => ScopedEquation.mapScope f.forward (P e)) h
    have hterm : ∀ e, ScopedEquation.mapScope f.backward
        (ScopedEquation.mapScope f.forward (P e)) = P e := by
      intro e
      apply ScopedEquation.ext
      · exact ScopedTerm.mapScope_inverse f (P e).lhs
      · exact ScopedTerm.mapScope_inverse f (P e).rhs
    have hfun : (fun e => ScopedEquation.mapScope f.backward
        (ScopedEquation.mapScope f.forward (P e))) = P := by
      funext e
      exact hterm e
    change ScopedEquation.FamilySolvable
      (fun e => ScopedEquation.mapScope f.backward
        (ScopedEquation.mapScope f.forward (P e))) at h'
    rw [hfun] at h'
    exact h'
  · exact ScopedEquation.familySolvable_mapScope_forward f P


/-- Reindexing the *links* of an equation family by a bijection
does not change the universal equation constraint. This is separate
from the transport of graph *vertex* scopes above. -/
theorem ScopedEquation.familySolvable_reindex_iff
    {σ : Signature} {ι η κ : Type}
    (j : IndexBijection η κ) (P : η → ScopedEquation σ ι) :
    ScopedEquation.FamilySolvable (fun e : κ => P (j.backward e)) ↔
      ScopedEquation.FamilySolvable P := by
  constructor
  · rintro ⟨θ, h⟩
    refine ⟨θ, ?_⟩
    intro e
    simpa only [j.leftInv] using h (j.forward e)
  · rintro ⟨θ, h⟩
    exact ⟨θ, fun e => h (j.backward e)⟩

end TranscendentalSyntax.SourceStellar


/-!
## Invariance of underlying equations under diagram isomorphism

The two raw constellations of an isomorphism may differ by
independent bijective alpha-renamings. A selected ray is determined
by its raw constellation index and ray position; that fact, combined
with the explicit raw renaming, must be proved at the term level
before transporting any equation solutions.
-/

namespace TranscendentalSyntax.SourceStellar


/-- A selected ray in two alpha-related raw constellations has
the expected renamed value when its source index and position
agree. This uses the *actual* indexed source rays, not a postulate
about chosen graph equations. -/
theorem IndexedRay.value_eq_renamed
    {σ : Signature}
    {Φ Θ : RawConstellation σ}
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ Φ = Θ)
    {i : Nat}
    (r : IndexedRay Φ i)
    (s : IndexedRay Θ i)
    (hpos : r.index.val = s.index.val) :
    Term.rename (ρ i).forward r.value = s.value := by
  subst Θ
  have h := IndexedRay.value_eq_of_position
    (r.rename Φ ρ) s hpos
  simpa only [IndexedRay.rename_value] using h

/-- The preceding ray identity also survives erasure of all
polarity/colour annotations, which is the operation used by P(delta). -/
theorem IndexedRay.underlying_eq_renamed
    {σ : Signature}
    {Φ Θ : RawConstellation σ}
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ Φ = Θ)
    {i : Nat}
    (r : IndexedRay Φ i)
    (s : IndexedRay Θ i)
    (hpos : r.index.val = s.index.val) :
    Term.rename (ρ i).forward (Term.underlying r.value) =
      Term.underlying s.value := by
  rw [← Term.underlying_rename]
  exact congrArg Term.underlying
    (IndexedRay.value_eq_renamed ρ hraw r s hpos)


/-- A ray term transported across both a raw-star alpha renaming and
a graph-vertex reindexing becomes the source ray at the corresponding
target vertex. This keeps vertex-local variable scopes distinct. -/
theorem ScopedTerm.transport_selectedRay
    {σ : Signature} {Φ Θ : RawConstellation σ}
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ Φ = Θ)
    {V W : Type} (f : V → W)
    (ν : V → VariablePermutation)
    (v : V) (w : W) (hv : f v = w)
    {i j : Nat} (r : IndexedRay Φ i) (s : IndexedRay Θ j)
    (hi : i = j) (hν : ν v = ρ i)
    (hpos : r.index.val = s.index.val) :
    ScopedTerm.mapScope f
        (ScopedTerm.renameLocal ν
          (ScopedTerm.fromTerm v (Term.underlying r.value))) =
      ScopedTerm.fromTerm w (Term.underlying s.value) := by
  subst j
  rw [ScopedTerm.renameLocal_fromTerm,
    ScopedTerm.mapScope_fromTerm, hv, hν]
  exact congrArg (ScopedTerm.fromTerm w)
    (IndexedRay.underlying_eq_renamed ρ hraw r s hpos)


/-- The source and target choices of any *matching ray port*
give the same scoped underlying term, after both independent
alpha-renaming of raw stars and reindexing diagram vertices.
Unlike an equality axiom on diagram edges, the equality of terms
is proved from raw-star membership and port-position identity. -/
theorem DiagramOverIsomorphism.scopedRayTerm
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIsomorphism δ ε)
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ δ.raw = ε.raw)
    {v : Fin δ.diagram.presentation.graph.vertexCount}
    {w : Fin ε.diagram.presentation.graph.vertexCount}
    {i j : Nat}
    (r : IndexedRay δ.raw i)
    (s : IndexedRay ε.raw j)
    (hi : i = δ.diagram.presentation.map.vertex v)
    (hj : j = ε.diagram.presentation.map.vertex w)
    (hp : mapRayPort h.vertex ⟨v, r.index.val⟩ =
      ⟨w, s.index.val⟩) :
    ScopedTerm.mapScope h.vertex.forward
      (ScopedTerm.renameLocal
        (fun t => ρ (δ.diagram.presentation.map.vertex t))
        (ScopedTerm.fromTerm v (Term.underlying r.value))) =
    ScopedTerm.fromTerm w (Term.underlying s.value) := by
  have hv : h.vertex.forward v = w :=
    congrArg RayPort.vertex hp
  have hpos : r.index.val = s.index.val :=
    congrArg RayPort.position hp
  have hidx : i = j := by
    calc
      i = δ.diagram.presentation.map.vertex v := hi
      _ = ε.diagram.presentation.map.vertex (h.vertex.forward v) :=
        h.starLabel v
      _ = ε.diagram.presentation.map.vertex w := congrArg _ hv
      _ = j := hj.symm
  exact ScopedTerm.transport_selectedRay ρ hraw
    h.vertex.forward
    (fun t => ρ (δ.diagram.presentation.map.vertex t))
    v w hv r s hidx (by simp [hi]) hpos


/-- Every actual equation of a diagram is carried to the corresponding
target edge's actual equation, up to reversal of its two sides.
This proves orientation compatibility using precisely the port-label
isomorphism, without imposing equation equality as an extra field on
`DiagramOverIsomorphism`. -/
theorem DiagramOverIsomorphism.equation_correspondence
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIsomorphism δ ε)
    (ρ : Nat → VariablePermutation)
    (hraw : renameRawConstellation ρ δ.raw = ε.raw)
    (e : Fin δ.diagram.presentation.graph.edgeCount) :
    let q := ScopedEquation.mapScope h.vertex.forward
      (ScopedEquation.renameLocal
        (fun v => ρ (δ.diagram.presentation.map.vertex v))
        (δ.underlyingEquation e))
    let p := ε.underlyingEquation (h.edge.forward e)
    q = p ∨ q = ⟨p.rhs, p.lhs⟩ := by
  let e' := h.edge.forward e
  let ν := fun v => ρ (δ.diagram.presentation.map.vertex v)
  let q := ScopedEquation.mapScope h.vertex.forward
    (ScopedEquation.renameLocal ν (δ.underlyingEquation e))
  let p := ε.underlyingEquation e'
  change q = p ∨ q = ⟨p.rhs, p.lhs⟩
  rcases h.rayLink e with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · left
    apply ScopedEquation.ext
    · have hleft := h.scopedRayTerm ρ hraw
        (δ.diagram.presentation.map.edge e).left
        (ε.diagram.presentation.map.edge e').left
        (δ.diagram.presentation.map.preservesSource e)
        (ε.diagram.presentation.map.preservesSource e') hl
      simpa [q, p, ν, ScopedEquation.mapScope,
        ScopedEquation.renameLocal, DiagramOver.underlyingEquation]
        using hleft
    · have hright := h.scopedRayTerm ρ hraw
        (δ.diagram.presentation.map.edge e).right
        (ε.diagram.presentation.map.edge e').right
        (δ.diagram.presentation.map.preservesTarget e)
        (ε.diagram.presentation.map.preservesTarget e') hr
      simpa [q, p, ν, ScopedEquation.mapScope,
        ScopedEquation.renameLocal, DiagramOver.underlyingEquation]
        using hright
  · right
    apply ScopedEquation.ext
    · have hleft := h.scopedRayTerm ρ hraw
        (δ.diagram.presentation.map.edge e).left
        (ε.diagram.presentation.map.edge e').right
        (δ.diagram.presentation.map.preservesSource e)
        (ε.diagram.presentation.map.preservesTarget e') hl
      simpa [q, p, ν, ScopedEquation.mapScope,
        ScopedEquation.renameLocal, DiagramOver.underlyingEquation]
        using hleft
    · have hright := h.scopedRayTerm ρ hraw
        (δ.diagram.presentation.map.edge e).right
        (ε.diagram.presentation.map.edge e').left
        (δ.diagram.presentation.map.preservesTarget e)
        (ε.diagram.presentation.map.preservesSource e') hr
      simpa [q, p, ν, ScopedEquation.mapScope,
        ScopedEquation.renameLocal, DiagramOver.underlyingEquation]
        using hright


/-- A system of unoriented equations is solvable independently of
which endpoint is written first on each edge. The proof does not
discard edge identities, nor assume there is any canonical orientation. -/
theorem ScopedEquation.familySolvable_pointwise_swap_iff
    {σ : Signature} {ι η : Type}
    (P Q : η → ScopedEquation σ ι)
    (h : ∀ e, P e = Q e ∨
      P e = ⟨(Q e).rhs, (Q e).lhs⟩) :
    ScopedEquation.FamilySolvable P ↔
      ScopedEquation.FamilySolvable Q := by
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨θ, ?_⟩
    intro e
    rcases h e with hs | hs
    · simpa [hs] using hθ e
    · have he := hθ e
      rw [hs] at he
      change ScopedTerm.subst θ (Q e).rhs =
        ScopedTerm.subst θ (Q e).lhs at he
      exact he.symm
  · rintro ⟨θ, hθ⟩
    refine ⟨θ, ?_⟩
    intro e
    rcases h e with hs | hs
    · simpa [hs] using hθ e
    · rw [hs]
      change ScopedTerm.subst θ (Q e).rhs =
        ScopedTerm.subst θ (Q e).lhs
      exact (hθ e).symm


/-- The actual 2022/2020 underlying-equation solvability judgment
respects the complete combined diagram isomorphism: different raw
alpha representatives, different graph vertex and edge indices,
and independently reversed undirected edges.

No executable unifier and no representative-choice function is used. -/
theorem DiagramOverIsomorphism.equationsSolvable_iff
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIsomorphism δ ε) :
    δ.equationsSolvable ↔ ε.equationsSolvable := by
  obtain ⟨ρ, hraw⟩ := diagramOver_raw_renaming δ ε
  let ν : Fin δ.diagram.presentation.graph.vertexCount →
      VariablePermutation :=
    fun v => ρ (δ.diagram.presentation.map.vertex v)
  let P := fun e : Fin δ.diagram.presentation.graph.edgeCount =>
    δ.underlyingEquation e
  let Q := fun e : Fin δ.diagram.presentation.graph.edgeCount =>
    ScopedEquation.mapScope h.vertex.forward
      (ScopedEquation.renameLocal ν (P e))
  let R := fun e : Fin δ.diagram.presentation.graph.edgeCount =>
    ε.underlyingEquation (h.edge.forward e)
  have hcor : ∀ e, Q e = R e ∨
      Q e = ⟨(R e).rhs, (R e).lhs⟩ := by
    intro e
    exact h.equation_correspondence ρ hraw e
  have hlocal : ScopedEquation.FamilySolvable Q ↔
      ScopedEquation.FamilySolvable P := by
    exact (ScopedEquation.familySolvable_mapScope_iff h.vertex
      (fun e => ScopedEquation.renameLocal ν (P e))).trans
      (ScopedEquation.familySolvable_renameLocal_iff ν P)
  have hlink : ScopedEquation.FamilySolvable Q ↔
      ScopedEquation.FamilySolvable R :=
    ScopedEquation.familySolvable_pointwise_swap_iff Q R hcor
  have hindex : ScopedEquation.FamilySolvable R ↔
      ε.equationsSolvable := by
    simpa only [R, DiagramOver.equationsSolvable,
      ScopedEquation.FamilySolvable, IndexBijection.symm] using
      (ScopedEquation.familySolvable_reindex_iff h.edge.symm
        (fun e => ε.underlyingEquation e))
  change ScopedEquation.FamilySolvable P ↔ ε.equationsSolvable
  exact hlocal.symm.trans (hlink.trans hindex)

/-- Correctness for each source variant is stable under the combined
diagram-isomorphism relation. The 2020 rule additionally transports
the existence of a free ray. -/
theorem DiagramOverIsomorphism.correct2022_iff
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIsomorphism δ ε) :
    δ.correct2022 ↔ ε.correct2022 :=
  h.equationsSolvable_iff

theorem DiagramOverIsomorphism.correct2020_iff
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    {δ ε : DiagramOver Ψ A}
    (h : DiagramOverIsomorphism δ ε) :
    δ.correct2020 ↔ ε.correct2020 := by
  exact and_congr (hasFreePort_iso_iff h) h.equationsSolvable_iff

/-- Correctness finally descends to the *actual* quotient over
labelled undirected diagram isomorphism and alpha-equivalent raw
representatives. In particular, it does not select one raw
presentation or one edge orientation. -/
def SourceDiagram.correct2022
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (d : SourceDiagram Ψ A) : Prop :=
  Quotient.liftOn d DiagramOver.correct2022
    (by
      intro δ ε h
      obtain ⟨iso⟩ := h
      exact propext iso.correct2022_iff)

def SourceDiagram.correct2020
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (d : SourceDiagram Ψ A) : Prop :=
  Quotient.liftOn d DiagramOver.correct2020
    (by
      intro δ ε h
      obtain ⟨iso⟩ := h
      exact propext iso.correct2020_iff)

theorem sourceDiagram_correct2022_of
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) :
    (sourceDiagramOf δ).correct2022 = δ.correct2022 := rfl

theorem sourceDiagram_correct2020_of
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) :
    (sourceDiagramOf δ).correct2020 = δ.correct2020 := rfl


/-- The 2020 definition has an additional residual-ray condition,
so correctness under that definition implies 2022 correctness also
at quotient level. The reverse direction is not assumed. -/
theorem SourceDiagram.correct2020_implies_correct2022
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (d : SourceDiagram Ψ A)
    (h : d.correct2020) :
    d.correct2022 := by
  induction d using Quotient.inductionOn with
  | _ δ =>
      exact TranscendentalSyntax.SourceStellar.correct2020_implies_correct2022 δ h

/-- A closed diagram cannot satisfy the 2020 correctness condition;
this statement is now well-defined on source-diagram classes. -/
theorem SourceDiagram.closed_not_correct2020
    {σ : Signature} {Ψ : Constellation σ}
    {A : Bool → Nat → Prop}
    (d : SourceDiagram Ψ A)
    (hc : d.closed) :
    ¬ d.correct2020 := by
  induction d using Quotient.inductionOn with
  | _ δ =>
      exact TranscendentalSyntax.SourceStellar.closed_not_correct2020 δ hc

end TranscendentalSyntax.SourceStellar
