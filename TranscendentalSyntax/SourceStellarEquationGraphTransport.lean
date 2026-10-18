import TranscendentalSyntax.SourceStellarEquationAlphaInvariance

/-!
# Transport of source equations under graph-vertex reindexing

An undirected source graph has no preferred vertex indices. Its
equation variables are occurrence-scoped, so graph reindexing changes
the scope *type* and requires mathematical transport of substitutions.
The theorems here establish that transport without assuming unification
algorithm correctness or treating variables from different occurrences
as interchangeable.

A separate source-level lemma must prove that the actual edge equation
family of a graph isomorphism satisfies the relation used here,
including undirected edge reversal.
-/

namespace TranscendentalSyntax.SourceStellar

/-- A bijective change of scope indices has a genuine inverse
on the entire first-order term, not only at variable leaves. -/
theorem ScopedTerm.mapScope_inverse
    {σ : Signature} {ι κ : Type}
    (f : IndexIso ι κ) (t : ScopedTerm σ ι) :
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
    (f : IndexIso ι κ)
    (θ : ι → Nat → ScopedTerm σ ι) :
    κ → Nat → ScopedTerm σ κ :=
  fun w x => ScopedTerm.mapScope f.forward (θ (f.backward w) x)

theorem ScopedTerm.subst_mapScope
    {σ : Signature} {ι κ : Type}
    (f : IndexIso ι κ)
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
    (f : IndexIso ι κ) (P : η → ScopedEquation σ ι)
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
    (f : IndexIso ι κ) (P : η → ScopedEquation σ ι) :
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
    (j : IndexIso η κ) (P : η → ScopedEquation σ ι) :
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
