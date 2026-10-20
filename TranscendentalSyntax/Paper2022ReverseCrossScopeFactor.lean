import TranscendentalSyntax.PrincipalUnification
import TranscendentalSyntax.Paper2022ActualisationScopeTransport

/-!
# Track A2 — precise source reconstruction criterion for reverse outputs

The previous theorems gave one-sided inclusion of complete old
principal output behaviour into the genuine contracted output
behaviour. Here we prove that the missing reverse instance follows
from a concrete old-variable interpretation in NEW scopes:

* it solves EVERY old edge equation when interpreted in new scopes;
* it maps the raw, fully coloured old free ray to the corresponding
  actual new residual raw free ray at the exact occurrence port.

This is a substantive source-level *reconstruction* obligation,
not an assumption about principal actualisation equality. The
cross-scope principal-factorization needed to justify the deduction
is developed and proved here, rather than silently postulated.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-- Composition of two heterogeneous mathematical substitutions. -/
theorem ScopedTerm.substAcross_hetero_comp
    {ι κ ρ : Type}
    (α : ι → Nat → ScopedTerm σ κ)
    (β : κ → Nat → ScopedTerm σ ρ)
    (t : ScopedTerm σ ι) :
    ScopedTerm.substAcross β (ScopedTerm.substAcross α t) =
      ScopedTerm.substAcross
        (fun v x => ScopedTerm.substAcross β (α v x)) t := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head
          (fun i => ScopedTerm.substAcross β
            (ScopedTerm.substAcross α (args i))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.substAcross
            (fun v x => ScopedTerm.substAcross β (α v x)) (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- Same-scope substitution agrees with heterogeneous substitution. -/
theorem ScopedTerm.substAcross_self
    {ι : Type} (α : ι → Nat → ScopedTerm σ ι)
    (t : ScopedTerm σ ι) :
    ScopedTerm.substAcross α t = ScopedTerm.subst α t := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head (fun i => ScopedTerm.substAcross α (args i)) =
        ScopedTerm.app head (fun i => ScopedTerm.subst α (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- A section on variables extends to a section on fully coloured
first-order terms, including nested function applications. -/
theorem ScopedTerm.substAcross_section
    {ι κ : Type}
    (embed : ι → Nat → ScopedTerm σ κ)
    (decode : κ → Nat → ScopedTerm σ ι)
    (h : ∀ w x, ScopedTerm.substAcross decode (embed w x) =
      ScopedTerm.var w x)
    (t : ScopedTerm σ ι) :
    ScopedTerm.substAcross decode (ScopedTerm.substAcross embed t) = t := by
  induction t with
  | var v x => exact h v x
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.substAcross decode
          (ScopedTerm.substAcross embed (args i))) =
        ScopedTerm.app head args
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- A usable section from ANY finite target variable supply Fin n
into the variable supply of any nonempty original diagram: encode
(target vertex,name) into the Nat names of ONE old root vertex.
Decoding is mathematical and does not require a new-to-old diagram
graph isomorphism or even injectivity of the 2022 scope-back. -/
theorem ScopedTerm.finiteScope_embed_decode
    {ι : Type} (root : ι)
    (n : Nat) (hn : 0 < n)
    (w : Fin n) (x : Nat) :
    ScopedTerm.substAcross
      (fun (_ : ι) k => ScopedTerm.decodeFiniteCode n hn k)
      ((ScopedTerm.var root
        ((ScopeCode.forFin n).encode w x)) : ScopedTerm σ ι) =
        ScopedTerm.var w x :=
  ScopedTerm.decodeFiniteCode_encoded n hn w x

/-- A principal old-scope solution has the SAME universal factorization
property for heterogeneously scoped solutions, provided the target
scope is finite and nonempty. This is not automatic from the declared
homogeneous principality: the proof encodes all target variables into
the Nat names at one old source vertex and decodes them afterwards.

The conclusion is pointwise in ALL old variables and therefore
automatically controls the complete family of free rays. -/
theorem ScopedEquation.PrincipalFamilySolution.factorAcrossFinite
    {ι : Type} {E : Type}
    (P : E → ScopedEquation σ ι)
    (old : ScopedEquation.PrincipalFamilySolution P)
    (root : ι)
    (n : Nat) (hn : 0 < n)
    (β : ι → Nat → ScopedTerm σ (Fin n))
    (hβ : ∀ e,
      ScopedTerm.substAcross β (P e).lhs =
      ScopedTerm.substAcross β (P e).rhs) :
    ∃ θ : ι → Nat → ScopedTerm σ (Fin n),
      ∀ v x, β v x =
        ScopedTerm.substAcross θ (old.substitution v x) := by
  let J : Fin n → Nat → ScopedTerm σ ι :=
    fun w x => .var root ((ScopeCode.forFin n).encode w x)
  let K : ι → Nat → ScopedTerm σ (Fin n) :=
    fun _ k => ScopedTerm.decodeFiniteCode n hn k
  let η : ι → Nat → ScopedTerm σ ι :=
    fun v x => ScopedTerm.substAcross J (β v x)
  have hJK : ∀ w x,
      ScopedTerm.substAcross K (J w x) =
        (ScopedTerm.var w x : ScopedTerm σ (Fin n)) := by
    intro w x
    exact ScopedTerm.finiteScope_embed_decode root n hn w x
  have hη : ∀ e, ScopedEquation.Satisfied η (P e) := by
    intro e
    change ScopedTerm.subst η (P e).lhs =
      ScopedTerm.subst η (P e).rhs
    rw [← ScopedTerm.substAcross_self η (P e).lhs,
        ← ScopedTerm.substAcross_self η (P e).rhs]
    change ScopedTerm.substAcross
        (fun v x => ScopedTerm.substAcross J (β v x)) (P e).lhs =
      ScopedTerm.substAcross
        (fun v x => ScopedTerm.substAcross J (β v x)) (P e).rhs
    rw [← ScopedTerm.substAcross_hetero_comp β J (P e).lhs,
        ← ScopedTerm.substAcross_hetero_comp β J (P e).rhs]
    exact congrArg (ScopedTerm.substAcross J) (hβ e)
  obtain ⟨μ, hμ⟩ := old.principal η hη
  refine ⟨fun v x => ScopedTerm.substAcross K (μ v x), ?_⟩
  intro v x
  calc
    β v x = ScopedTerm.substAcross K
        (ScopedTerm.substAcross J (β v x)) :=
          (ScopedTerm.substAcross_section J K hJK (β v x)).symm
    _ = ScopedTerm.substAcross K (η v x) := rfl
    _ = ScopedTerm.substAcross K
        (ScopedTerm.subst μ (old.substitution v x)) :=
          congrArg (ScopedTerm.substAcross K) (hμ v x)
    _ = ScopedTerm.substAcross K
        (ScopedTerm.substAcross μ (old.substitution v x)) := by
          rw [ScopedTerm.substAcross_self μ]
    _ = ScopedTerm.substAcross
        (fun w k => ScopedTerm.substAcross K (μ w k))
        (old.substitution v x) :=
          ScopedTerm.substAcross_hetero_comp μ K _

/-- The pointwise heterogeneous factorization extends to EVERY old
fully coloured term; one factor substitution works everywhere. -/
theorem ScopedEquation.PrincipalFamilySolution.factorAcrossFinite_term
    {ι : Type} {E : Type}
    (P : E → ScopedEquation σ ι)
    (old : ScopedEquation.PrincipalFamilySolution P)
    (root : ι)
    (n : Nat) (hn : 0 < n)
    (β : ι → Nat → ScopedTerm σ (Fin n))
    (hβ : ∀ e,
      ScopedTerm.substAcross β (P e).lhs =
      ScopedTerm.substAcross β (P e).rhs) :
    ∃ θ : ι → Nat → ScopedTerm σ (Fin n),
      ∀ t : ScopedTerm σ ι,
        ScopedTerm.substAcross β t =
          ScopedTerm.substAcross θ
            (ScopedTerm.subst old.substitution t) := by
  obtain ⟨θ, hθ⟩ := old.factorAcrossFinite P root n hn β hβ
  refine ⟨θ, ?_⟩
  intro t
  induction t with
  | var v x => exact hθ v x
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.substAcross β (args i)) =
        ScopedTerm.app head
          (fun i => ScopedTerm.substAcross θ
            (ScopedTerm.subst old.substitution (args i)))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

end TranscendentalSyntax.SourceStellar
