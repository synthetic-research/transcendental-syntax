import TranscendentalSyntax.UnderlyingEquations
import TranscendentalSyntax.ScopedReification

/-!
# Principal unifiers

A principal unifier of an equation is a solution through which every
other solution factors. `ScopedEquation.PrincipalFamilySolution` is the
same notion for an indexed family of equations; the index keeps edge
multiplicity. A diagram's principal solution
(`DiagramOver.PrincipalProblemSolution`, in `Actualisation`) is a family
solution of its edge-indexed underlying equations. A principal unifier of
`q` carries the same data as a family solution of the one-equation family
indexed by `Unit`, but states `solves` and `principal` for `q` itself. No
algorithm is assumed.

The sources treat unification as a preliminary: ES2020 Defs 1–6,
ES2022 Appendix A and thesis Appendix B. Existence is proved
elsewhere: in cases by `ScopedElementaryUnification`,
`ScopedGroundUnification`, `NullaryPrincipalUnification` and
`FinitePrincipalMGUExistence`, and for every signature in the
`BinaryUnifierCorrespondence` bridge.
-/

namespace TranscendentalSyntax.SourceStellar

/-- Sequential application of mathematical substitutions equals a
single substitution whose variable images are substituted. -/
theorem ScopedTerm.subst_comp {σ : Signature} {ι : Type}
    (θ μ : ι → Nat → ScopedTerm σ ι)
    (t : ScopedTerm σ ι) :
    ScopedTerm.subst μ (ScopedTerm.subst θ t) =
      ScopedTerm.subst (fun v x => ScopedTerm.subst μ (θ v x)) t := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => ScopedTerm.subst μ (ScopedTerm.subst θ (args i))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.subst
            (fun v x => ScopedTerm.subst μ (θ v x)) (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- An explicit *heterogeneous* substitution: unlike ordinary
ScopedTerm.subst, its input variables belong to V while its output
terms belong to W. This is necessary when an original diagram and
its contracted residual have differently sized vertex supplies. -/
def ScopedTerm.substAcross {σ : Signature} {V W : Type}
    (η : V → Nat → ScopedTerm σ W) : ScopedTerm σ V → ScopedTerm σ W
  | .var v x => η v x
  | .app head args => .app head (fun i => substAcross η (args i))

/-- Applying a cross-scope substitution after an old-scope
endomorphism gives the same result as composing each variable image.
The intermediate substitution *must* remain old-scoped. -/
theorem ScopedTerm.substAcross_comp
    {σ : Signature} {V W : Type} (u : V → Nat → ScopedTerm σ V)
    (η : V → Nat → ScopedTerm σ W)
    (t : ScopedTerm σ V) :
    substAcross η (ScopedTerm.subst u t) =
    substAcross (fun v x => substAcross η (u v x)) t := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head
        (fun i => substAcross η (ScopedTerm.subst u (args i))) =
        ScopedTerm.app head
          (fun i => substAcross (fun v x => substAcross η (u v x)) (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- When the external observer chooses precisely the source's own
vertex scope, heterogeneous substitution specializes to ordinary
source substitution. No quotient or scope identification is hidden
in the new observation interface. -/
theorem ScopedTerm.substAcross_sameScope
    {σ : Signature} {V : Type}
    (η : V → Nat → ScopedTerm σ V)
    (t : ScopedTerm σ V) :
    ScopedTerm.substAcross η t = ScopedTerm.subst η t := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head
          (fun i => ScopedTerm.substAcross η (args i)) =
        ScopedTerm.app head
          (fun i => ScopedTerm.subst η (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- Two cross-scope substitutions in a row are one, whose variable images
are substituted. -/
theorem ScopedTerm.substAcross_substAcross
    {σ : Signature} {U V W : Type}
    (μ : U → Nat → ScopedTerm σ V) (η : V → Nat → ScopedTerm σ W)
    (t : ScopedTerm σ U) :
    ScopedTerm.substAcross η (ScopedTerm.substAcross μ t) =
      ScopedTerm.substAcross (fun u x => ScopedTerm.substAcross η (μ u x)) t := by
  induction t with
  | var u x => rfl
  | app head args ih =>
      change ScopedTerm.app head
          (fun i => ScopedTerm.substAcross η (ScopedTerm.substAcross μ (args i))) =
        ScopedTerm.app head
          (fun i => ScopedTerm.substAcross
            (fun u x => ScopedTerm.substAcross η (μ u x)) (args i))
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- Substituting every variable by itself changes nothing. -/
theorem ScopedTerm.substAcross_var {σ : Signature} {V : Type}
    (t : ScopedTerm σ V) :
    ScopedTerm.substAcross (fun v x => ScopedTerm.var v x) t = t := by
  induction t with
  | var v x => rfl
  | app head args ih =>
      change ScopedTerm.app head
          (fun i => ScopedTerm.substAcross (fun v x => ScopedTerm.var v x) (args i)) =
        ScopedTerm.app head args
      apply congrArg (ScopedTerm.app head)
      funext i
      exact ih i

/-- **Reifying a substitution across scopes, from a finite scope**, is substituting into the
reified term the reified images of the decoded variables (`ScopeCode.forFinDecode_encode`). -/
theorem ScopedTerm.toSource_substAcross_forFin {σ : Signature} {W : Type} {n : Nat}
    (hn : 0 < n) (μ : Fin n → Nat → ScopedTerm σ W) (code : ScopeCode W)
    (t : ScopedTerm σ (Fin n)) :
    (ScopedTerm.substAcross μ t).toSource code =
      Term.subst (fun c => (μ (ScopeCode.forFinDecode n hn c).1
        (ScopeCode.forFinDecode n hn c).2).toSource code) (t.toSource (ScopeCode.forFin n)) := by
  induction t with
  | var v x =>
      show (μ v x).toSource code =
        (μ (ScopeCode.forFinDecode n hn ((ScopeCode.forFin n).encode v x)).1
          (ScopeCode.forFinDecode n hn ((ScopeCode.forFin n).encode v x)).2).toSource code
      rw [ScopeCode.forFinDecode_encode]
  | app head args ih =>
      show Term.app head (fun i => (ScopedTerm.substAcross μ (args i)).toSource code) =
        Term.app head (fun i => Term.subst _ ((args i).toSource (ScopeCode.forFin n)))
      exact congrArg (Term.app head) (funext ih)

/-- The variable `x` of scope `v` occurs in a scoped term. -/
def ScopedTerm.HasVar {σ : Signature} {V : Type} (v : V) (x : Nat) :
    ScopedTerm σ V → Prop
  | .var w y => w = v ∧ y = x
  | .app _ args => ∃ i, ScopedTerm.HasVar v x (args i)

/-- If substituting `μ` and then `ν` gives a term back, `μ` sends each of
its variables to a variable, which `ν` sends back. -/
theorem ScopedTerm.substAcross_roundTrip_var {σ : Signature} {U V : Type}
    (μ : U → Nat → ScopedTerm σ V) (ν : V → Nat → ScopedTerm σ U)
    {t : ScopedTerm σ U}
    (h : ScopedTerm.substAcross ν (ScopedTerm.substAcross μ t) = t)
    {u : U} {x : Nat} (hx : t.HasVar u x) :
    ∃ w y, μ u x = ScopedTerm.var w y ∧ ν w y = ScopedTerm.var u x := by
  induction t with
  | var u' x' =>
      obtain ⟨rfl, rfl⟩ := hx
      change ScopedTerm.substAcross ν (μ u' x') = ScopedTerm.var u' x' at h
      cases hμ : μ u' x' with
      | var w y =>
          rw [hμ] at h
          exact ⟨w, y, rfl, h⟩
      | app head args =>
          rw [hμ] at h
          cases h
  | app head args ih =>
      obtain ⟨i, hi⟩ := hx
      have hargs : (fun i => ScopedTerm.substAcross ν
          (ScopedTerm.substAcross μ (args i))) = args :=
        eq_of_heq (ScopedTerm.app.inj h).2
      exact ih i (congrFun hargs i) hi

/-- The factorisation condition used by the word *principal*: every
unifier of q is an instance of this one. No algorithm is assumed. -/
structure ScopedEquation.PrincipalUnifier {σ : Signature} {ι : Type}
    (q : ScopedEquation σ ι) where
  substitution : ι → Nat → ScopedTerm σ ι
  solves : ScopedEquation.Satisfied substitution q
  principal : ∀ η : ι → Nat → ScopedTerm σ ι,
    ScopedEquation.Satisfied η q →
    ∃ μ : ι → Nat → ScopedTerm σ ι,
      ∀ v x, η v x = ScopedTerm.subst μ (substitution v x)

/-- A principal solution of an *indexed family* of equations. Unlike
merely witnessing global solvability, every other solution factors
through this substitution. The index type preserves edge multiplicity. -/
structure ScopedEquation.PrincipalFamilySolution
    {σ : Signature} {ι κ : Type}
    (P : κ → ScopedEquation σ ι) where
  substitution : ι → Nat → ScopedTerm σ ι
  solves : ∀ e, ScopedEquation.Satisfied substitution (P e)
  principal : ∀ η : ι → Nat → ScopedTerm σ ι,
    (∀ e, ScopedEquation.Satisfied η (P e)) →
    ∃ μ : ι → Nat → ScopedTerm σ ι,
      ∀ v x, η v x = ScopedTerm.subst μ (substitution v x)

/-- **Principality across scopes.** A principal solution of a family over a
nonempty scope also factors every solution valued in a finite scope `Fin n`.
Encode that scope's variables at one occurrence (`ScopeCode.forFin`), factor
there, and decode. Adapted from #68's `factorAcrossFinite`. -/
theorem ScopedEquation.PrincipalFamilySolution.factor_substAcross
    {σ : Signature} {ι κ : Type} {P : κ → ScopedEquation σ ι}
    (θ : ScopedEquation.PrincipalFamilySolution P) (root : ι) {n : Nat}
    (ζ : ι → Nat → ScopedTerm σ (Fin n))
    (hζ : ∀ e, ScopedTerm.substAcross ζ (P e).lhs =
      ScopedTerm.substAcross ζ (P e).rhs) :
    ∃ ρ : ι → Nat → ScopedTerm σ (Fin n),
      ∀ v x, ζ v x = ScopedTerm.substAcross ρ (θ.substitution v x) := by
  let enc : Fin n → Nat → ScopedTerm σ ι :=
    fun w y => .var root ((ScopeCode.forFin n).encode w y)
  -- With no variables in `Fin n`, `ζ root 0` is a closed term.
  let dec : ι → Nat → ScopedTerm σ (Fin n) := fun _ k =>
    if h : 0 < n then
      .var (ScopeCode.forFinDecode n h k).1 (ScopeCode.forFinDecode n h k).2
    else ζ root 0
  have hround : ∀ t : ScopedTerm σ (Fin n),
      ScopedTerm.substAcross dec (ScopedTerm.substAcross enc t) = t := by
    intro t
    rw [ScopedTerm.substAcross_substAcross]
    conv => rhs; rw [← ScopedTerm.substAcross_var t]
    congr 1
    funext w y
    change dec root ((ScopeCode.forFin n).encode w y) = .var w y
    simp only [dec, dite_eq_left w.pos, ScopeCode.forFinDecode_encode]
  obtain ⟨μ, hμ⟩ := θ.principal
    (fun v x => ScopedTerm.substAcross enc (ζ v x)) (by
      intro e
      change ScopedTerm.subst _ (P e).lhs = ScopedTerm.subst _ (P e).rhs
      rw [← ScopedTerm.substAcross_sameScope, ← ScopedTerm.substAcross_sameScope,
        ← ScopedTerm.substAcross_substAcross ζ enc,
        ← ScopedTerm.substAcross_substAcross ζ enc, hζ e])
  refine ⟨fun v x => ScopedTerm.substAcross dec (μ v x), fun v x => ?_⟩
  have hv : ScopedTerm.substAcross enc (ζ v x) =
      ScopedTerm.subst μ (θ.substitution v x) := hμ v x
  rw [← hround (ζ v x), hv, ← ScopedTerm.substAcross_sameScope,
    ScopedTerm.substAcross_substAcross]

end TranscendentalSyntax.SourceStellar
