import TranscendentalSyntax.UnderlyingEquations

/-!
# Track D / Issue #64 — portwise alpha summaries forget variable sharing

This is a *source-term and source-equation* counterexample, NOT yet an
execution-orthogonality counterexample.  It uses the SourceStellar syntax of
Eng–Seiller (2022), §2.2 and the edge-indexed, occurrence-scoped underlying
equations of Definitions 2.21–2.23.

Two stars have indistinguishable individual ray shapes after independently
renaming variables at each port.  A common context supplies two opposite,
ground rays.  Joint unification succeeds only when the two selected ports
carry independent variables.

The diagram-formation, saturation, and indexed-execution obligations needed
to conclude a failure of ES2022 Definition 5.1 orthogonality are NOT assumed
or claimed here.  The result specifically falsifies sufficiency for the
source-level observational predicate "jointly solvable contextual equations".
-/

namespace TranscendentalSyntax.SourceStellar.ContextualPortSharing

private def σ : Signature where
  arity := fun f => if f = 0 ∨ f = 1 then 1 else 0
  colourable := fun f => f = 0 ∨ f = 1

private def positiveP (arg : Term σ) : Term σ :=
  .app (.colour true 0 (Or.inl rfl)) (fun _ => arg)

private def positiveQ (arg : Term σ) : Term σ :=
  .app (.colour true 1 (Or.inr rfl)) (fun _ => arg)

private def neutralC : Term σ := .app (.plain 4) Fin.elim0

/-- +p(X), +q(X), c: variable X is shared across the two ports. -/
def sharedStar : Star σ 3 := fun i =>
  if i.val = 0 then positiveP (.var 0)
  else if i.val = 1 then positiveQ (.var 0)
  else neutralC

/-- +p(X), +q(Y), c: X and Y are different variables of one star. -/
def independentStar : Star σ 3 := fun i =>
  if i.val = 0 then positiveP (.var 0)
  else if i.val = 1 then positiveQ (.var 1)
  else neutralC

/-- Candidate *lossy* interface: each individual ray is standardized
independently, discarding cross-port variable identity. On this particular
fixture, every ray contains at most one variable, so canonical renaming
agrees with the per-ray alpha-shape; this is not asserted as a general
alpha-normalization algorithm. -/
def portwiseShape (s : Star σ 3) : Star σ 3 :=
  fun i => Term.rename (fun _ => 0) (s i)

/-- The interface identifies the two source stars. -/
theorem samePortwiseShape :
    portwiseShape sharedStar = portwiseShape independentStar := by
  funext i
  by_cases h0 : i.val = 0
  · simp [portwiseShape, sharedStar, independentStar, h0]
  · by_cases h1 : i.val = 1
    · simp [portwiseShape, sharedStar, independentStar, h1,
        positiveQ, Term.rename]
    · simp [portwiseShape, sharedStar, independentStar, h0, h1]

/-!
## Independently imposed equations from a common objective test

The test supplies -p(a) and -q(b), with distinct neutral ground symbols
a and b.  The colored complementary outer p/q heads erase to the
plain unary p/q heads below.  The central star has scope 0; the two
test stars have separate scopes 1 and 2 (their rays are ground).
-/

private abbrev V := Fin 3

private def groundA : ScopedTerm σ V := .app (.plain 2) Fin.elim0
private def groundB : ScopedTerm σ V := .app (.plain 3) Fin.elim0

/-- Distinct neutral nullary constructors are unaffected by scoped substitution. -/
private theorem groundA_subst (θ : V → Nat → ScopedTerm σ V) :
    ScopedTerm.subst θ groundA = groundA := by
  apply congrArg (ScopedTerm.app (.plain 2))
  funext i
  exact Fin.elim0 i

private theorem groundB_subst (θ : V → Nat → ScopedTerm σ V) :
    ScopedTerm.subst θ groundB = groundB := by
  apply congrArg (ScopedTerm.app (.plain 3))
  funext i
  exact Fin.elim0 i

private def unaryP (t : ScopedTerm σ V) : ScopedTerm σ V :=
  .app (.plain 0) (fun _ => t)

private def unaryQ (t : ScopedTerm σ V) : ScopedTerm σ V :=
  .app (.plain 1) (fun _ => t)

private def pEquation : ScopedEquation σ V :=
  ⟨unaryP (.var 0 0), unaryP groundA⟩

private def sharedQEquation : ScopedEquation σ V :=
  ⟨unaryQ (.var 0 0), unaryQ groundB⟩

private def independentQEquation : ScopedEquation σ V :=
  ⟨unaryQ (.var 0 1), unaryQ groundB⟩

private theorem groundA_ne_groundB : groundA ≠ groundB := by
  intro h
  cases h

/-- No source-level scoped substitution can solve BOTH equations when
the same star variable appears at the p- and q-ports. -/
theorem shared_context_unsatisfiable :
    ¬ ∃ θ : V → Nat → ScopedTerm σ V,
      ScopedEquation.Satisfied θ pEquation ∧
      ScopedEquation.Satisfied θ sharedQEquation := by
  rintro ⟨θ, hp, hq⟩
  have ha : θ 0 0 = groundA := by
    have h := hp
    simp [ScopedEquation.Satisfied, pEquation, unaryP,
      ScopedTerm.subst] at h
    exact (congrFun h (0 : Fin 1)).trans (groundA_subst θ)
  have hb : θ 0 0 = groundB := by
    have h := hq
    simp [ScopedEquation.Satisfied, sharedQEquation, unaryQ,
      ScopedTerm.subst] at h
    simpa [groundA, groundB, ScopedTerm.subst] using
      (congrFun h (0 : Fin 1))
  exact groundA_ne_groundB (ha.symm.trans hb)

/-- One witness for the independent-port case: X := a and Y := b. -/
private def independentWitness : V → Nat → ScopedTerm σ V :=
  fun v x =>
    if v.val = 0 ∧ x = 0 then groundA
    else if v.val = 0 ∧ x = 1 then groundB
    else .var v x

/-- The same context IS jointly solvable if the two star ports have
independent source variables. -/
theorem independent_context_satisfiable :
    ∃ θ : V → Nat → ScopedTerm σ V,
      ScopedEquation.Satisfied θ pEquation ∧
      ScopedEquation.Satisfied θ independentQEquation := by
  refine ⟨independentWitness, ?_, ?_⟩
  · simp [ScopedEquation.Satisfied, pEquation, unaryP,
      independentWitness, ScopedTerm.subst, groundA]
    funext i
    exact (groundA_subst independentWitness).symm
  · simp [ScopedEquation.Satisfied, independentQEquation, unaryQ,
      independentWitness, ScopedTerm.subst, groundB]
    funext i
    exact (groundB_subst independentWitness).symm

/-- Precise falsification of portwise shape as a sufficient interface
for the named contextual observation "joint equation solvability". -/
theorem portwiseShape_not_contextually_sufficient :
    portwiseShape sharedStar = portwiseShape independentStar ∧
    (¬ ∃ θ : V → Nat → ScopedTerm σ V,
      ScopedEquation.Satisfied θ pEquation ∧
      ScopedEquation.Satisfied θ sharedQEquation) ∧
    (∃ θ : V → Nat → ScopedTerm σ V,
      ScopedEquation.Satisfied θ pEquation ∧
      ScopedEquation.Satisfied θ independentQEquation) :=
  ⟨samePortwiseShape, shared_context_unsatisfiable,
   independent_context_satisfiable⟩

end TranscendentalSyntax.SourceStellar.ContextualPortSharing
