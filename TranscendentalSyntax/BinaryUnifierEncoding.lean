import TranscendentalSyntax.ScopedReification
import TranscendentalSyntax.Terms.TotalExecutableUnifier

/-!
# Compiling source terms for the certified binary unifier

Originally Study 55. Stages 1–3 of the bridge (ownership blueprint, audit of the
bridge): encoding, substitution compatibility, and transfer to the solver.

The finite model's total unifier accepts a binary free term algebra,
not Eng–Seiller's arbitrary-arity scoped first-order terms. We
compile each application to a tagged head and an exact-length list of
encoded children, using a DISTINCT terminator symbol. Distinct source
colours/polarities are retained in the tag.

The variable encoder is any injective ScopeCode, including the existing
collision-free ScopeCode.forFin for actual diagram occurrence scopes.
We prove that arbitrary scoped substitutions commute with compilation.
This is necessary but not sufficient for importing a binary principal
unifier. The later stages supply the rest: reflection of the factor
substitutions (`ScopedTerm.reflect_binarySubst_of_encodedResult`, in
`BinaryUnifierReflection`), and closure of the certified solver's output
under the source grammar (`ScopedEquation.certifiedBinaryMGU_grammar`, in
`BinaryUnifierGrammar`).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {V : Type}

abbrev BinarySyntax (σ : Signature) :=
  TranscendentalSyntax.Term (Option (Head σ))

/-- An encoded argument list is represented as a right-associated
binary spine, terminated by a tag DISTINCT from every source head. -/
def ScopedTerm.encodeBinaryArgs (xs : List (BinarySyntax σ)) :
    BinarySyntax σ :=
  xs.foldr TranscendentalSyntax.Term.pair
    (TranscendentalSyntax.Term.symbol none)

/-- Exact source-head tagging plus an arity-length list of encoded
children. This retains all signed-head polarity, arbitrary arity,
ordered arguments and repeated occurrences. -/
def ScopedTerm.encodeBinary (code : ScopeCode V) :
    ScopedTerm σ V → BinarySyntax σ
  | .var v x => .var (code.encode v x)
  | .app head args =>
      .pair (.symbol (some head))
        (encodeBinaryArgs (List.ofFn
          (fun i : Fin head.arity => encodeBinary code (args i))))

/-- Binary substitution respects the right-associated encoded
argument spine, without assuming the substitution preserves the
source grammar. This is an unconditional algebraic statement. -/
theorem ScopedTerm.binarySubst_encodeArgs
    (ρ : Nat → BinarySyntax σ)
    (xs : List (BinarySyntax σ)) :
    TranscendentalSyntax.Term.subst ρ (encodeBinaryArgs xs) =
      encodeBinaryArgs (xs.map (TranscendentalSyntax.Term.subst ρ)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change TranscendentalSyntax.Term.pair
        (TranscendentalSyntax.Term.subst ρ x)
        (TranscendentalSyntax.Term.subst ρ (encodeBinaryArgs xs)) =
        TranscendentalSyntax.Term.pair
          (TranscendentalSyntax.Term.subst ρ x)
          (encodeBinaryArgs
            (xs.map (TranscendentalSyntax.Term.subst ρ)))
      rw [ih]

/-- Lift an arbitrary scoped substitution to binary terms on the
encoded variables, leaving foreign binary variable IDs unchanged.
Classical choice is only used to invert the injective code on its
image; this is NOT an MGU assumption. -/
noncomputable def ScopedTerm.encodeBinarySubstitution
    (code : ScopeCode V)
    (θ : V → Nat → ScopedTerm σ V) :
    Nat → BinarySyntax σ := by
  classical
  exact fun z =>
    if h : ∃ pair : V × Nat, code.encode pair.1 pair.2 = z then
      encodeBinary code (θ (Classical.choose h).1
        (Classical.choose h).2)
    else .var z

/-- The code-inverting binary substitution agrees EXACTLY with the
scoped substitution on every represented occurrence-variable. -/
theorem ScopedTerm.encodeBinarySubstitution_on
    (code : ScopeCode V) (θ : V → Nat → ScopedTerm σ V)
    (v : V) (x : Nat) :
    encodeBinarySubstitution code θ (code.encode v x) =
      encodeBinary code (θ v x) := by
  classical
  unfold encodeBinarySubstitution
  split
  · rename_i h
    obtain ⟨hv, hx⟩ := code.injective (Classical.choose_spec h)
    simp only [hv, hx]
  · rename_i h
    exact False.elim (h ⟨(v,x), rfl⟩)

/-- A source substitution followed by binary compilation is EXACTLY
binary substitution by its lifted variable images. Both the signed
head and the ordered finite argument sequence are preserved, with
no arity bound and no normal-form assumption on the substitution. -/
theorem ScopedTerm.encodeBinary_subst
    (code : ScopeCode V)
    (θ : V → Nat → ScopedTerm σ V)
    (t : ScopedTerm σ V) :
    encodeBinary code (ScopedTerm.subst θ t) =
      TranscendentalSyntax.Term.subst
        (encodeBinarySubstitution code θ) (encodeBinary code t) := by
  induction t with
  | var v x =>
      exact (encodeBinarySubstitution_on code θ v x).symm
  | app head args ih =>
      change TranscendentalSyntax.Term.pair
        (TranscendentalSyntax.Term.symbol (some head))
        (encodeBinaryArgs (List.ofFn
          (fun i : Fin head.arity =>
            encodeBinary code (ScopedTerm.subst θ (args i))))) =
        TranscendentalSyntax.Term.pair
          (TranscendentalSyntax.Term.symbol (some head))
          (TranscendentalSyntax.Term.subst
            (encodeBinarySubstitution code θ)
            (encodeBinaryArgs (List.ofFn
              (fun i : Fin head.arity => encodeBinary code (args i)))))
      apply congrArg (TranscendentalSyntax.Term.pair
        (TranscendentalSyntax.Term.symbol (some head)))
      rw [binarySubst_encodeArgs]
      simp only [List.map_ofFn]
      apply congrArg encodeBinaryArgs
      apply congrArg List.ofFn
      funext i
      exact ih i

/-- Every SOURCE unifier of a scoped equation gives a BINARY unifier
of its arity-tagged encoding. This is a sound source-to-finite-model
direction. Conversely, a binary unifier whose images of the encoded
variables are in the source grammar gives a source unifier
(`ScopedEquation.binarySolves_reflectRepresentable`, in
`BinaryUnifierDecoding`); an arbitrary binary unifier need not be
decodable (`ScopedEquation.binarySolution_not_necessarily_representable`). -/
theorem ScopedEquation.binaryEncoding_solved
    (code : ScopeCode V)
    (q : ScopedEquation σ V)
    (θ : V → Nat → ScopedTerm σ V)
    (hs : ScopedEquation.Satisfied θ q) :
    TranscendentalSyntax.FiniteUnification.Solves
      [(ScopedTerm.encodeBinary code q.lhs,
        ScopedTerm.encodeBinary code q.rhs)]
      (ScopedTerm.encodeBinarySubstitution code θ) := by
  intro e he
  have hEq : e =
      (ScopedTerm.encodeBinary code q.lhs,
       ScopedTerm.encodeBinary code q.rhs) := by
    simpa only [List.mem_singleton] using he
  subst e
  change TranscendentalSyntax.Term.subst
      (ScopedTerm.encodeBinarySubstitution code θ)
      (ScopedTerm.encodeBinary code q.lhs) =
    TranscendentalSyntax.Term.subst
      (ScopedTerm.encodeBinarySubstitution code θ)
      (ScopedTerm.encodeBinary code q.rhs)
  rw [← ScopedTerm.encodeBinary_subst,
    ← ScopedTerm.encodeBinary_subst]
  exact congrArg (ScopedTerm.encodeBinary code) hs

/-- Thus a certified total binary unifier can NEVER report its
mathematically refuted 'impossible' branch for a solvable original
source equation. Its successful principal substitution is decoded in
later stages: it stays in the source grammar
(`ScopedEquation.certifiedBinaryMGU_grammar`, in `BinaryUnifierGrammar`),
so it gives a principal source unifier
(`ScopedEquation.principalOfRepresentableBinary`, in
`BinaryUnifierReflection`). -/
theorem ScopedEquation.binarySolver_noFalseRefutation
    (code : ScopeCode V)
    (q : ScopedEquation σ V)
    [DecidableEq (Head σ)]
    (hs : ∃ θ : V → Nat → ScopedTerm σ V,
      ScopedEquation.Satisfied θ q) :
    match TranscendentalSyntax.TotalExecutableUnifier.solve
        [(ScopedTerm.encodeBinary code q.lhs,
          ScopedTerm.encodeBinary code q.rhs)] with
    | .solved _ _ => True
    | .impossible _ => False := by
  obtain ⟨θ, hθ⟩ := hs
  cases hresult : TranscendentalSyntax.TotalExecutableUnifier.solve
    [(ScopedTerm.encodeBinary code q.lhs,
      ScopedTerm.encodeBinary code q.rhs)] with
  | solved μ cert =>
      trivial
  | impossible hnot =>
      exact (hnot _
        (ScopedEquation.binaryEncoding_solved code q θ hθ)).elim


set_option linter.extra.unusedDecidableInType false in
/-- The certified TOTAL binary solver returns a genuinely PRINCIPAL
binary unifier whenever the ORIGINAL scoped equation is solvable.
The binary most-generality is relative to ALL binary substitutions.
This result does not decode that MGU into scoped syntax;
`ScopedEquation.principalOfRepresentableBinary` (`BinaryUnifierReflection`)
does, given the grammar invariant of `BinaryUnifierGrammar`. -/
theorem ScopedEquation.binaryPrincipal_of_sourceSolvable
    (code : ScopeCode V)
    (q : ScopedEquation σ V)
    [DecidableEq (Head σ)]
    (hs : ∃ θ : V → Nat → ScopedTerm σ V,
      ScopedEquation.Satisfied θ q) :
    ∃ μ : Nat → BinarySyntax σ,
      TranscendentalSyntax.FiniteUnification.Principal
        [(ScopedTerm.encodeBinary code q.lhs,
          ScopedTerm.encodeBinary code q.rhs)] μ := by
  classical
  cases hresult : TranscendentalSyntax.TotalExecutableUnifier.solve
    [(ScopedTerm.encodeBinary code q.lhs,
      ScopedTerm.encodeBinary code q.rhs)] with
  | solved μ cert =>
      exact ⟨μ, TranscendentalSyntax.FiniteUnification.Derivation.principal cert⟩
  | impossible refutation =>
      obtain ⟨θ, hθ⟩ := hs
      exact False.elim
        (refutation _ (ScopedEquation.binaryEncoding_solved code q θ hθ))

set_option linter.extra.unusedDecidableInType false in
/-- An actual UNIVERSAL factorization theorem for the compiled
source problem. Every original scoped unifier is an instance of the
certified binary principal unifier, with ONE common binary
postsubstitution across all occurrence variables.

This theorem neither assumes nor proves that the factorizing
substitution and the binary MGU stay inside the image of the
arbitrary-arity source compiler. For the certified solver's MGU this is
`ScopedEquation.certifiedBinaryMGU_grammar` (`BinaryUnifierGrammar`). For
a factorizing substitution only its values on the variables that occur
matter, and those are reflected into source syntax
(`ScopedTerm.reflect_binarySubst_of_encodedResult`, in
`BinaryUnifierReflection`). -/
theorem ScopedEquation.binaryPrincipal_factors_all_scoped
    (code : ScopeCode V)
    (q : ScopedEquation σ V)
    [DecidableEq (Head σ)]
    (hs : ∃ θ : V → Nat → ScopedTerm σ V,
      ScopedEquation.Satisfied θ q) :
    ∃ μ : Nat → BinarySyntax σ,
      (TranscendentalSyntax.FiniteUnification.Principal
        [(ScopedTerm.encodeBinary code q.lhs,
          ScopedTerm.encodeBinary code q.rhs)] μ) ∧
      ∀ η : V → Nat → ScopedTerm σ V,
        ScopedEquation.Satisfied η q →
        ∃ ν : Nat → BinarySyntax σ,
          ∀ v x, ScopedTerm.encodeBinary code (η v x) =
            TranscendentalSyntax.Term.subst ν
              (μ (code.encode v x)) := by
  obtain ⟨μ, hμ⟩ :=
    ScopedEquation.binaryPrincipal_of_sourceSolvable code q hs
  refine ⟨μ, hμ, ?_⟩
  intro η hη
  obtain ⟨ν, hν⟩ := hμ.2
    (ScopedTerm.encodeBinarySubstitution code η)
    (ScopedEquation.binaryEncoding_solved code q η hη)
  refine ⟨ν, ?_⟩
  intro v x
  exact (ScopedTerm.encodeBinarySubstitution_on code η v x).symm.trans
    (hν (code.encode v x))

end TranscendentalSyntax.SourceStellar
