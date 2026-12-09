import TranscendentalSyntax.BinaryUnifierDecoding
import TranscendentalSyntax.FinitePrincipalMGUExistence

/-!
# Reflecting binary universal factorization into source syntax

Originally Study 57. Stage 5 of the bridge.

A binary postsubstitution that makes an encoded source term well
formed need NOT be representable at every arbitrary variable.
Nonetheless, on each variable OCCURRING in the encoded input it
necessarily produces a representable source term. A total
"classically repaired" source substitution therefore agrees with
the binary factor on every variable that matters to that input.

So universal factorization is reflected AUTOMATICALLY once the selected
binary MGU itself is source-representable
(`ScopedEquation.principalOfRepresentableBinary`). The certified solver's
MGU is source-representable: its output respects the source grammar
(`ScopedEquation.certifiedBinaryMGU_grammar`, in `BinaryUnifierGrammar`), so
single equations have principal unifiers
(`ScopedEquation.singleMGUExists_of_binarySolverGrammar`, below, applied in
`BinaryUnifierCorrespondence`).
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature} {V : Type}

/-- Interpret the well-formed images of an arbitrary binary
postsubstitution and leave malformed images as source identity
variables. This is well-defined on ALL source variables, without
pretending every binary image is decodable. -/
noncomputable def ScopedTerm.repairBinarySubstitution
    (code : ScopeCode V)
    (ν : Nat → BinarySyntax σ) :
    V → Nat → ScopedTerm σ V := by
  classical
  exact fun v x =>
    if h : ScopedTerm.BinaryRepresentable code
        (ν (code.encode v x)) then
      ScopedTerm.decodeBinary code (ν (code.encode v x)) h
    else .var v x

/-- On a binary variable image that actually belongs to the source
grammar, the repaired substitution compiles to that exact image. -/
theorem ScopedTerm.encode_repairBinary_on
    (code : ScopeCode V) (ν : Nat → BinarySyntax σ)
    (v : V) (x : Nat)
    (h : ScopedTerm.BinaryRepresentable code
      (ν (code.encode v x))) :
    encodeBinary code
      (repairBinarySubstitution code ν v x) =
      ν (code.encode v x) := by
  classical
  simp [repairBinarySubstitution, dite_eq_left h,
    ScopedTerm.encode_decodeBinary]

/-- **Automatic contextual reflection**: if applying an ARBITRARY
binary substitution to an encoded source term yields an encoded
source term again, the same result is obtained by applying its
source-valued repaired substitution to the original input.

The binary substitution is NOT assumed globally well-formed.
In particular, this theorem justifies reflection of the binary
postsubstitution provided by PRINCIPAL factorization, not only
substitutions pre-certified to preserve all source variables. -/
theorem ScopedTerm.reflect_binarySubst_of_encodedResult
    (code : ScopeCode V) (ν : Nat → BinarySyntax σ)
    (t u : ScopedTerm σ V)
    (h : TranscendentalSyntax.Term.subst ν
      (encodeBinary code t) = encodeBinary code u) :
    ScopedTerm.subst (repairBinarySubstitution code ν) t = u := by
  induction t generalizing u with
  | var v x =>
      have hr : BinaryRepresentable code (ν (code.encode v x)) :=
        ⟨u, h.symm⟩
      apply ScopedTerm.encodeBinary_injective code
      change encodeBinary code (repairBinarySubstitution code ν v x) =
        encodeBinary code u
      rw [encode_repairBinary_on code ν v x hr]
      exact h
  | app head args ih =>
      cases u with
      | var w y =>
          change TranscendentalSyntax.Term.pair
            (.symbol (some head))
            (TranscendentalSyntax.Term.subst ν
              (encodeBinaryArgs (List.ofFn
                (fun i : Fin head.arity => encodeBinary code (args i))))) =
            TranscendentalSyntax.Term.var (code.encode w y) at h
          cases h
      | app other rest =>
          change TranscendentalSyntax.Term.pair
            (.symbol (some head))
            (TranscendentalSyntax.Term.subst ν
              (encodeBinaryArgs (List.ofFn
                (fun i : Fin head.arity => encodeBinary code (args i))))) =
            TranscendentalSyntax.Term.pair
              (.symbol (some other))
              (encodeBinaryArgs (List.ofFn
                (fun i : Fin other.arity => encodeBinary code (rest i)))) at h
          injection h with hh hr
          have hhead : head = other := by
            injection hh with he
            exact Option.some.inj he
          cases hhead
          rw [ScopedTerm.binarySubst_encodeArgs] at hr
          have hlist := ScopedTerm.encodeBinaryArgs_injective
            (List.ofFn (fun i : Fin head.arity =>
              TranscendentalSyntax.Term.subst ν (encodeBinary code (args i))))
            (List.ofFn (fun i : Fin head.arity =>
              encodeBinary code (rest i))) (by
                simpa only [List.map_ofFn, Function.comp_def] using hr)
          change ScopedTerm.app head
            (fun i => ScopedTerm.subst
              (repairBinarySubstitution code ν) (args i)) =
            ScopedTerm.app head rest
          apply congrArg (ScopedTerm.app head)
          funext i
          have hi := congrArg
            (fun l : List (BinarySyntax σ) => l[i.val]?) hlist
          have hchild :
              TranscendentalSyntax.Term.subst ν
                (encodeBinary code (args i)) =
              encodeBinary code (rest i) := by
            simpa [List.getElem?_ofFn, i.isLt] using hi
          exact ih i (rest i) hchild

/-- **Study 57 main theorem**: a PRINCIPAL binary unifier whose
chosen variable images satisfy the actual source grammar induces
a GENUINE principal source-scoped unifier.

Unlike Study 56's solvability reflection, this theorem proves
UNIVERSAL MOST-GENERALITY over ALL source substitutions, without
assuming any representability of the binary postsubstitutions.
The latter is automatically resolved by contextual repair above.

The only assumption is representability of the CHOSEN binary MGU's
variable images. For the certified solver's MGU it is proved in
`BinaryUnifierGrammar` (`ScopedEquation.certifiedBinaryMGU_grammar`), which
gives source MGU existence
(`ScopedEquation.singleMGUExists_of_binarySolverGrammar`, below;
`ScopedEquation.singleMGUExists_fromCertifiedBinary`, in
`BinaryUnifierCorrespondence`). -/
noncomputable def ScopedEquation.principalOfRepresentableBinary
    (code : ScopeCode V)
    (q : ScopedEquation σ V)
    (μ : Nat → BinarySyntax σ)
    (hμ : TranscendentalSyntax.FiniteUnification.Principal
      [(ScopedTerm.encodeBinary code q.lhs,
        ScopedTerm.encodeBinary code q.rhs)] μ)
    (hw : ∀ v x,
      ScopedTerm.BinaryRepresentable code
        (μ (code.encode v x))) :
    ScopedEquation.PrincipalUnifier q := by
  let θ : V → Nat → ScopedTerm σ V :=
    fun v x => ScopedTerm.decodeBinary code
      (μ (code.encode v x)) (hw v x)
  have hθ : ∀ v x, μ (code.encode v x) =
      ScopedTerm.encodeBinary code (θ v x) := by
    intro v x
    exact (ScopedTerm.encode_decodeBinary code _ (hw v x)).symm
  have hsolves : ScopedEquation.Satisfied θ q := by
    apply ScopedTerm.encodeBinary_injective code
    calc
      ScopedTerm.encodeBinary code (ScopedTerm.subst θ q.lhs) =
          TranscendentalSyntax.Term.subst μ
            (ScopedTerm.encodeBinary code q.lhs) :=
        (ScopedTerm.binarySubst_of_encodedImages
          code μ θ hθ q.lhs).symm
      _ = TranscendentalSyntax.Term.subst μ
            (ScopedTerm.encodeBinary code q.rhs) :=
        hμ.1 (ScopedTerm.encodeBinary code q.lhs,
          ScopedTerm.encodeBinary code q.rhs) (by simp)
      _ = ScopedTerm.encodeBinary code (ScopedTerm.subst θ q.rhs) :=
        ScopedTerm.binarySubst_of_encodedImages code μ θ hθ q.rhs
  refine ⟨θ, hsolves, ?_⟩
  intro η hη
  obtain ⟨ν, hν⟩ := hμ.2
    (ScopedTerm.encodeBinarySubstitution code η)
    (ScopedEquation.binaryEncoding_solved code q η hη)
  refine ⟨ScopedTerm.repairBinarySubstitution code ν, ?_⟩
  intro v x
  have hresult :
      TranscendentalSyntax.Term.subst ν
        (ScopedTerm.encodeBinary code (θ v x)) =
      ScopedTerm.encodeBinary code (η v x) := by
    calc
      TranscendentalSyntax.Term.subst ν
          (ScopedTerm.encodeBinary code (θ v x)) =
        TranscendentalSyntax.Term.subst ν (μ (code.encode v x)) := by
          rw [hθ]
      _ = ScopedTerm.encodeBinarySubstitution code η
            (code.encode v x) := (hν (code.encode v x)).symm
      _ = ScopedTerm.encodeBinary code (η v x) :=
        ScopedTerm.encodeBinarySubstitution_on code η v x
  exact (ScopedTerm.reflect_binarySubst_of_encodedResult
    code ν (θ v x) (η v x) hresult).symm

/-- The grammar property of the certified total solver's output: on every
solvable source equation it succeeds, and its images of the encoded source
variables are in the source grammar. It is proved in `BinaryUnifierGrammar`
(`ScopedEquation.certifiedBinaryMGU_grammar`). Combined with the preceding
COMPLETE principality reflection, it discharges the singleton-MGU existence
hypothesis (`ScopedEquation.singleMGUExists_of_binarySolverGrammar`).

The quantifier ranges only over SOLVABLE source equations, so there
is no promise of decoded output for impossible inputs. -/
def ScopedEquation.CertifiedBinaryMGURespectsSourceGrammar
    (code : ScopeCode V) [DecidableEq (Head σ)] : Prop :=
  ∀ q : ScopedEquation σ V,
    (∃ θ : V → Nat → ScopedTerm σ V,
      ScopedEquation.Satisfied θ q) →
    match TranscendentalSyntax.TotalExecutableUnifier.solve
      [(ScopedTerm.encodeBinary code q.lhs,
        ScopedTerm.encodeBinary code q.rhs)] with
    | .solved μ _ =>
        ∀ v x, ScopedTerm.BinaryRepresentable code
          (μ (code.encode v x))
    | .impossible _ => False

/-- Conditional general MGU existence reduces to ONE precise
property of the verified algorithm's OUTPUT SHAPE. No longer any
extra condition on post-factorization substitutions. -/
theorem ScopedEquation.singleMGUExists_of_binarySolverGrammar
    (code : ScopeCode V) [DecidableEq (Head σ)]
    (hgrammar : CertifiedBinaryMGURespectsSourceGrammar (σ := σ) code) :
    ScopedEquation.SingleEquationMGUExists σ V := by
  intro q hs
  have hg := hgrammar q hs
  cases hresult : TranscendentalSyntax.TotalExecutableUnifier.solve
    [(ScopedTerm.encodeBinary code q.lhs,
      ScopedTerm.encodeBinary code q.rhs)] with
  | solved μ cert =>
      have hg' : ∀ v x,
          ScopedTerm.BinaryRepresentable code (μ (code.encode v x)) := by
        simpa only [hresult] using hg
      exact ⟨ScopedEquation.principalOfRepresentableBinary code q μ
        (TranscendentalSyntax.FiniteUnification.Derivation.principal cert) hg'⟩
  | impossible ref =>
      have hg' : False := by
        simp only [hresult] at hg
      exact False.elim hg'

end TranscendentalSyntax.SourceStellar
