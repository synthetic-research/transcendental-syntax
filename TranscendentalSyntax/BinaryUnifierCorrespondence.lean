import TranscendentalSyntax.FinitePrincipalMGUExistence
import TranscendentalSyntax.ScopedReification
import TranscendentalSyntax.FiniteModel.TotalExecutableUnifier

/-!
# The permitted bridge to the certified binary unifier

Originally Study 55. This is the only module allowed to import
`FiniteModel`, and no primary module may import it. It compiles source
terms into the binary term algebra of the certified unifier, decodes
representable results, reflects the unifier's principality back to
source syntax, and proves the grammar invariant that makes this work.
Its final theorems give principal unifiers for every signature.

The finite model's total unifier accepts a binary free term algebra,
not Eng–Seiller's arbitrary-arity scoped first-order terms. We
compile each application to a tagged head and an exact-length list of
encoded children, using a DISTINCT terminator atom. Distinct source
colours/polarities are retained in the tag.

The variable encoder is any injective ScopeCode, including the existing
collision-free ScopeCode.forFin for actual diagram occurrence scopes.
We prove that arbitrary scoped substitutions commute with compilation.
This is a necessary but not sufficient condition for importing a
binary principal unifier: closure of binary outputs under the grammar
and transport of arbitrary factor substitutions still need proof.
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
    (TranscendentalSyntax.Term.atom none)

/-- Exact source-head tagging plus an arity-length list of encoded
children. This retains all signed-head polarity, arbitrary arity,
ordered arguments and repeated occurrences. -/
def ScopedTerm.encodeBinary (code : ScopeCode V) :
    ScopedTerm σ V → BinarySyntax σ
  | .var v x => .var (code.encode v x)
  | .app head args =>
      .pair (.atom (some head))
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
        (TranscendentalSyntax.Term.atom (some head))
        (encodeBinaryArgs (List.ofFn
          (fun i : Fin head.arity =>
            encodeBinary code (ScopedTerm.subst θ (args i))))) =
        TranscendentalSyntax.Term.pair
          (TranscendentalSyntax.Term.atom (some head))
          (TranscendentalSyntax.Term.subst
            (encodeBinarySubstitution code θ)
            (encodeBinaryArgs (List.ofFn
              (fun i : Fin head.arity => encodeBinary code (args i)))))
      apply congrArg (TranscendentalSyntax.Term.pair
        (TranscendentalSyntax.Term.atom (some head)))
      rw [binarySubst_encodeArgs]
      simp only [List.map_ofFn]
      apply congrArg encodeBinaryArgs
      apply congrArg List.ofFn
      funext i
      exact ih i

/-- Every SOURCE unifier of a scoped equation gives a BINARY unifier
of its arity-tagged encoding. This is a sound source-to-finite-model
direction; the converse still needs grammatical closure of the
binary unifier's substitution images. -/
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
source equation. No decoding of its successful principal substitution
is claimed; that separate closure requirement is the central
remaining transfer obstacle. -/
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


/-- The certified TOTAL binary solver returns a genuinely PRINCIPAL
binary unifier whenever the ORIGINAL scoped equation is solvable.
The binary most-generality is relative to ALL binary substitutions.
This result does not yet decode that MGU back into scoped syntax. -/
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

/-- An actual UNIVERSAL factorization theorem for the compiled
source problem. Every original scoped unifier is an instance of the
certified binary principal unifier, with ONE common binary
postsubstitution across all occurrence variables.

The factorizing substitution and the binary MGU are not proved to
remain inside the image of the arbitrary-arity source compiler.
That grammatical closure is exactly the remaining MGU transfer
obligation, not something silently assumed by this theorem. -/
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


/-!
## Faithful decoding of the source grammar (Study 56)

The bridge of Study 55 was deliberately only source-to-binary.
Here we prove a partial inverse on *exactly* the legal source
grammar, including every dependent source arity. Being a
binary unifier is not, by itself, evidence of belonging to this
grammar; a separate range condition is retained explicitly.
-/

/-- A binary pair-list spine is injective, because its nil sentinel
is an atom and every nonempty list has an outer pair constructor. -/
theorem ScopedTerm.encodeBinaryArgs_injective
    (xs ys : List (BinarySyntax σ))
    (h : encodeBinaryArgs xs = encodeBinaryArgs ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          change TranscendentalSyntax.Term.atom none =
            TranscendentalSyntax.Term.pair y (encodeBinaryArgs ys) at h
          cases h
  | cons x xs ih =>
      cases ys with
      | nil =>
          change TranscendentalSyntax.Term.pair x
            (encodeBinaryArgs xs) =
            TranscendentalSyntax.Term.atom none at h
          cases h
      | cons y ys =>
          change TranscendentalSyntax.Term.pair x
            (encodeBinaryArgs xs) =
            TranscendentalSyntax.Term.pair y
              (encodeBinaryArgs ys) at h
          injection h with hx hr
          cases hx
          exact congrArg (List.cons x) (ih ys hr)

/-- The encoding of source-scoped terms is injective, even with
nested signed heads, dependent arbitrary arities, repeated children,
and an arbitrary injective occurrence-variable code. -/
theorem ScopedTerm.encodeBinary_injective
    (code : ScopeCode V) :
    Function.Injective (encodeBinary (σ := σ) code) := by
  intro t
  induction t with
  | var v x =>
      intro u hu
      cases u with
      | var w y =>
          change TranscendentalSyntax.Term.var (code.encode v x) =
            TranscendentalSyntax.Term.var (code.encode w y) at hu
          injection hu with hv
          obtain ⟨hw, hy⟩ := code.injective hv
          cases hw
          cases hy
          rfl
      | app head args =>
          change TranscendentalSyntax.Term.var (code.encode v x) =
            TranscendentalSyntax.Term.pair
              (.atom (some head)) _ at hu
          cases hu
  | app head args ih =>
      intro u hu
      cases u with
      | var w y =>
          change TranscendentalSyntax.Term.pair
            (.atom (some head)) _ =
            TranscendentalSyntax.Term.var (code.encode w y) at hu
          cases hu
      | app other rest =>
          change TranscendentalSyntax.Term.pair
            (.atom (some head))
            (encodeBinaryArgs (List.ofFn
              (fun i => encodeBinary code (args i)))) =
            TranscendentalSyntax.Term.pair
              (.atom (some other))
              (encodeBinaryArgs (List.ofFn
                (fun i => encodeBinary code (rest i)))) at hu
          injection hu with hh hr
          have hhead : head = other := by
            injection hh with he
            exact Option.some.inj he
          cases hhead
          have hlist := encodeBinaryArgs_injective
            (List.ofFn (fun i => encodeBinary code (args i)))
            (List.ofFn (fun i => encodeBinary code (rest i))) hr
          have hargs : args = rest := by
            funext i
            have hi := congrArg
              (fun l : List (BinarySyntax σ) => l[i.val]?) hlist
            have henc : encodeBinary code (args i) =
                encodeBinary code (rest i) := by
              simpa [List.getElem?_ofFn, i.isLt] using hi
            exact ih i henc
          cases hargs
          rfl

/-- A binary term lies inside the arity-correct source grammar
exactly when it is the image of a source term. This is a substantive
restriction: bare binary atoms and malformed pair spines do not
automatically belong to the source grammar. -/
def ScopedTerm.BinaryRepresentable
    (code : ScopeCode V) (b : BinarySyntax σ) : Prop :=
  ∃ t : ScopedTerm σ V, encodeBinary code t = b

/-- Decode ONLY binary terms certified to belong to the source
grammar. It is mathematically sound even though the ambient binary
syntax also contains ill-formed source representations. -/
noncomputable def ScopedTerm.decodeBinary
    (code : ScopeCode V) (b : BinarySyntax σ)
    (hb : BinaryRepresentable code b) :
    ScopedTerm σ V :=
  Classical.choose hb

@[simp] theorem ScopedTerm.encode_decodeBinary
    (code : ScopeCode V) (b : BinarySyntax σ)
    (hb : BinaryRepresentable code b) :
    encodeBinary code (decodeBinary code b hb) = b :=
  Classical.choose_spec hb

@[simp] theorem ScopedTerm.decode_encodeBinary
    (code : ScopeCode V) (t : ScopedTerm σ V) :
    decodeBinary code (encodeBinary code t) ⟨t, rfl⟩ = t := by
  apply encodeBinary_injective code
  exact encode_decodeBinary code _ _

/-- Actual finite diagram occurrence-code ranges exhaust the
whole binary variable namespace as soon as there is at least one
vertex. There is thus NO unused/foreign binary variable ID for
these actual nonempty scopes. This fact alone does not guarantee
grammar closure of the solver's structured term images. -/
theorem ScopeCode.forFin_surjective
    (n : Nat) (hn : 0 < n) :
    Function.Surjective (fun p : Fin n × Nat =>
      (ScopeCode.forFin n).encode p.1 p.2) := by
  intro z
  let v : Fin n := ⟨z % n, Nat.mod_lt z hn⟩
  refine ⟨(v, z / n), ?_⟩
  change n * (z / n) + (z % n) = z
  simpa only [Nat.add_comm] using (Nat.mod_add_div z n)

/-- For empty vertex scope, no scoped variable is available, and
the image of source-term encoding contains no binary variables. This
is deliberately distinguished from the surjective nonempty case. -/
theorem ScopeCode.forFin_zero_no_variable (z : Nat) :
    ¬ ∃ p : Fin 0 × Nat, (ScopeCode.forFin 0).encode p.1 p.2 = z := by
  rintro ⟨p, _⟩
  exact Fin.elim0 p.1


/-- Pointwise agreement of an arbitrary binary substitution with
encoded source images suffices for agreement on WHOLE compiled terms.
Crucially, no restriction is placed on the binary substitution's
values at unrelated binary variable IDs. -/
theorem ScopedTerm.binarySubst_of_encodedImages
    (code : ScopeCode V)
    (μ : Nat → BinarySyntax σ)
    (θ : V → Nat → ScopedTerm σ V)
    (hμ : ∀ v x, μ (code.encode v x) = encodeBinary code (θ v x))
    (t : ScopedTerm σ V) :
    TranscendentalSyntax.Term.subst μ (encodeBinary code t) =
      encodeBinary code (ScopedTerm.subst θ t) := by
  induction t with
  | var v x =>
      exact hμ v x
  | app head args ih =>
      change TranscendentalSyntax.Term.pair
        (.atom (some head))
        (TranscendentalSyntax.Term.subst μ
          (encodeBinaryArgs (List.ofFn
            (fun i : Fin head.arity => encodeBinary code (args i))))) =
        TranscendentalSyntax.Term.pair
          (.atom (some head))
          (encodeBinaryArgs (List.ofFn
            (fun i : Fin head.arity =>
              encodeBinary code (ScopedTerm.subst θ (args i)))))
      apply congrArg (TranscendentalSyntax.Term.pair
        (TranscendentalSyntax.Term.atom (some head)))
      rw [binarySubst_encodeArgs]
      simp only [List.map_ofFn]
      apply congrArg encodeBinaryArgs
      apply congrArg List.ofFn
      funext i
      exact ih i

/-- Any binary substitution whose images at the SOURCE variables
have certified arity-correct decodings reflects binary satisfaction
back into GENUINE scoped equation satisfaction. This is the exact
soundness of decoding for solutions, not an assumption that all
binary substitutions are decodable. -/
theorem ScopedEquation.binarySolves_reflectRepresentable
    (code : ScopeCode V)
    (q : ScopedEquation σ V)
    (μ : Nat → BinarySyntax σ)
    (hμ : ∀ v x,
      ScopedTerm.BinaryRepresentable code (μ (code.encode v x)))
    (hsolves : TranscendentalSyntax.FiniteUnification.Solves
      [(ScopedTerm.encodeBinary code q.lhs,
        ScopedTerm.encodeBinary code q.rhs)] μ) :
    ∃ θ : V → Nat → ScopedTerm σ V,
      ScopedEquation.Satisfied θ q := by
  let θ : V → Nat → ScopedTerm σ V :=
    fun v x => ScopedTerm.decodeBinary code
      (μ (code.encode v x)) (hμ v x)
  have hθ : ∀ v x, μ (code.encode v x) =
      ScopedTerm.encodeBinary code (θ v x) := by
    intro v x
    exact (ScopedTerm.encode_decodeBinary code _ (hμ v x)).symm
  have heq := hsolves
    (ScopedTerm.encodeBinary code q.lhs,
     ScopedTerm.encodeBinary code q.rhs) (by simp)
  have hs : ScopedTerm.encodeBinary code
      (ScopedTerm.subst θ q.lhs) =
      ScopedTerm.encodeBinary code (ScopedTerm.subst θ q.rhs) := by
    calc
      ScopedTerm.encodeBinary code (ScopedTerm.subst θ q.lhs) =
          TranscendentalSyntax.Term.subst μ
            (ScopedTerm.encodeBinary code q.lhs) :=
        (ScopedTerm.binarySubst_of_encodedImages code μ θ hθ q.lhs).symm
      _ = TranscendentalSyntax.Term.subst μ
            (ScopedTerm.encodeBinary code q.rhs) := heq
      _ = ScopedTerm.encodeBinary code
            (ScopedTerm.subst θ q.rhs) :=
        ScopedTerm.binarySubst_of_encodedImages code μ θ hθ q.rhs
  exact ⟨θ, ScopedTerm.encodeBinary_injective code hs⟩

/-- The binary atom used as the argument-list terminator is
NOT a well-formed source term, for any source signature or scope.
Even surjectivity of the variable code cannot remove this genuine
constructor-grammar obstruction. -/
theorem ScopedTerm.not_representable_terminator
    (code : ScopeCode V) :
    ¬ BinaryRepresentable code
      (TranscendentalSyntax.Term.atom none : BinarySyntax σ) := by
  rintro ⟨t, ht⟩
  cases t with
  | var v x =>
      change TranscendentalSyntax.Term.var (code.encode v x) =
        TranscendentalSyntax.Term.atom none at ht
      cases ht
  | app head args =>
      change TranscendentalSyntax.Term.pair (.atom (some head)) _ =
        TranscendentalSyntax.Term.atom none at ht
      cases ht


/-- Exact correspondence between original source *solvability* and
binary solvability restricted to **source-representable images of
all scoped variables**. This is an iff, not just the forward
simulation proved in Study 55, and holds for arbitrary source
arities and nested signed heads. The range condition cannot be
discarded without an independent grammar-preservation theorem. -/
theorem ScopedEquation.sourceSolvable_iff_representableBinarySolvable
    (code : ScopeCode V) (q : ScopedEquation σ V) :
    (∃ θ : V → Nat → ScopedTerm σ V,
      ScopedEquation.Satisfied θ q) ↔
    ∃ μ : Nat → BinarySyntax σ,
      TranscendentalSyntax.FiniteUnification.Solves
        [(ScopedTerm.encodeBinary code q.lhs,
          ScopedTerm.encodeBinary code q.rhs)] μ ∧
      ∀ v x,
        ScopedTerm.BinaryRepresentable code
          (μ (code.encode v x)) := by
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨ScopedTerm.encodeBinarySubstitution code θ,
      ScopedEquation.binaryEncoding_solved code q θ hθ, ?_⟩
    intro v x
    rw [ScopedTerm.encodeBinarySubstitution_on]
    exact ⟨θ v x, rfl⟩
  · rintro ⟨μ, hs, hwf⟩
    exact ScopedEquation.binarySolves_reflectRepresentable
      code q μ hwf hs

/-- An entire arbitrarily indexed source equation FAMILY is
solvable iff there is ONE binary substitution simultaneously
solving all compiled equations AND whose every source-variable
image is well formed. Index multiplicity and occurrence identity
are never quotiented or discarded. -/
theorem ScopedEquation.familySolvable_iff_representableBinary
    {E : Type}
    (code : ScopeCode V) (P : E → ScopedEquation σ V) :
    ScopedEquation.FamilySolvable P ↔
    ∃ μ : Nat → BinarySyntax σ,
      (∀ e,
        TranscendentalSyntax.Term.subst μ
          (ScopedTerm.encodeBinary code (P e).lhs) =
        TranscendentalSyntax.Term.subst μ
          (ScopedTerm.encodeBinary code (P e).rhs)) ∧
      (∀ v x, ScopedTerm.BinaryRepresentable code
        (μ (code.encode v x))) := by
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨ScopedTerm.encodeBinarySubstitution code θ, ?_, ?_⟩
    · intro e
      calc
        TranscendentalSyntax.Term.subst
            (ScopedTerm.encodeBinarySubstitution code θ)
            (ScopedTerm.encodeBinary code (P e).lhs) =
          ScopedTerm.encodeBinary code
            (ScopedTerm.subst θ (P e).lhs) :=
          (ScopedTerm.encodeBinary_subst code θ (P e).lhs).symm
        _ = ScopedTerm.encodeBinary code
            (ScopedTerm.subst θ (P e).rhs) :=
          congrArg (ScopedTerm.encodeBinary code) (hθ e)
        _ = TranscendentalSyntax.Term.subst
            (ScopedTerm.encodeBinarySubstitution code θ)
            (ScopedTerm.encodeBinary code (P e).rhs) :=
          ScopedTerm.encodeBinary_subst code θ (P e).rhs
    · intro v x
      rw [ScopedTerm.encodeBinarySubstitution_on]
      exact ⟨θ v x, rfl⟩
  · rintro ⟨μ, hs, hwf⟩
    let θ : V → Nat → ScopedTerm σ V :=
      fun v x => ScopedTerm.decodeBinary code
        (μ (code.encode v x)) (hwf v x)
    have hθ : ∀ v x, μ (code.encode v x) =
        ScopedTerm.encodeBinary code (θ v x) := by
      intro v x
      exact (ScopedTerm.encode_decodeBinary code _ (hwf v x)).symm
    refine ⟨θ, ?_⟩
    intro e
    apply ScopedTerm.encodeBinary_injective code
    calc
      ScopedTerm.encodeBinary code (ScopedTerm.subst θ (P e).lhs) =
          TranscendentalSyntax.Term.subst μ
            (ScopedTerm.encodeBinary code (P e).lhs) :=
        (ScopedTerm.binarySubst_of_encodedImages
          code μ θ hθ (P e).lhs).symm
      _ = TranscendentalSyntax.Term.subst μ
            (ScopedTerm.encodeBinary code (P e).rhs) := hs e
      _ = ScopedTerm.encodeBinary code
            (ScopedTerm.subst θ (P e).rhs) :=
        ScopedTerm.binarySubst_of_encodedImages
          code μ θ hθ (P e).rhs


/-- A concrete FALSE transfer principle: even for the simplest
source-reflexive equation in a one-vertex diagram scope, an arbitrary
binary solution may replace every variable by the malformed naked
argument-list terminator. Binary satisfaction ALONE does not certify
that the chosen substitution can be decoded. This does not refute
the separate possibility that the CERTIFIED solver returns a
grammar-preserving principal substitution. -/
theorem ScopedEquation.binarySolution_not_necessarily_representable
    (σ : Signature) :
    ∃ (q : ScopedEquation σ (Fin 1))
      (μ : Nat → BinarySyntax σ),
      TranscendentalSyntax.FiniteUnification.Solves
        [(ScopedTerm.encodeBinary (ScopeCode.forFin 1) q.lhs,
          ScopedTerm.encodeBinary (ScopeCode.forFin 1) q.rhs)] μ ∧
      ¬ (∀ v x, ScopedTerm.BinaryRepresentable
        (ScopeCode.forFin 1)
        (μ ((ScopeCode.forFin 1).encode v x))) := by
  let v : Fin 1 := ⟨0, by omega⟩
  let q : ScopedEquation σ (Fin 1) := ⟨.var v 0, .var v 0⟩
  let μ : Nat → BinarySyntax σ := fun _ =>
    TranscendentalSyntax.Term.atom none
  refine ⟨q, μ, ?_, ?_⟩
  · intro e he
    have hh : e =
        (ScopedTerm.encodeBinary (ScopeCode.forFin 1) q.lhs,
         ScopedTerm.encodeBinary (ScopeCode.forFin 1) q.rhs) := by
      simpa only [List.mem_singleton] using he
    subst e
    rfl
  · intro hall
    exact ScopedTerm.not_representable_terminator
      (ScopeCode.forFin 1) (hall v 0)


/-!
## Reflecting binary universal factorization into source syntax (Study 57)

A binary postsubstitution that makes an encoded source term well
formed need NOT be representable at every arbitrary variable.
Nonetheless, on each variable OCCURRING in the encoded input it
necessarily produces a representable source term. A total
"classically repaired" source substitution therefore agrees with
the binary factor on every variable that matters to that input.

This removes the SECOND transfer gate from Study 56: universal
factorization is reflected AUTOMATICALLY once the selected binary
MGU itself is source-representable. Only output-grammar closure of
the certified solver remains open.
-/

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
  simp [repairBinarySubstitution, dif_pos h,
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
            (.atom (some head))
            (TranscendentalSyntax.Term.subst ν
              (encodeBinaryArgs (List.ofFn
                (fun i : Fin head.arity => encodeBinary code (args i))))) =
            TranscendentalSyntax.Term.var (code.encode w y) at h
          cases h
      | app other rest =>
          change TranscendentalSyntax.Term.pair
            (.atom (some head))
            (TranscendentalSyntax.Term.subst ν
              (encodeBinaryArgs (List.ofFn
                (fun i : Fin head.arity => encodeBinary code (args i))))) =
            TranscendentalSyntax.Term.pair
              (.atom (some other))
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

The only remaining assumption is representability of the CHOSEN
binary MGU's variable images. Source-native MGU existence does not
follow until the certified solver's grammar-preservation is proved. -/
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

/-- The exact remaining computational obligation is named directly
against the certified total solver. A future proof of this
property, combined with the preceding COMPLETE principality
reflection, discharges the source singleton-MGU existence gate.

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
        simpa only [hresult] using hg
      exact False.elim hg'



/-!
## Three source-grammar closure lemmas for solver invariants (Study 58)

The binary free-term solver may construct terms that are not encodings of
genuine scoped source terms. The following proofs isolate exactly the
grammar-preserving operations that are already justified independently of
the recursive solver's branch selection.

The remaining gate is still to establish a sorting invariant for every
intermediate equation generated by `decideBounded`; the lemmas below do
not assume that invariant or assert the final algorithm-output theorem.
-/

/-- Substitution of a compiled source term stays in the source grammar
whenever the substitution's values on encoded source variables do. No
claim is made about its values on foreign binary variable identifiers. -/
theorem ScopedTerm.binaryRepresentable_subst
    (code : ScopeCode V)
    (ν : Nat → BinarySyntax σ)
    (hν : ∀ v x, BinaryRepresentable code (ν (code.encode v x)))
    (t : ScopedTerm σ V) :
    BinaryRepresentable code
      (TranscendentalSyntax.Term.subst ν (encodeBinary code t)) := by
  classical
  let θ : V → Nat → ScopedTerm σ V :=
    fun v x => decodeBinary code (ν (code.encode v x)) (hν v x)
  have hθ : ∀ v x,
      ν (code.encode v x) = encodeBinary code (θ v x) := by
    intro v x
    exact (encode_decodeBinary code _ (hν v x)).symm
  exact ⟨ScopedTerm.subst θ t,
    (binarySubst_of_encodedImages code ν θ hθ t).symm⟩

/-- The source-grammar image condition is preserved by the
same substitution composition operator used in certified binary
unification, provided BOTH substitutions preserve the source grammar
on the encoded scoped variables. -/
theorem ScopedTerm.binaryRepresentable_compose
    (code : ScopeCode V)
    (μ ν : Nat → BinarySyntax σ)
    (hμ : ∀ v x, BinaryRepresentable code (μ (code.encode v x)))
    (hν : ∀ v x, BinaryRepresentable code (ν (code.encode v x))) :
    ∀ v x, BinaryRepresentable code
      (TranscendentalSyntax.FiniteUnification.compose μ ν
        (code.encode v x)) := by
  intro v x
  obtain ⟨t, ht⟩ := hμ v x
  change BinaryRepresentable code
    (TranscendentalSyntax.Term.subst ν (μ (code.encode v x)))
  rw [← ht]
  exact binaryRepresentable_subst code ν hν t

/-- Eliminating a SOURCE variable against an encoded SOURCE term
produces a grammar-preserving elementary binary substitution.
This statement is independent of the occurs check: the latter is
needed for unification soundness, not source-grammar closure. -/
theorem ScopedTerm.binaryRepresentable_single
    (code : ScopeCode V)
    (v₀ : V) (x₀ : Nat) (t : ScopedTerm σ V) :
    ∀ v x, BinaryRepresentable code
      (TranscendentalSyntax.Term.single (code.encode v₀ x₀)
        (encodeBinary code t) (code.encode v x)) := by
  intro v x
  by_cases h : code.encode v x = code.encode v₀ x₀
  · simpa [TranscendentalSyntax.Term.single, h] using
      (show BinaryRepresentable code (encodeBinary code t) from
        ⟨t, rfl⟩)
  · simpa [TranscendentalSyntax.Term.single, h] using
      (show BinaryRepresentable code
        (TranscendentalSyntax.Term.var (code.encode v x)) from
        ⟨ScopedTerm.var v x, rfl⟩)



/-!
## Sorted equation grammar of the certified binary solver

The binary encoder introduces two auxiliary syntactic categories,
argument-list spines and head tags. These are not source terms.
The actual unifier may decompose equations into these categories,
but it must only eliminate a variable at a *source-term* position.
-/

/-- The three sorts of binary subexpressions generated by our source
encoding. Neither argument spines nor tags contain free variables
outside nested *complete* source terms. -/
inductive ScopedTerm.BinaryPosition where
  | source
  | arguments
  | tag
  deriving DecidableEq

/-- A binary subterm is well sorted if it is either a complete
source term, a list of complete source arguments, or a head tag. -/
def ScopedTerm.AtBinaryPosition
    (code : ScopeCode V) :
    ScopedTerm.BinaryPosition → BinarySyntax σ → Prop
  | .source, b => BinaryRepresentable code b
  | .arguments, b =>
      ∃ xs : List (ScopedTerm σ V),
        encodeBinaryArgs (xs.map (encodeBinary code)) = b
  | .tag, b =>
      ∃ h : Head σ, TranscendentalSyntax.Term.atom (some h) = b

/-- Two equation sides carry the same *kind* of binary subterm. -/
def ScopedTerm.AlignedBinaryEquation
    (code : ScopeCode V)
    (e : TranscendentalSyntax.FiniteUnification.Equation
      (Option (Head σ))) : Prop :=
  ∃ k : BinaryPosition,
    AtBinaryPosition code k e.1 ∧ AtBinaryPosition code k e.2

def ScopedTerm.AlignedBinarySystem
    (code : ScopeCode V)
    (eqs : List (TranscendentalSyntax.FiniteUnification.Equation
      (Option (Head σ)))) : Prop :=
  ∀ e ∈ eqs, AlignedBinaryEquation code e

/-- Any pair of genuine source equations is aligned at source-term
positions before the binary solver begins decomposing it. -/
theorem ScopedTerm.encodedEquation_aligned
    (code : ScopeCode V) (s t : ScopedTerm σ V) :
    AlignedBinaryEquation code (encodeBinary code s, encodeBinary code t) :=
  ⟨.source, ⟨s, rfl⟩, ⟨t, rfl⟩⟩

/-- An equation with a binary variable on the left and matching sorts
on both sides necessarily binds a *source* variable to a genuine
encoded source term. A spine or tag can never be a variable pivot. -/
theorem ScopedTerm.aligned_var_has_source_rhs
    (code : ScopeCode V) (z : Nat) (b : BinarySyntax σ)
    (h : AlignedBinaryEquation code
      (TranscendentalSyntax.Term.var z, b)) :
    ∃ v : V, ∃ x : Nat, ∃ t : ScopedTerm σ V,
      z = code.encode v x ∧ encodeBinary code t = b := by
  obtain ⟨k, hl, hr⟩ := h
  cases k with
  | source =>
      obtain ⟨t, ht⟩ := hl
      obtain ⟨u, hu⟩ := hr
      cases t with
      | var v x =>
          change TranscendentalSyntax.Term.var (code.encode v x) =
            TranscendentalSyntax.Term.var z at ht
          exact ⟨v, x, u, (TranscendentalSyntax.Term.var.inj ht).symm, hu⟩
      | app head args =>
          change TranscendentalSyntax.Term.pair _ _ =
            TranscendentalSyntax.Term.var z at ht
          cases ht
  | arguments =>
      obtain ⟨xs, hx⟩ := hl
      cases xs with
      | nil =>
          change TranscendentalSyntax.Term.atom none =
            TranscendentalSyntax.Term.var z at hx
          cases hx
      | cons t ts =>
          change TranscendentalSyntax.Term.pair _ _ =
            TranscendentalSyntax.Term.var z at hx
          cases hx
  | tag =>
      obtain ⟨head, hh⟩ := hl
      change TranscendentalSyntax.Term.atom (some head) =
        TranscendentalSyntax.Term.var z at hh
      cases hh

/-- Decomposition of aligned pair equations produces two separately
aligned equations. The left component is a tag for source applications
and a source term for list cons; the right component is always
an argument-list spine. -/
theorem ScopedTerm.aligned_pair_decomposition
    (code : ScopeCode V)
    (a b c d : BinarySyntax σ)
    (h : AlignedBinaryEquation code
      (TranscendentalSyntax.Term.pair a b,
       TranscendentalSyntax.Term.pair c d)) :
    AlignedBinaryEquation code (a,c) ∧
    AlignedBinaryEquation code (b,d) := by
  obtain ⟨k, hl, hr⟩ := h
  cases k with
  | source =>
      obtain ⟨t, ht⟩ := hl
      obtain ⟨u, hu⟩ := hr
      cases t with
      | var v x =>
          change TranscendentalSyntax.Term.var (code.encode v x) =
            TranscendentalSyntax.Term.pair a b at ht
          cases ht
      | app head args =>
          cases u with
          | var v x =>
              change TranscendentalSyntax.Term.var (code.encode v x) =
                TranscendentalSyntax.Term.pair c d at hu
              cases hu
          | app other otherArgs =>
              change TranscendentalSyntax.Term.pair
                (.atom (some head))
                (encodeBinaryArgs (List.ofFn (fun i =>
                  encodeBinary code (args i)))) =
                TranscendentalSyntax.Term.pair a b at ht
              change TranscendentalSyntax.Term.pair
                (.atom (some other))
                (encodeBinaryArgs (List.ofFn (fun i =>
                  encodeBinary code (otherArgs i)))) =
                TranscendentalSyntax.Term.pair c d at hu
              injection ht with htagL hargsL
              injection hu with htagR hargsR
              constructor
              · exact ⟨.tag, ⟨head, htagL⟩, ⟨other, htagR⟩⟩
              · refine ⟨.arguments, ?_, ?_⟩
                · exact ⟨List.ofFn args, by
                    simpa only [List.map_ofFn, Function.comp_def] using hargsL⟩
                · exact ⟨List.ofFn otherArgs, by
                    simpa only [List.map_ofFn, Function.comp_def] using hargsR⟩
  | arguments =>
      obtain ⟨xs, hx⟩ := hl
      obtain ⟨ys, hy⟩ := hr
      cases xs with
      | nil =>
          change TranscendentalSyntax.Term.atom none =
            TranscendentalSyntax.Term.pair a b at hx
          cases hx
      | cons x xs =>
          cases ys with
          | nil =>
              change TranscendentalSyntax.Term.atom none =
                TranscendentalSyntax.Term.pair c d at hy
              cases hy
          | cons y ys =>
              change TranscendentalSyntax.Term.pair
                (encodeBinary code x)
                (encodeBinaryArgs (xs.map (encodeBinary code))) =
                TranscendentalSyntax.Term.pair a b at hx
              change TranscendentalSyntax.Term.pair
                (encodeBinary code y)
                (encodeBinaryArgs (ys.map (encodeBinary code))) =
                TranscendentalSyntax.Term.pair c d at hy
              injection hx with hxL hxR
              injection hy with hyL hyR
              constructor
              · exact ⟨.source, ⟨x, hxL⟩, ⟨y, hyL⟩⟩
              · exact ⟨.arguments, ⟨xs, hxR⟩, ⟨ys, hyR⟩⟩
  | tag =>
      obtain ⟨head, hh⟩ := hl
      change TranscendentalSyntax.Term.atom (some head) =
        TranscendentalSyntax.Term.pair a b at hh
      cases hh



/-- Substitution with valid source-variable images preserves the sort of
*every* binary subexpression, including the auxiliary argument spines
and constant head tags. -/
theorem ScopedTerm.atBinaryPosition_subst
    (code : ScopeCode V) (ν : Nat → BinarySyntax σ)
    (hν : ∀ v x, BinaryRepresentable code (ν (code.encode v x)))
    (k : BinaryPosition) (b : BinarySyntax σ)
    (hb : AtBinaryPosition code k b) :
    AtBinaryPosition code k (TranscendentalSyntax.Term.subst ν b) := by
  cases k with
  | source =>
      obtain ⟨t, ht⟩ := hb
      rw [← ht]
      exact binaryRepresentable_subst code ν hν t
  | tag =>
      obtain ⟨head, hh⟩ := hb
      rw [← hh]
      exact ⟨head, rfl⟩
  | arguments =>
      obtain ⟨xs, hx⟩ := hb
      rw [← hx, binarySubst_encodeArgs]
      let ys : List (ScopedTerm σ V) :=
        xs.map (fun t => decodeBinary code
          (TranscendentalSyntax.Term.subst ν (encodeBinary code t))
          (binaryRepresentable_subst code ν hν t))
      refine ⟨ys, ?_⟩
      apply congrArg encodeBinaryArgs
      simp only [ys, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro t _
      exact encode_decodeBinary code _
        (binaryRepresentable_subst code ν hν t)

/-- The typed equation invariant is stable when both sides undergo a
source-grammar-preserving binary substitution. -/
theorem ScopedTerm.alignedEquation_subst
    (code : ScopeCode V) (ν : Nat → BinarySyntax σ)
    (hν : ∀ v x, BinaryRepresentable code (ν (code.encode v x)))
    (e : TranscendentalSyntax.FiniteUnification.Equation
      (Option (Head σ)))
    (h : AlignedBinaryEquation code e) :
    AlignedBinaryEquation code
      (TranscendentalSyntax.Term.subst ν e.1,
       TranscendentalSyntax.Term.subst ν e.2) := by
  obtain ⟨k, hl, hr⟩ := h
  exact ⟨k, atBinaryPosition_subst code ν hν k e.1 hl,
    atBinaryPosition_subst code ν hν k e.2 hr⟩

theorem ScopedTerm.alignedSystem_transform
    (code : ScopeCode V) (ν : Nat → BinarySyntax σ)
    (hν : ∀ v x, BinaryRepresentable code (ν (code.encode v x)))
    (eqs : List (TranscendentalSyntax.FiniteUnification.Equation
      (Option (Head σ))))
    (h : AlignedBinarySystem code eqs) :
    AlignedBinarySystem code
      (TranscendentalSyntax.FiniteUnification.transform ν eqs) := by
  intro e he
  obtain ⟨old, hold, heq⟩ := List.mem_map.mp he
  subst e
  exact alignedEquation_subst code ν hν old (h old hold)

/-- Every successful *proof-carrying binary unification derivation*
on well-sorted encoded equations preserves the source term grammar
at every source-coded variable. The derivation may enter auxiliary
argument-spine or tag equations through decomposition, but neither
kind permits a variable elimination pivot. -/
theorem ScopedTerm.alignedDerivation_preserves_source
    (code : ScopeCode V)
    {eqs : List (TranscendentalSyntax.FiniteUnification.Equation
      (Option (Head σ)))}
    {μ : Nat → BinarySyntax σ}
    (h : TranscendentalSyntax.FiniteUnification.Derivation eqs μ)
    (hwell : AlignedBinarySystem code eqs) :
    ∀ v x, BinaryRepresentable code (μ (code.encode v x)) := by
  induction h with
  | empty =>
      intro v x
      exact ⟨.var v x, rfl⟩
  | @reflexive t eqs ν hrest ih =>
      apply ih
      intro e he
      exact hwell e (by simp [he])
  | @orient t z eqs ν hrest ih =>
      apply ih
      intro e he
      rcases List.mem_cons.mp he with hfirst | htail
      · subst e
        obtain ⟨k, hl, hr⟩ := hwell (t, .var z) (by simp)
        exact ⟨k, hr, hl⟩
      · exact hwell e (by simp [htail])
  | @pair a b c d eqs ν hrest ih =>
      have hpair := aligned_pair_decomposition code a b c d
        (hwell (.pair a b, .pair c d) (by simp))
      apply ih
      intro e he
      rcases List.mem_cons.mp he with hfirst | hrest'
      · subst e
        exact hpair.1
      · rcases List.mem_cons.mp hrest' with hsecond | htail
        · subst e
          exact hpair.2
        · exact hwell e (by simp [htail])
  | @eliminate z rhs eqs ν habsent hrest ih =>
      have hhead : AlignedBinaryEquation code (.var z, rhs) :=
        hwell (.var z, rhs) (by simp)
      obtain ⟨v₀, x₀, t, hz, ht⟩ :=
        aligned_var_has_source_rhs code z rhs hhead
      let pivot : Nat → BinarySyntax σ :=
        TranscendentalSyntax.Term.single z rhs
      have hpivot : ∀ v x, BinaryRepresentable code
          (pivot (code.encode v x)) := by
        intro v x
        change BinaryRepresentable code
          (TranscendentalSyntax.Term.single z rhs (code.encode v x))
        rw [hz, ← ht]
        exact binaryRepresentable_single code v₀ x₀ t v x
      have htail : AlignedBinarySystem code eqs := by
        intro e he
        exact hwell e (by simp [he])
      have hnext : AlignedBinarySystem code
          (TranscendentalSyntax.FiniteUnification.transform pivot eqs) :=
        alignedSystem_transform code pivot hpivot eqs htail
      have hν := ih hnext
      exact binaryRepresentable_compose code pivot ν hpivot hν



/-- The actual total certified binary solver never selects malformed
source-variable images when started on a solvable encoded source
equation. This closes the outstanding solver-output grammar gate:
the solver's successful certificate is an aligned derivation. -/
theorem ScopedEquation.certifiedBinaryMGU_grammar
    (code : ScopeCode V) [DecidableEq (Head σ)] :
    CertifiedBinaryMGURespectsSourceGrammar (σ := σ) code := by
  intro q hs
  have haligned : ScopedTerm.AlignedBinarySystem code
      [(ScopedTerm.encodeBinary code q.lhs,
        ScopedTerm.encodeBinary code q.rhs)] := by
    intro e he
    have heq : e =
        (ScopedTerm.encodeBinary code q.lhs,
         ScopedTerm.encodeBinary code q.rhs) := by
      simpa only [List.mem_singleton] using he
    subst e
    exact ScopedTerm.encodedEquation_aligned code q.lhs q.rhs
  cases hresult : TranscendentalSyntax.TotalExecutableUnifier.solve
      [(ScopedTerm.encodeBinary code q.lhs,
        ScopedTerm.encodeBinary code q.rhs)] with
  | solved μ certificate =>
      exact ScopedTerm.alignedDerivation_preserves_source
        code certificate haligned
  | impossible refutation =>
      obtain ⟨θ, hθ⟩ := hs
      exact False.elim (refutation _
        (ScopedEquation.binaryEncoding_solved code q θ hθ))

/-- Full source-level single-equation MGU existence for arbitrary
ranked signatures, nested colours and occurrence-scoped variables,
derived from the actual total binary solver and its sorted-derivation
invariant. No source grammar or factorization assumption remains. -/
theorem ScopedEquation.singleMGUExists_fromCertifiedBinary
    (code : ScopeCode V) :
    ScopedEquation.SingleEquationMGUExists σ V := by
  classical
  exact ScopedEquation.singleMGUExists_of_binarySolverGrammar code
    (ScopedEquation.certifiedBinaryMGU_grammar code)



/-- Every finite jointly solvable family of genuine scoped source
equations has a principal solution, including duplicate equations
indexed by distinct diagram edges. This instantiates the existing
finite-family induction with the now-established singleton theorem. -/
theorem ScopedEquation.principalFamily_exists_certified
    (code : ScopeCode V) (n : Nat)
    (P : Fin n → ScopedEquation σ V)
    (h : ScopedEquation.FamilySolvable P) :
    Nonempty (ScopedEquation.PrincipalFamilySolution P) := by
  classical
  exact ScopedEquation.PrincipalFamilySolution.exists_fin_of_singleMGU
    (ScopedEquation.singleMGUExists_fromCertifiedBinary code) n P h

/-- Every correct 2022-style source diagram has a principal solution
of its complete occurrence-scoped, edge-indexed underlying problem,
without the earlier standalone single-equation MGU hypothesis.
This is a unification theorem, not an unrestricted fusion theorem. -/
theorem DiagramOver.principalProblemSolution_exists_certified
    {Ψ : Constellation σ} {A : Bool → Nat → Prop}
    (δ : DiagramOver Ψ A) (hc : δ.correct2022) :
    Nonempty δ.PrincipalProblemSolution := by
  classical
  let code : ScopeCode (Fin δ.diagram.presentation.graph.vertexCount) :=
    ScopeCode.forFin δ.diagram.presentation.graph.vertexCount
  exact δ.principalProblemSolution_exists_of_singleMGU hc
    (ScopedEquation.singleMGUExists_fromCertifiedBinary code)


end TranscendentalSyntax.SourceStellar
