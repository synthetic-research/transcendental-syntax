# Study 56 — Faithful source-term decoding and the exact grammar gate

19 October 2026 · follows merged Study 55 (#55) · extends the bridge, now `TranscendentalSyntax/BinaryUnifierDecoding.lean` · issue #30.

## Research question

Study 55 established a source-to-binary encoding preserving arbitrary arities, nested signed colours, genuine occurrence-scoped variables, substitution, source-to-binary solvability, and universal factorization through a certified **binary** most-general unifier. But the binary algebra is more expressive syntactically than the paper-faithful `ScopedTerm σ V` language. Study 56 asks precisely how much can be reflected **back** without assuming solver-output well-formedness.

The bridge lives exclusively in the `TranscendentalSyntax/BinaryUnifier*.lean` modules, which the existing import-boundary policy explicitly permits to import both the primary source theory and the legacy `FiniteModel`. The root primary theory does not import this bridge. The special bridge build, lint and axiom audit added in Study 55 continue checking its contents.

## Injectivity and a genuine partial inverse

The encoded source syntax has a tagged, right-associated binary list for the exactly `head.arity` children of every application; list termination is a binary atom with tag `none`, different from every actual source `some head`.

- `ScopedTerm.encodeBinaryArgs_injective`: a binary list spine uniquely determines the original ordered list; its nil terminator is not a cons pair, and cons pairs reveal their exact head and tail.
- **`ScopedTerm.encodeBinary_injective`**: the complete source encoder is mathematically injective. It distinguishes scoped variables via `ScopeCode.injective`; a variable encodes as a binary variable, an application as a binary pair; binary atom tags preserve `Head σ` including colour and polarity; the list constructor injectivity recovers all children at arbitrary dependent arity; recursion recovers their original scoped expressions. This holds for **any** injective occurrence code, not only `Fin n`.
- `ScopedTerm.BinaryRepresentable code b`: the mathematically precise **source-grammar predicate** on binary terms, `∃ t, encodeBinary code t = b`.
- `ScopedTerm.decodeBinary`: a noncomputable inverse **only for terms accompanied by a proof of representability**. Its `encode_decodeBinary` and `decode_encodeBinary` equalities establish that the source representation is unique. This is not a procedure to accept arbitrary malformed binary syntax.
- `ScopedTerm.not_representable_terminator`: **a concrete nonimage binary constructor**, the naked list-terminator atom, is not a well-formed source expression in any signature or variable scope. Thus the range predicate is substantive, not a vacuous type synonym.
- **`ScopedEquation.binarySolution_not_necessarily_representable`**: a one-vertex source-reflexive equation has an explicitly constructed *binary* unifier that sends every variable to the naked list terminator; the Lean proof shows this chosen unifier fails the range predicate. Consequently, binary satisfaction by an arbitrary substitution cannot justify decoding *that substitution*. This does not refute the possibility of a different grammar-preserving binary unifier or of the canonical algorithm selecting one.

## The actual finite diagram occurrence-variable namespace

- **`ScopeCode.forFin_surjective`**: for **any** `n > 0`, all binary `Nat` variable IDs are represented by some source pair `(v : Fin n, x : Nat)`. The existing encoder `n*x + v.val` is injective, and the Study 56 theorem proves surjectivity by choosing `v = z % n`, `x = z / n` and the division algorithm. The finite occurrence scope is therefore bijective to the binary variable universe when nonempty. This removes a possible *foreign variable ID* problem from actual positive-vertex diagrams.
- `ScopeCode.forFin_zero_no_variable`: the zero-vertex scope has **no** scoped variables; the positive-vertex argument cannot silently be applied there.

Despite surjectivity of variable IDs, `BinarySyntax` still admits structurally malformed terms such as a naked list terminator, a head atom at a term root, or an arity-inconsistent list spine. Surjectivity is NOT a source-term grammar closure theorem.

## Substitution and solution reflection

- **`ScopedTerm.binarySubst_of_encodedImages`**: for any arbitrary binary substitution `μ`, if its values on source-coded variable IDs agree with a source substitution `θ` after encoding, then substitution by `μ` on EVERY complete encoded source term is exactly the encoding of substitution by `θ`. No restriction is imposed on unrelated binary variable IDs; the proof operates on the true arbitrary-arity application grammar.
- **`ScopedEquation.binarySolves_reflectRepresentable`**: if `μ` solves the compiled binary equation and every image of a source-coded variable is **representable**, decode `μ` pointwise to `θ`. The substitution lemma and encoding injectivity then prove that `θ` solves the **original** scoped equation.
- **`ScopedEquation.sourceSolvable_iff_representableBinarySolvable`**: *the original scoped equation is soluble if and only if there is a binary unifier whose source-variable images satisfy the source grammar predicate*. The forward direction is the compiler from Study 55; the backward direction is the new decoder/satisfaction reflection.
- **`ScopedEquation.familySolvable_iff_representableBinary`**: the above iff extends to **any indexed equation family**, with one global binary substitution, ALL indexed equations solved, and one common pointwise range invariant. This preserves exact equation identities and multiplicities, as required by the paper's occurrence-indexed graphs.

These are equivalence and reflection results, stronger than Study 55's one-way simulation. In particular, the finite-model unifier is potentially an algorithmic implementation of the true equation calculus, *conditional on* its chosen outputs preserving the binary source grammar.

## Remaining MGU theorem

Study 56 does **not** derive the unrestricted source `SingleEquationMGUExists σ V` by pretending that arbitrary binary terms are valid scoped terms. Two substantive obligations remain:

1. Prove that the **selected successful output** of `TotalExecutableUnifier.solve`, given source-encoded input, sends every source-coded variable to a source-representable binary term. An arbitrary binary unifier need not satisfy this; the certified algorithm's structural elimination strategy should be examined for a grammar-preservation invariant.
2. Lift **principal factorization itself**, not merely source-equation satisfaction: for every competing source `η`, binary principality yields a binary postsubstitution `ν`. We must establish that its action on source-term variables occurring in the chosen MGU can be represented by a **single source substitution**, so `η = θ;ρ` holds in the true source syntax. A blanket statement that all arbitrary binary `ν` are well formed would be false and unnecessarily strong.

The two gates apply even with a bijection of variable ID supplies. If they are discharged, Study 53 gives principal unifiers for arbitrary jointly solvable source diagrams and the actual nondeleting 2022 fusion residual, thereby eliminating the general single-equation existence assumption. The OLD-vs-NEW scoped solution correspondence of coloured output values, real free ports, repeated source templates and printed `IdRays` then remains **separate**.

## Consequence for Synthetic and for the finite-model decision

The actual investigation is now yielding selective reusable mathematics: a certified first-order algorithm plus a faithful binary encoding with a sound partial inverse. This supports keeping the finite solver as a *candidate algorithmic kernel*, while not elevating the old fixed-port stellar-resolution semantics to a source-faithful foundation. The source model remains authoritative; `FiniteModel` stays on the other side of an independently compiled correspondence boundary.
