# Study 57 — Universal principality reflection needs no well-formed factor substitutions

19 October 2026 · follows merged Study 56 PR #56 · arbitrary-arity Eng–Seiller source syntax · issue #30.

## Research question

Studies 55–56 established a certified total **binary** first-order unifier; arity-tagged, injective compilation of genuine occurrence-scoped source terms `ScopedTerm σ V`; bidirectional equation-family solvability under a source grammar range predicate; and conditional exact decoding of binary substitution images. Two gates remained: (1) output-shape preservation of the solver's chosen binary MGU, and (2) whether binary universal factorization can be transported to a single source postsubstitution. Study 57 proves the latter gate **without** requiring that the arbitrary binary factor substitutions themselves be globally well formed.

The target semantics is the actual `ScopedEquation.PrincipalUnifier` structure: a scope-indexed substitution that solves a genuine source equation and through which every other SOURCE solution factors, via ONE common scope-indexed postsubstitution. A binary `FiniteUnification.Principal` certificate alone does not establish that structure.

The primary source theory remains free of all `FiniteModel` dependencies. The only cross-model proofs reside in the designated, independently CI-compiled `TranscendentalSyntax/BinaryUnifierCorrespondence.lean`.

## New construction: repair only the relevant factor variables

Define `ScopedTerm.repairBinarySubstitution code ν` for **any** binary substitution `ν`. When `ν (code.encode v x)` is a source-representable binary term, decode it using Study 56's proved partial inverse; otherwise return the identity scoped variable `ScopedTerm.var v x`. This is a total mathematical SOURCE substitution. It uses classical decidability of a proposition, not an assumed unification algorithm, and never pretends a naked sentinel or malformed binary pair spine is source syntax.

- **`ScopedTerm.encode_repairBinary_on`**: on the actually representable images, recompiling the repaired source image returns precisely the binary substitution value. No claim is made at malformed images.
- **`ScopedTerm.reflect_binarySubst_of_encodedResult`**: for ANY binary `ν`, if `Term.subst ν (encodeBinary code t) = encodeBinary code u` for genuine source terms `t,u`, then
  `ScopedTerm.subst (repairBinarySubstitution code ν) t = u`.
  This is a theorem on arbitrary dependent source arities, signed heads and occurrence-variable names. Proof by induction on `t`: the variable case proves the image is representable from the output equation itself, and therefore the repair agrees. The application case uses outer constructor/tag injectivity and exact binary encoded argument-list injectivity to recover ALL matching child equalities, then recurses. Malformed binary values **not accessed in the input source term** are harmless. The result is a contextual reflection of substitution, not a claim that arbitrary binary substitutions are well formed.

## New main theorem: genuine source-level principality

**`ScopedEquation.principalOfRepresentableBinary`** takes:

1. an actual source equation `q : ScopedEquation σ V`, with arbitrary head arities and occurrence scopes;
2. a proved binary `FiniteUnification.Principal [(encodeBinary q.lhs, encodeBinary q.rhs)] μ`, meaning `μ` is sound and universally factorizing in the larger binary algebra; and
3. **only** a shape condition on the SELECTED binary principal substitution: for every scoped variable `(v,x)`, `μ (code.encode v x)` is source-representable.

It constructs an actual `ScopedEquation.PrincipalUnifier q` (Type-valued proof-bearing data). Soundness uses Study 56's source-satisfaction reflection. For EVERY competing source solution `η`, binary principality of `μ` produces a binary postsubstitution `ν`. By the Study 55 substitution correspondence, the equality `Term.subst ν (μ (code v x)) = encodeBinary (η v x)` applies to EVERY scoped variable. The selected `μ` is source-representable, so each `μ (code v x)` equals `encodeBinary (θ v x)` for its decoded source substitution `θ`. The **new contextual reflection** theorem shows that the global **source** postsubstitution `repairBinarySubstitution code ν` satisfies `η v x = ScopedTerm.subst (repairBinarySubstitution code ν) (θ v x)` for EVERY scoped variable. No extra global grammar condition on `ν` is assumed or needed.

This removes the SECOND transfer gate entirely. It does **not** turn an arbitrary malformed binary principal substitution into a source one.

## One remaining precise solver-output obligation

**`ScopedEquation.CertifiedBinaryMGURespectsSourceGrammar code`** is the algorithm-specific assertion: for every source-solvable equation, the actual proof-carrying call to `TotalExecutableUnifier.solve` returns its **`solved μ`** branch with ALL source-encoded variable images source-representable (and never returns `impossible`).

**`ScopedEquation.singleMGUExists_of_binarySolverGrammar`** proves that this one property suffices to establish the full unrestricted `ScopedEquation.SingleEquationMGUExists σ V`. The proof directly case-splits on the actual certified algorithm's result. In the solved case it obtains a principal binary unifier from the existing `FiniteUnification.Derivation.principal` certificate and transports it using the NEW `principalOfRepresentableBinary`. In the impossible case it derives the expected contradiction with the input source solution from the shape property. Thus no separate source-level factorization invariant remains.

The **algorithm-specific grammar-preservation property is still an UNPROVED mathematical hypothesis** in Study 57. It must be established by a source-grammar invariant on the solver's actual recursion/derivations, or via a separate normalization/proof about the canonical output. The Study 56 counterexample (an arbitrary binary unifier of a reflexive one-vertex source equation mapping variables to a naked list sentinel) means we cannot substitute arbitrary binary satisfiability for this theorem.

## Interpretation

This study shrinks a two-gate adequacy problem to one strictly algorithmic output-shape proof. It also justifies **selective reuse** of `FiniteModel`: the certified binary unifier can serve as an algorithmic kernel once the range-preservation theorem is proved, without treating old FiniteModel stellar diagram semantics as source-faithful.

Once the unrestricted singleton-MGU existence theorem is established, Study 53 constructs principals for arbitrary finite, solvable indexed source equation families and for actual nondeleting 2022 `Φ+φ` residuals under their already stated structural conditions. This will still **NOT** resolve the independent cross-scope old-selected-edge remainder vs new residual diagram actualised-coloured-value equality, source-output `IdRays` with repeated templates, or general shared-port semantic interpretation.
