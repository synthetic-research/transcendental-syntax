# Study 54 — Scoped first-order unification: elementary MGUs and a complete nullary fragment

> **Dated note (19 October 2026):** cites declarations since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names. `ScopedEquation.principalGroundVar`, removed in #258, is `ScopedEquation.PrincipalUnifier.swap` of `ScopedEquation.principalVarGround`.

19 October 2026 · follows merged PR #53 · continuation toward Eng–Seiller (2022) Lemma 2.24 · issue #30.

> **Removed (#258).** `ScopedEquation.principalGroundVar`, named below, no longer exists: it was `ScopedEquation.PrincipalUnifier.swap` applied to `ScopedEquation.principalVarGround`, which remains in [`ScopedGroundUnification`](../TranscendentalSyntax/ScopedGroundUnification.lean).

## Research question and source constraints

Study 53 showed that a mathematical theorem `ScopedEquation.SingleEquationMGUExists σ V` implies existence of PRINCIPAL unifiers for all finite solvable indexed equation families by induction, and consequently a principal solution of #48's **actual** 2022 nondeleting `Φ+φ` residual, conditional on that theorem in the **new** contracted occurrence-variable scope.

Study 54 moves that singleton proof into the true Eng–Seiller 2022 scoped syntax rather than presupposing it. `ScopedTerm σ V` is defined by `UnderlyingEquations.lean`: a variable is a pair `(v : V, x : Nat)` and an application uses an arbitrary source `Head σ` with exactly `Fin head.arity` children. Signed colours can occur at any nesting depth. This is **not** the finite binary-address syntax `TranscendentalSyntax.Term Symbol` of the existing `FiniteModel/` unifier. Reusing that finite-model completeness theorem demands a verified encoding/decoding and a proof that MGUs remain valid (universal factorization) within the well-formed arbitrary-arity source grammar. We do not declare those representations equivalent without that bridge.

## Proofs on arbitrary scoped terms and arbitrary arities

`ScopedElementaryUnification.lean` provides genuinely elementary singleton principal unifiers:

- `ScopedTerm.Absent v x t` is a recursive, actual occurrence-sensitive **occurs-check predicate**, testing a scoped variable `(v,x)` through every `Fin head.arity` child.
- `ScopedTerm.single v x rhs` maps exactly that variable to `rhs` and leaves all other occurrence-variable pairs unchanged, without assuming an arbitrary scope type has decidable equality.
- `ScopedTerm.subst_single_of_absent` proves that an acyclic assignment does not rewrite its own right side.
- **`ScopedEquation.principalVarEquation`** proves the assignment is a **principal unifier** of `(v,x) = rhs` whenever `Absent v x rhs`. The proof includes satisfaction AND the defining universal factorization of EVERY competing solver `η` through the single assignment. It uses no algorithm or external MGU existence theorem. Signed heads are preserved.
- `ScopedEquation.principalReflexive` is the identity MGU of `t = t`; `ScopedEquation.PrincipalUnifier.swap` preserves principality across orientation; `principalVarEquationRight` and `principalTwoVariables` settle arbitrary scoped-variable equations, including two different vertex scopes.
- `ScopedEquation.satisfied_sameHead_iff` proves for an arbitrary source head that solving two same-head applications is exactly solving EVERY corresponding argument equation (with all finite argument positions retained).
- `ScopedEquation.unsolvable_distinct_heads` proves distinct outer function/polarity heads cannot unify by substituting variable leaves. This applies to mixed plain/coloured, opposing-colour, and differing function-symbol heads.

`ScopedGroundUnification.lean` covers recursively nested expressions under **unrestricted arities**:

- `ScopedTerm.Ground` means *no scoped variable occurs at any depth*.
- `ScopedTerm.subst_ground`: all substitutions leave ground terms unchanged; `ground_absent`: groundness entails every variable's absence.
- **`ScopedEquation.principalGroundGround`**: any solvable pair of ground terms must already be syntactically equal and thus has the identity principal unifier. The explicit solvability witness is only used to derive equality; no arbitrary witness is mistaken for an MGU.
- `principalVarGround` and `principalGroundVar`: arbitrary recursively nested ground terms (including signed nested colours) support a principal singleton variable assignment.

## First complete singleton-MGU existence theorem on the TRUE scoped syntax

`NullaryPrincipalUnification.lean` defines `Signature.Nullary σ := ∀ f, σ.arity f = 0`. It places **no additional restrictions** on plain or coloured heads, source variable scopes, or source graph shape. For such signatures, every application is a ground nullary symbol and a scoped term is a scoped variable or a nullary constructor.

- **`ScopedEquation.singleMGUExists_of_nullary`** proves the ENTIRE `ScopedEquation.SingleEquationMGUExists σ V` proposition without any extra premise beyond `σ.Nullary`. It handles all constructor cases: variables/variables, variables/ground, ground/variables and ground/ground; if a ground/ground equation is solvable the two heads must be identical. Principal factorization is carried by the earlier checked elementary proofs.
- **`DiagramOver.principalProblemSolution_exists_nullary`** applies Study 53 to any `correct2022` diagram: its complete finite indexed equation family has a principal solver IN ITS OWN occurrence scope, not merely a common solution.
- **`DiagramOver.paper2022Residual_principal_nullary`** applies the completed singleton theorem specifically to #48's *actual* nondeleting 2022 `Φ+φ` residual and #49's correctness. It removes Study 53's **unproven MGU existence assumption** in this nontrivial but nullary-signature subtheory. It still takes the original objective-fragment hypotheses (`DiagramRayInjective`, `ObjectivePrefixOnly`, `correct2022`) and a selected principal edge unifier. The original diagram may have arbitrarily many indexed edges, loops, parallel surviving edges and repeated source templates.

All stated results are mathematical propositions in Lean, with explicit principal-unifier certificates. None installs a unification axiom or returns an unvalidated heuristic solution.

## Remaining unproved generality and next technical work

1. **Full `SingleEquationMGUExists σ V` for arbitrary function-symbol arities** remains open. Same-head decomposition is proved, but to turn that into an algorithmically or recursively constructed principal unifier one must solve the entire finite argument-equation family, handle variable elimination without cycles (occurs-check *refutation*, not just sufficient absence), and prove termination / universal factorization. Invoking Study 53 to prove this from itself would be circular.
2. `FiniteModel/RecursiveUnification.lean` already implements proof-carrying total unification for a DIFFERENT binary `Term Symbol` (`var`, `atom`, `pair`). Bridging it to arbitrary-arity, nested-colour, occurrence-scoped terms would require an injective algebra encoding for heads and argument lists; correct decoding of instantiated terms and an MGU that respects the encoded grammar, not merely equation satisfiability in a larger untyped binary algebra; an injective scope-to-Nat variable allocation (the existing `ScopeCode.forFin` is promising); and transport of **universal factorization** in both directions. This is a plausible research direction, not an established equivalence.
3. General output preservation remains a **separate** issue: even after full singleton MGU existence, the OLD scoped equation remainder and NEW residual diagram equations are different systems. Their principal solutions' representations and actualised values must be compared across the proven Study 52 free occurrence bijection and the paper's genuine 2022 output quotient. None of the present singleton results silently fills that gap.
4. The permissive 2022 shared-port diagrams, the older 2020 nonempty-free-ray correctness convention, the thesis's later source deletion policy, and template-indexed `IdRays` ambiguity are unchanged.

## Research conclusion

Study 54 **does not prove the unrestricted singleton MGU theorem**. It DOES prove the complete first-order variable-elimination and ground rules in the actual scoped source grammar, the decomposition/clash constraints for arbitrary source heads, and—for the first time in this calculus—an unconditional full single-equation MGU existence theorem for **nullary signatures**, propagated into genuine diagram-level and literal 2022 residual **principal** solutions.

The next step should attack the general occurs-check completeness and faithful transfer of the existing binary recursive solver, rather than introduce an unproved whole-diagram principality assumption or weaken the actual source grammar.
