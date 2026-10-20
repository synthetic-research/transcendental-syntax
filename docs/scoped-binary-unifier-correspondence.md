# Study 55 — Certified binary-unifier bridge for source-scoped terms

19 October 2026 · follows merged Study 54 PR #54 · Eng–Seiller (2022) Definition 2.21, Lemma 2.24 · issue #30.

## Why this study changes the implementation route

Study 53 proved a complete finite-family principal-unifier construction, conditional on single-equation principal-unifier existence in the **true occurrence-scoped syntax**. Study 54 verified the occurs-safe variable-elimination rule and the complete nullary-signature case, but the arbitrary-arity singleton MGU theorem remains open.

There is already a proof-carrying, total binary first-order unifier in `TranscendentalSyntax/FiniteModel/TotalExecutableUnifier.lean`, with a certified recursive procedure and mathematically principal certificates (`FiniteUnification.Derivation.principal`). But its grammar `Term Symbol := var Nat | atom Symbol | pair Term Term` differs from the paper-faithful `SourceStellar.ScopedTerm σ V := var (V,Nat) | app (Head σ) (Fin head.arity → term)`.

**A crucial architectural finding:** `.github/scripts/check_import_boundary.py` forbids importing any `FiniteModel.*` module into either the primary source-theory modules or `TranscendentalSyntax.lean`. It deliberately allows a **single** two-way bridge, `TranscendentalSyntax/BinaryUnifierCorrespondence.lean`, excluded from the primary import tree. Early experiments violated this rule, so they were discarded: Study 55 puts ALL cross-theory definitions and proofs inside the permitted bridge and explicitly builds that module in the GitHub Lean CI workflow. The main source theory remains formally independent.

**A second actual CI finding:** building the previously excluded `FiniteModel` dependencies revealed an uncompiled Lean elaboration failure in `FiniteModel/FiniteUnification.lean` in `solves_transform_iff`. The two directions' substituted equations were mathematically identical but the old `simpa` no longer closed the intended goals. The new patch uses explicit `Term.subst_comp` rewriting and proof checking. This is a source-faithful legacy proof repair, not a new axiom.

## Binary source encoding

In the one-way-permitted bridge, now `BinaryUnifierEncoding` (stages 1–3) and `BinaryUnifierCorrespondence` (the results):

`ScopedTerm.BinarySyntax σ := TranscendentalSyntax.Term (Option (Head σ))`. Crucially, `Option` separates a genuine source head (`some head`) from the argument-list terminator (`none`).

`ScopedTerm.encodeBinary code` maps source terms by:
- variable `(v,x)` → binary variable `code.encode v x`; the supplied `ScopeCode` is injective, and `ScopeCode.forFin` makes this available for any actual finite diagram occurrence scope;
- application `head(args)` → binary pair `(atom (some head), encodedArgs)`;
- encoded argument list → right-associated binary pair spine terminated by `atom none`.

This retains the full `Head σ`, including signed colour polarity, ordered arbitrary-arity argument positions, nested applications, distinct same-value occurrence scopes, and source symbol identities. Lists need not be bounded in advance; they have exactly the original `Fin head.arity` length by construction.

`ScopedTerm.encodeBinarySubstitution code θ` maps variables in the encoding's image to `encodeBinary code (θ v x)`, and leaves binary variables outside the scope-code image alone. It uses a classical witness of the injective encoding; the use of classical choice does not assert any MGU or invent a source scope.

## Checked algebraic properties

- `ScopedTerm.binarySubst_encodeArgs`: arbitrary binary substitutions commute with right-associated encoded argument lists.
- `ScopedTerm.encodeBinarySubstitution_on`: at every represented source variable, the induced binary substitution computes the exact compiled source variable image. Injectivity of `ScopeCode` prevents collisions.
- **`ScopedTerm.encodeBinary_subst`**: for ANY source substitution `θ` and ANY scoped source term `t`, binary compilation and substitution commute strictly. This is the key homomorphism prerequisite for unification transfer, not a mere test of a few terms.
- `ScopedEquation.binaryEncoding_solved`: every genuine source solution induces a genuine binary solution of the compiled equation.
- `ScopedEquation.binarySolver_noFalseRefutation`: the certified total binary solver cannot return its proof-bearing `impossible` case for a source-solvable equation. This uses the finite-model refutation theorem and the above source-to-binary satisfaction translation, not a heuristic branch check.
- **`ScopedEquation.binaryPrincipal_of_sourceSolvable`**: for every source-solvable equation, the certified binary solver returns a binary **principal** solution to the compiled equation with universal factorization over ALL binary substitutions.
- **`ScopedEquation.binaryPrincipal_factors_all_scoped`**: all competing SOURCE unifiers factor through the ONE compiled binary principal unifier after encoding, with a common binary factor substitution for all occurrence variables.

These last two theorems are intentionally binary-valued statements. They do NOT claim the binary principal substitution can already be interpreted as a scoped principal solution.

## Why this is not full `SingleEquationMGUExists`

The unproved step is **grammar and factorization reflection** from certified binary substitutions back to the arbitrary-arity source syntax. Simply knowing that the original equation is source-solvable and its compilation is binary-solvable is not enough.

A general binary unifier can map a variable to malformed binary syntax: bare list cons cells, a head tag used as a term, prematurely terminated argument spines, or extra argument positions. A source-originating solution is guaranteed to respect the encoding; the *solver-selected principal solution* and *binary postsubstitutions witnessing factorization* require a proof of compatibility with the source grammar or a canonical repaired/decoded MGU with preserved universality.

Appropriate future lemmas must show (at minimum):
1. binary encoder injectivity and exact arity-aware decoding of legitimate binary images;
2. source-grammar closure of the solver's selected binary MGU images at all encoded source variables (possibly using the verified recursive derivation invariants);
3. that any binary factorization between properly encoded source solutions can be replaced by a **single SOURCE scoped factorizing substitution**;
4. source `ScopedEquation.PrincipalUnifier` satisfaction and its universal factorization, derived without assuming the conclusion.

One may also develop a custom source-form preserving certified Robinson solver directly; whichever route produces the full theorem, the existing `FinitePrincipalMGUExistence` result then yields unconditional global principality for the actual 2022 `Φ+φ` source residual.

## Separation from the actualisation lemma

Proving arbitrary-arity source singleton MGUs would close the **existence** gap from Study 53, but would not yet equate the OLD scoped selected-edge equation remainder's principal solution to the NEW contracted source diagram's principal solution. Their scoped variable supplies and source-instance conventions differ. That solution-space/fully-coloured free-value transport still needs a separate theorem using Studies 51–52, including a faithful interpretation of the 2022 paper's `IdRays` notation in the presence of repeated template occurrences.

No proof of the unrestricted 2022 Lemma 2.24 or Theorem 2.25, the permissive shared-port domain, nor the later 2026 global-deleting interpretation is claimed.
