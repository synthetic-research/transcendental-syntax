# Study 53 — Principal residual solutions: isolating the first-order MGU obligation

> **Dated note (19 October 2026):** cites declarations since renamed or removed; see the [blueprint](module-ownership-blueprint.md) for current names.
>
> **Removed in #264.** `DiagramOver.selectedPrincipal_full_of_one_edge`, which nothing used, no longer exists and has no successor. The note's other one-edge results are now `DiagramOver.contractEdge_principal_of_one_edge` and `DiagramOver.contractEdge_one_edge_actualisation` (`ContractionPrincipalSolution`).

19 October 2026 · follows merged PR #52 · continuation toward Eng–Seiller (2022), Lemma 2.24 · research issue #30.

## Precise problem

Studies 48–52 built the **actual** nondeleting 2022 `Φ+φ` residual and proved it correct, ray-injective, objective/prefix-only, and equipped with an exact **bijection between all old and new free ray occurrences**. Study 51 also proved a two-stage fully coloured value equation at genuine fused-endpoint source rays when a principal solution of the OLD-scoped equation remainder is supplied.

However, the new residual diagram is indexed by the contracted graph's **new vertex scopes**. Study 49 proved only `correct2022`—existence of one common solution of its equation family—not that every other solution factors through it. Moreover, an old-scoped principal remainder unifier cannot be silently treated as a principal unifier of the new problem: a relabelled source family and a substituted occurrence-expanded family can have different variable-supply and solution-space presentations.

Rather than introduce an assumed PRINCIPAL SOLUTION OF THE WHOLE NEW DIAGRAM (which would simply assert the missing result), Study 53 isolates a strictly simpler, classical first-order unification theorem: **each individually solvable scoped equation has a principal unifier**. The present repository does not yet prove that universal theorem. We make it an explicit hypothesis and then verify the full finite-family reduction from it.

## Checked Lean mathematics

### Single equation versus finite family

`ScopedEquation.SingleEquationMGUExists σ V` formalises the mathematical property:

For every `q : ScopedEquation σ V`, if some scoped substitution solves `q`, then a mathematical `ScopedEquation.PrincipalUnifier q` exists. The latter is defined by universal factorization through its substitution—not by selecting an arbitrary unifier.

`ScopedEquation.PrincipalFamilySolution.reindex` carries the full universal factorization proof for a finite indexed equation family along any explicit `IndexBijection` of equation *identities*. This preserves even duplicated equation values as separate indexed edges.

`ScopedEquation.PrincipalFamilySolution.exists_fin_of_singleMGU` proves by induction on `n`:

> Under `SingleEquationMGUExists σ V`, every jointly solvable family `P : Fin n → ScopedEquation σ V` has a principal family solution.

In the zero-equation case the identity substitution is principal for trivial reasons. In a successor case, a common original-family solver witnesses solvability of the first equation, so `SingleEquationMGUExists` produces its principal `u`. The previously checked `ScopedEquation.familySolvable_fusionRemainder_iff` ensures the substituted remainder is jointly solvable. Its Fin-index bijection `omitFinPosition` reduces `n+1` to `n` without losing edge multiplicities. The induction hypothesis yields a principal remainder solution. The previously checked `ScopedEquation.PrincipalFamilySolution.afterFusion` constructs and proves the factorization property of the composed full-family solution.

This proof does not assume an executable unification algorithm, is not an axiom of family principality, and does not use `sorry`.

### Actual residual diagram

`DiagramOver.principalProblemSolution_exists_of_singleMGU` specializes the finite-family theorem to any `correct2022` diagram, in that diagram's *own occurrence scope*, with an explicit singleton MGU existence assumption on that scope.

`DiagramOver.paper2022Residual_principal_of_singleMGU` combines this with Study 49's **actual residual diagram correctness**. Thus the **genuine nondeleting 2022 Φ+φ residual** admits a *principal whole-diagram solution* if single-equation MGUs exist in its NEW contracted variable scope. We do not assume a full residual MGU as input, and the proof applies regardless of selected self-loop, parallel edges, and repeated source templates.

### Unconditional terminal step

`DiagramOver.selectedPrincipal_full_of_one_edge`: when the original diagram has exactly ONE indexed edge, the already-supplied selected-edge principal unifier is the principal solution of the entire original diagram.

`DiagramOver.paper2022Residual_principal_of_one_edge`: the exact source residual has **zero** indexed edges, so its identity scoped substitution is a principal solution **unconditionally**, independent of any global singleton-MGU existence theorem. This covers the selected self-loop as well as ordinary fusion.

`DiagramOver.paper2022Residual_one_edge_actualisation` states the exact terminal residual actualisation under that principal solution at EVERY new free ray occurrence, paired with the old occurrence through Study 52's proved `IndexBijection`: it is simply the new free ray's actual, fully coloured scoped term, because no equations remain.

## Source fidelity and remaining gaps

**Proved unconditionally:** the finite-family *reduction theorem* (as an implication), the one-edge original principality from its supplied selected MGU, and unconditional principal existence/identity actualisation of the resulting zero-edge residual.

**Proved conditionally:** for any jointly solvable finite family and, specifically, for the genuine #48 residual, principal solution existence given SINGLE-equation MGU existence in the corresponding scoped first-order term language.

**Still unproved:** the standalone first-order `SingleEquationMGUExists` lemma, which requires a real unification/completeness proof (Robinson-style or equivalent) for this precise finite-arity, colour-erased term grammar and the chosen variable supply. It must not be asserted as an axiom merely because first-order unification is well known externally.

**Still unproved:** a canonical solution-space correspondence between the OLD-scoped principal equation remainder and the NEW-scoped residual diagram. Existence of principals on both sides alone does not establish that their actualisations are corresponding instances, equal, or alpha-equivalent across different occurrence variable scope types. The Study 51 source Nat code and Study 52 free occurrence bijection provide the value and index substrates, but not that remaining theorem. The paper's template-indexed `IdRays` output notation and the permissive non-ray-injective 2022 domain remain separate fidelity issues.

This study is deliberately not a proof of published Lemma 2.24 or Theorem 2.25. Its chief contribution is removing the circular *whole residual principal solution* assumption from the existence proof, and formally identifying the missing singleton unification theorem and cross-scope solution transport as independent gates.
