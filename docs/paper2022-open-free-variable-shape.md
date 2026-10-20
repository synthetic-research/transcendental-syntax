# Open free-ray variable form under genuine ES2022 Φ+φ fusion

## Why this is the next B0 experiment

Merged PR #76 provided a mathematically sharp joint external contextual test of **independent** versus **shared** open-variable output support. On the genuine connected objective two-edge repeated-template source diagram, the two original free ports have different scoped variables, and the final diagram after both actual contractions has zero edges. What remained unverified was the *shape* and *sharing identity* of the two actual terminal free-ray terms after the source reification performed at each fused vertex.

This increment isolates an independent possible failure: a selected principal MGU might transform an originally bare variable into a constructor-bearing term. That would invalidate a simple two-variable contextual comparison even if the ports themselves survive. This is not the same as the global noninjective scope-back obstruction in [A2 #68](https://github.com/synthetic-research/transcendental-syntax/pull/68).

## General principality lemma

`ScopedTerm.VariableForm` is true exactly on the constructor `.var v x`, and false on *all* applications, including nullary constructors and any nested signed/plain heads. `Term.VariableForm` provides the corresponding raw-source test. `ScopedTerm.VariableValued θ` means that θ maps **every** scoped variable pair `(v,x)` to a bare variable.

`ScopedTerm.variableForm_of_subst` proves that a constructor-bearing scoped term can never turn into a bare variable by substitution, for any ranked signature. `ScopedEquation.PrincipalUnifier.variableValued_of_solution` combines this with the universal factorization clause of **mathematical principality**:

> For an actual scoped equation q and principal unifier u, if there exists a solution θ of q whose every variable image is a variable, then u also maps **every variable** to a variable.

This holds for every occurrence-scope type and all source constructors. It depends on a **variable-only solution**, not merely on consistency of q; an equation equating X with a non-variable term may be solvable but has no variable-valued solution.

## Actual source fusion, not an equation-list abstraction

`variableForm_toSource_iff` and `variableForm_fromTerm_iff` show that injected Nat reification and re-scoping at a new graph vertex preserve exactly bare-variable form. Both proofs are constructor-sensitive and do not conflate constructors with variables.

`DiagramOver.paper2022VariableFree_forward` proves that for **every genuinely free original source occurrence** p in a correct2022, locally ray-injective, objective-prefix diagram, a selected MGU whose substitution is variable-valued preserves the variable form of that ray in the **real nondeleting Φ+φ residual**. The proof invokes the verified **exact** free-ray value at the `paper2022RealFreePortIso` forward port. It handles both alternatives separately: (a) the fused star stores `u.substitution` applied to the coloured old ray and reified using old occurrence codes; (b) an untouched star carries its original raw variable template re-scoped at its new graph vertex.

`ObjectiveTwoStep.variable_free_after_two_steps` composes this result through TWO actual successive source contractions, with each selected MGU typed in its own genuine diagram scope and each satisfying the explicit variable-valued premise.

### A flat same-head residual sufficient condition

The additional `ScopedEquation.variableValued_solution_sameHeadVariables` theorem constructs a uniform variable-valued solver for every flat same-head equation

```text
h(X₀, …, Xₙ₋₁) = h(Y₀, …, Yₙ₋₁)
```

where the argument variables may repeat and the source signature's head may have any finite arity. Mapping every variable to one chosen `(anchor,k)` solves the equation literally. `ScopedEquation.PrincipalUnifier.variableValued_sameHeadVariables` then proves every principal unifier of such an equation is variable-valued, from its universal factorization property. This provides a concrete, source-syntax-shaped path to discharging the SECOND-edge premise: verify that the *actual* retained residual equation has this flat common-head form. That verification has **not** been supplied here and is the next proof obligation.
## Concrete repeated-template two-edge source: first-step premise is DISCHARGED

`RepeatedSourceVariableShape.principal_global_variableValued` proves that the existing **genuine global principal solution** of `RepeatedOccurrenceFreeRays.δ` is variable-valued. It satisfies both connected graph edges, not merely an abstract toy equation.

`any_first_selected_MGU_variableValued` then applies universal principality: **every mathematical selected principal unifier for EITHER of the two original edges** is automatically variable-valued. There is no assumption about chosen MGU orientation.

`original_open_both` proves the two genuine free ports of the repeated leaf template are bare variables. `either_first_contraction_retains_open_variable_form` consequently proves that after **either possible FIRST genuine source contraction**, and for **every** chosen principal first-edge unifier, both provenance-matched free rays remain bare variables. The result includes one fused and one untouched original leaf occurrence, rather than silently treating them as identically scoped.

### A separate principal preservation law for output **independence**

`ScopedEquation.PrincipalUnifier.separates_of_solution` proves that if **any** genuine solution θ of a selected equation makes two terms a and b different, **every** principal MGU of that selected equation must keep their images distinct. Otherwise universal factorization would wrongly force θ(a)=θ(b). The theorem holds for arbitrary recursively coloured terms and scoped variable supply, not just variables.

`RepeatedSourceVariableShape.any_first_selected_MGU_keeps_old_open_outputs_distinct` applies the theorem to the connected two-edge fixture's already certified **global** principal solution (whose two actual open free rays yield different hub variables). Thus *every first-edge principal MGU* preserves their distinction in the original scope, independent of edge order and orientation.

This is stronger than the first-step **variable-form** fact, but it is carefully **not yet** a theorem that the two re-scoped middle diagram output terms are different: the source fusion constructs one fused vertex and one untouched vertex, and the old/new port-value bridge must be applied precisely before that inference. Nor does it prove independence after the final second-stage MGU.
## Precisely delimited second step

`both_actual_final_outputs_variableForm_if_second_solvable_by_variables` states the residual condition in the **actual intermediate** diagram's variable scope: if its retained edge admits one variable-valued solution, principality forces the second selected MGU to be variable-valued. The two real terminal free-ray values then necessarily remain bare variables.

That residual condition is deliberately **not** inferred from the original global equation solution without a checked old/new solution transport. The A2 lane has an independently checked one-way output-solution transport and a demonstrated obstruction to naively globally inverting its scope-back map. Its remaining reverse/output-support correspondence should not be silently assumed here.

Even if both terminal outputs are variables, this **does not prove they are distinct**. An arbitrary variable-valued substitution is allowed to identify two old variables. The exact variable-sharing classification across contraction orders remains the falsifiable next step, with a distinguishing external test already available from #76.

## Proof boundary and next step

This is a source-level **variable-shape** result in the objective-prefix, locally ray-injective portion of ES2022, not a proof of unrestricted Lemma 3.17 or Theorem 3.18. It neither claims α-equivalence of final residual stars nor their witness multiplicities. The project continues to distinguish actual occurrence-indexed outputs from the paper's source-template-indexed projection.

Next, prove or disprove that the surviving original edge's genuinely re-scoped equation admits a variable-only solution **for every first MGU** on this fixture. Then inspect whether the two final variable names remain distinct under both orders. The existing heterogeneous `ExternalPairRealisable` criterion gives the necessary and sufficient contextual discriminator for a same-variable pair versus a distinct-variable pair.

## References

- Eng–Seiller, [2022 paper](https://arxiv.org/abs/2207.08465), Defs 2.21–2.23, Lemma 3.17, Thm 3.18.
- Research Gate [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58) and [A2 #61](https://github.com/synthetic-research/transcendental-syntax/issues/61); [A2 source transport PR #68](https://github.com/synthetic-research/transcendental-syntax/pull/68).
- Previously merged checked source modules `Paper2022TwoStepOrder`, `RepeatedOccurrenceFreeRays`, `ExternalGroundJointObservation`, and `ExternalOpenPairObservations`.

No `FiniteModel` import, additional axioms, or `sorry`/`admit` are introduced. Build status must be confirmed from the final-head CI run before marking the branch ready.

## Additional source experiment: exact constructor skeleton and two-order contextual criterion

The latest declarations are pending a successful final-head Lean build, and therefore remain proof candidates rather than independently certified theorems.

**Variable skeleton.** `ScopedTerm.VariableSkeleton` retains the complete coloured, recursively nested constructor tree, replacing every scoped variable by one common `Unit`-scoped marker. `variableSkeleton_subst_of_variableValued` proves necessity: substitutions taking every variable to another bare variable preserve the skeleton. `subst_constant_eq_skeleton` proves sufficiency: map all variables to one chosen source-scope variable. Consequently `ScopedEquation.variableValued_solution_iff_skeleton` asserts the exact criterion (for a nonempty variable scope): an equation admits a variable-valued solution if and only if the full constructor skeletons of its two sides coincide. `PrincipalUnifier.variableValued_of_skeletonEq` then forces every principal selected MGU to be variable-valued.

**Actual source survivor.** `ObjectiveTwoStep.variable_free_of_survivor_skeleton` applies this to the actual intermediate residual's surviving indexed edge equation. If the first selected MGU is variable-valued and the second real source equation's skeletons are identical, every originally bare-variable free ray remains a bare variable after BOTH physical Φ+φ contractions. The equality of the concrete residual skeletons is still to be established.

**Two actual orders and arbitrary external targets.** `PrincipalProblemSolution.externalPair_all_of_variableForms_distinct` proves complete simultaneous heterogenous pair behaviour from bare-variable shape PLUS termwise distinctness of two genuine principal outputs. `TerminalOpenPairIndependent` names precisely the required final free-ray SUPPORT condition on the real two-edge repeated-source fixture. `terminal_external_pair_universal_of_independent` establishes arbitrary paired contextual realizability for any path satisfying this condition. `crossOrder_terminal_external_pair_iff_of_independent` compares two separate true physical contraction orders, conditional on this exact support condition at both endpoints.

**Strict nonclaim.** Neither the final residual skeleton identity nor distinctness of the final variables has been established. Thus the conditional two-order statement is not unconditional open-variable execution confluence. Equality of skeletons establishes only form, while independence needs a further nonidentification theorem under source re-scoping and second-step unification.

**CI diagnostic.** The earliest generic source module passed at commit `70626eb5` (run 39279160709). The earliest fixture-dependent run failed to infer `Decidable (v = 0 ∧ x = 0)` for the previously certified explicit global MGU, which is a proof elaboration issue rather than a mathematical counterexample. The branch has now added `classical` to that proof. Latest-head verification is still pending because GitHub runners are queued.

## Full coloured constructor-skeleton observation under actual source reduction

New source module: `TranscendentalSyntax/Paper2022VariableSkeletonObservation.lean` (experimental, final-head CI pending).

The exact variable-skeleton predicate also serves as an output *observation*: it forgets scoped variable names and sharing patterns but retains every fully coloured (including polarity-bearing) constructor and the complete recursive subtree shape. Unlike mere `VariableForm`, it tests arbitrary nested source free-ray values.

`ScopedTerm.variableSkeleton_fromTerm_scope_indep` proves that re-scoping the same raw source ray at two distinct vertices does not change this observation. `ScopedTerm.variableSkeleton_fromTerm_toSource` proves its invariance when reifying via the actual occurrence-code injection and then copying into another scope. Neither statement assumes an inverse between these vertex scope types.

`DiagramOver.paper2022VariableSkeleton_forward` uses the actual checked fused/untouched free-ray value disjunction for the nondeleting ES2022 Φ+φ source operation, together with the variable-valuedness of the selected principal MGU. It proposes exact equality of every original free port's coloured skeleton to the corresponding real residual source free port's skeleton.

`ObjectiveTwoStep.variableSkeleton_after_two_steps` composes that equality across the actual two physical source contractions and the occurrence-level free-port bijection. `ObjectiveTwoStep.variableSkeleton_crossOrder` then identifies the full coloured skeleton of every original free ray across two independent physical contraction orders, assuming variable-valuedness of all four selected MGUs. The terminal diagrams' internal vertex scopes need not coincide; both skeleton observations use external `Unit` scope.

**Proof boundary:** The theorem does not preserve variable-name equality or sharing, and is conditional on both selected stage MGUs being variable-valued. For the connected repeated-leaf source the FIRST-stage premise is covered by the separate fixture theorem; the actual surviving edge still needs an unconditional variable-valued solution proof for the SECOND stage, plus distinctness of the final outputs. This is not unrestricted ES2022 confluence.

The new module is imported in the source root for compilation and axiom checks. Until the final-head CI completes, its theorem bodies must be treated as Lean source proposals, not certified proofs.
