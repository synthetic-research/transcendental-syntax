# Hyperexecution §49.52: missing second-iteration clause and delayed negative-f reinsertion

**19 October 2026 | Source-fidelity study | Independent local Lean theorems, not a repaired theorem about full hyperexecution**

## 1. Primary-source findings

Boris Eng, *An exegesis of transcendental syntax*, revised 2026 thesis, §§49.50–49.53, PDF pages 246–247, publicly at https://hal.science/tel-04179276/file/main.pdf (the uploaded revised source was read directly).

§49.52 explicitly defines the base cases \(\operatorname{AEx}_{\Phi,C}^{0}(\Psi)=\Psi\) and \(\operatorname{AEx}_{\Phi,C}^{1}(\Psi)=\operatorname{AEx}_C(\Psi)\), but its recursive clause is printed **for \(n>1\)**:

\[
\operatorname{AEx}^{n+1}_{\Phi,C}(\Psi)=
\operatorname{AEx}_{C}(\Psi'_n\uplus\operatorname{AEx}^{n}_{\Phi,C}(\Psi)).
\]

Here \(\Psi'_n\) consists of original stars of \(\Phi\) *matchable with the stars of the current iteration's output*. **Taken literally, the base cases and the condition \(n>1\) leave the second iteration \(\operatorname{AEx}^{2}\) UNDEFINED**: the recursion would require \(n=1\). Yet §49.53 states \(\operatorname{AEx}^{\infty}_{C}(\Phi)=\operatorname{AEx}^{2}_{\Phi,C}(\Phi)=[a]+[a]\).

Reading \(n>1\) as \(n\ge1\) is a natural **hypothetical repair**, not a silently established source fact. Everything below concerning stage two is conditional on that proposed reading and on accepting the printed first-stage result as an input.

## 2. Exactly which source stars may be reinserted?

The thesis §49.53 reports
\[
\Phi=[-f(+g(X))]+[X,+f(X)]+[-g(X),+f(X),a],
\qquad
\Psi_1=[+g(X)]+[-g(+g(X)),a].
\]
Occurrences of variable \(X\) from distinct stars are independently scoped (§48.15).

Our new Lean file [HyperexecutionSelectionGate.lean](../TranscendentalSyntax/HyperexecutionSelectionGate.lean) tests matchability using the existing source-inspired opposite-normalized existential **Dual** predicate, with independently renamed star variables. It proves the following **complete original-template selection table**:

| Original source template | Matchable with reported \(\Psi_1\)? | Reason |
| --- | --- | --- |
| \(F=[-f(+g(Z))]\) | **No** | Neither stage-one star exposes a top-level positive f ray |
| \(V=[Y,+f(Y)]\) | **No** | The free Y is neutral and positive f has no negative f counterpart |
| \(G=[-g(Y),+f(Y),a]\) | **Yes** | Its negative g ray matches the newly exposed positive g ray |

Theorems: original_first_excluded, original_second_excluded, original_third_selected. The stronger first_reference_delayed_until_pos_f theorem establishes that F is **not** currently selected, but becomes matchable once a positive-f ray is exposed at a future stage.

No result here claims the paper's generalized coloured solution coincides with the selected source-inspired Dual predicate; the earlier §49.27/§49.50 polarity problem remains.

## 3. A correct second-stage diagram leaves positive f alive

Under the proposed correction \(n\ge1\), the next input must have exactly the currently eligible third source template reinserted:

\[
\Gamma_2=
[+g(X)]+[-g(+g(Y)),a]+[-g(Z),+f(Z),a].
\]

Our new [StageTwoResidual.lean](../TranscendentalSyntax/StageTwoResidual.lean) builds a genuine connected source-inspired **DiagramOver** this three-star \(\Gamma_2\), linking the first positive g ray to the third star's negative g ray. It proves:

- Dual edge eligibility, connectedness, ray-incidence injectivity, and both 2020- and 2022-style correctness.
- The entire source-published **fully erased** one-edge equation \(g(X_0)=g(Z_1)\), with **principal unifier** \(X_0\mapsto Z_1\) and universal solution factorization.
- **Exactly TWO unconsumed/free ports**, the third original star's positive f and neutral a: fPortFree, aPortFree, onlyFOrAFree.
- Their actualisation preserves **both** values, yielding the two-ray star
  \[
  \boxed{[+f(Z_1),a]}
  \]
  rather than a singleton a: actualisationRetainsPositiveF, actualisationRetainsA.

The optional additional theorem residual_positive_f_has_no_current_partner checks every top-level ray value in \(\Gamma_2\):
\(+g,-g(+g),-g,+f,a\).
None can match the surviving positive f ray under the source-inspired Dual relation. In particular, the required negative f template is **not present** until a later reference-star reinsertion stage.

This is a finite pairwise **no-further-current-edge** test, supporting saturation, but it is **not yet** a machine-checked theorem that this two-vertex graph belongs to the source's exact indexed family CSatDiags.

## 4. Source-fidelity consequence

The prose of §49.51 describes two routes to a: direct g interaction, and a separate route that produces **[+f(Y),a]** by reinserting original G, then completes the computation by linking the positive f ray to original F. Our formal selection table says F is **not matchable with the input \(\Psi_1\) at the stage when G is first reinserted**. Under the natural source recurrence reading, F can be selected only after the intermediate positive f has appeared.

Therefore a **third iteration** appears necessary to complete this second route, whereas §49.53 prints the terminal equality already at the second iteration.

Possible explanations include a misprinted iteration bound, a different unstated interpretation of the selection rule, or a genuine issue in the example. We have not proved which explanation is correct, and the literal printed recurrence itself does not define the second iterate.

**Do not claim a complete counterexample to §49.53 yet.** The correct residual diagram and its current-edge closure are Lean-checked, but exact source diagram saturation, all possible diagrams, quotient multiplicities, and the initial f-stage's polarity semantics must still be established to formally refute or repair its full AEx² assertion.

## 5. Precise next gate

First confirm the intended recurrence index using the source's earlier edition if possible, without assuming the result. Then prove membership of the new \(\Gamma_2\) residual diagram in **the paper's exact saturated correct diagram family**, transport its two-ray result into the next indexed constellation, and check whether the delayed negative-f source star appears in \(\Psi'_2\). Only then attempt a quantitative exact normal-form equality and original-Φ provenance preservation.

The existing two inequivalent a-output diagram classes over the earlier **comparison superset** remain valid lower-bound witnesses, but that comparison was not the literal source-selected current-stage input.
