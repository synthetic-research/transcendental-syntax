# Study 15 — Associative symbolic composition with deferred unification on source-qualified stellar forests

**20 October 2026 · Independent mathematical theorem and finite experiment.** Follow-up to [Study 14, PR #117](https://github.com/synthetic-research/transcendental-syntax/pull/117).

**The central result:** The variable-bearing, 3-star obstruction from Study 14 can be addressed **without pretending eager stellar normalization is associative**: preserve *source-scoped raw boundary ray terms*, a *labelled family of all internal edge equations*, and an *immutable inventory of original polarized ports including consumed ones*. Under a **new, explicit source-level forest/unique-partner guard**, symbolic component composition is associative and final observation equals the **direct original Eng–Seiller 2020 execution** on that guarded fragment. A conflict/ill-typed element totalizes the operation. These restrictions are **ours**, not a previously published theorem.

**Primary source pinned:** Boris Eng and Thomas Seiller, [_Stellar Resolution: Multiplicatives_](https://arxiv.org/pdf/2007.16077v1) (2020), Definitions **2–5, 8, 10–13, 15–19, 22–29**, original PDF pp. 3–6, checked directly. A diagram is finite/connected/**ray-injective** (Def. 18), all occurrences rename variables apart (Def. 22), *saturation is maximality of diagrams* (Def. 23), *correctness is joint unifiability plus a nonempty free-ray set* (Def. 25), and execution actualises all correct saturated diagrams (Def. 27). **Do not substitute** ES2022's *simple ray-link graph*, its correct-closed-diagram convention, thesis §49's template-replacement formula or any subjective-ray semantics.

**Evidence/provenance:** Independent elementary proofs below, independent **Python stdlib** source-graph versus symbolic-component evaluator, locally run. The script is a finite calibration, **not Lean**, not a general stellar solver and not a line-by-line reconstruction of the paper's full mathematical proofs. [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58) is the sole A/B0/B1/C/D decision-gate tracker; [#99](https://github.com/synthetic-research/transcendental-syntax/issues/99) is primary-literature/study record; #30 handles source-fidelity discrepancies; #17 reserves verified theorem-to-Lean provenance.

## 1. A precise first-order source fragment

Work over a first-order signature with ordinary constructor terms and named variables, **scoped per original indexed source star** (not per new intermediate component). Fix the set of active prefix colours. Define \(\mathcal F\) as finite indexed constellations of **nonempty** stars with at most **two selected polarized rays per source star** and any finite family of unpolarized rays. Repeated variables *inside one star* are permitted: e.g. \([-a(X),+b(X)]\) is not collapsed into two independently scoped variables. Source labels are stable, unique in an input; each source ray has a stable labelled port position.

For each original source pair of *distinct port occurrences* \(p,q\) of opposite polarity and same selected colour, put an edge \(p\leftrightarrow q\) precisely when the two **original first-order terms**, renamed apart by source-star scope, are *individually* unifiable. Write \(G(\Phi)\) for the **entire source-template potential-interaction multigraph**, including possible self-loops, parallel edges and multiple partner choices. In particular **do not pre-apply constraints from other edges** to decide whether this potential edge exists.

**New typed validity guard \(\mathsf{ForestUnique}(\Phi)\):**

1. **Each original polarized ray port has at most one possible partner** in \(G(\Phi)\).
2. The **source-template multigraph is a forest** (loops and parallel-edge 2-cycles count as cycles).
3. Source identifiers are unique; every source star has \(\le2\) polarized ports, hence each source-template vertex also has degree \(\le2\).

This is stronger than the paper's general syntax and stronger than merely requiring every edge equation to be solvable. **It does not require that all equations of a whole connected source component can be solved simultaneously**: that is deliberately postponed to final observation. Thus the guard accepts the Study-14 contradictory path.

**Lemma 1 (diagram classification):** In this fragment, any connected 2020 ray-injective diagram projects to a locally injective walk in a finite source forest. If a diagram repeated a source vertex, a path between the repeated occurrences would yield a nonbacktracking closed walk in a tree, impossible. Therefore its underlying source image is a *subpath* of one source component, and it can use each source-template index at most once. Any proper subpath is structurally extendible by the adjacent original source edge, even if the extended equation family is inconsistent. Thus the **only saturated connected diagrams**, modulo index-preserving graph isomorphism, are **entire original source path components**.

**Corollary 2 (direct source observation):** For every source path component \(K\), collect **all** edge equations \(P_K\) and all free original ray occurrences \(F_K\). If \(P_K\) has no unifier, contribute **no** output. If it has an MGU but \(F_K=\varnothing\), contribute **no** output (2020 closed-diagram correctness clause). Otherwise contribute exactly the residual star \(\theta_K(F_K)\), keeping one output occurrence **per eligible source component** even when residual values coincide. The full execution is the indexed multiset of these outputs.

This is the **source-calibrated observation map** \(O(\Phi)=\operatorname{Ex}_{2020}(\Phi)\) within this guarded fragment. Occurrence identifiers and \(\alpha\)-equivalence are **fixed by convention**; no unrestricted multiplicity theorem is claimed for the full paper.

## 2. An interface that defers substitutions, not connections

A **symbolic connected component** is the record

\[
\mathcal C=(U,B,\Gamma,\mathsf{owners}),
\]

where:

- \(U\) is a multiset of **unpolarized ray terms** with their original variable scopes;
- \(B\) is the multiset of **unconsumed coloured boundary ports**, each retaining original port identity, sign, colour and **raw, unsubstituted** first-order term;
- \(\Gamma\) is the **edge-identified family of equations** already introduced by selected internal links, preserving endpoint port references;
- \(\mathsf{owners}\) records the original source-star identifiers represented in this connected component.

A symbolic interface \(I(\Phi)\) is an **indexed multiset of such components** together with the **entire historical inventory \(H(\Phi)\) of original polarized ports and their raw terms**, including ports already consumed by internal component links.

**Why all four pieces matter:**

- Using only the *eagerly actualised* residual loses cross-port constraints (Study 14).
- Using only the pending \(\Gamma\), with **no boundary ray terms**, cannot decide which new source edges are even eligible.
- Using only current boundary ports, with **no historical original-port inventory**, can falsely admit a context competing with a port consumed earlier. For example, after pairing \([u,+a(X)]\) with \([-a(0),v]\), a new \([-a(1),w]\) must be rejected by the source guard: the **original** \(+a(X)\) is individually matchable with both negative ports.
- A failed \(\Gamma\) must **not** be erased early. Its connected source component may be extended structurally by another permitted source edge; original saturation is not "maximal among correct diagrams."

This interface is **not** the normal-form-only interface of Study 13. It is a genuinely **symbolic proof/execution state** whose observation is postponed.

## 3. A partial source-faithful product and a total associative extension

Let \(x=I(\Phi)\), \(y=I(\Psi)\) be generated valid states. First combine their full historical original-port inventories and source owner IDs. **Reject composition** if any source ID overlaps, any original port acquires two potential partners, or the resulting original source interaction graph contains a cycle. This guard is computed using **original terms**, never the current substituted residuals.

On legal composition, discover **all possible new edges between free boundary ports of different existing components** (using the original one-edge first-order matchability test). Each is unique by the guard. Merge all newly connected components, delete the paired boundary-port positions from \(B\), and **append the labelled equation to \(\Gamma\) without solving it**. Union \(U\), owner IDs and historical original-port inventories. Canonicalize by unordered component identity and edge port-key order. Call this partial operation \(x\star y\).

**Lemma 3 (compositional preservation of the full source diagram):** Let \(\Phi,\Psi\) be valid sources whose union is also valid. The original potential-edge graph of \(\Phi\uplus\Psi\) decomposes into (i) the edges already stored in the component equations of \(I(\Phi),I(\Psi)\), plus (ii) precisely the new cross-component edges discovered through \(B\). A consumed original port cannot acquire a *new* partner without violating the original-port uniqueness guard, so no eligible cross-boundary edge is hidden. Forest contraction cannot create new source edges, and adding a new edge between two ports of the **same** already-connected component would produce a cycle and be rejected. Thus

\[
I(\Phi)\star I(\Psi)=I(\Phi\uplus\Psi)
\]

as symbolic component structures with the chosen source IDs, variable scopes, equation/port labels and multiset convention. The equality is **symbolic**, not an equality of eagerly substituted intermediate stellar normal forms.

**Theorem 4 (associativity):** The validity guard is **hereditary** under taking source subcollections and **monotone under adding source stars**: an overlap, a port with two partners or a cycle cannot be made valid by adding another source star. When a total source triple is valid, both parenthesizations of symbolic composition accumulate **the same forest edges, same equation family, same boundary multiset and same neutral ray multiset**, independent of merge order, by Lemma 3. Hence \(\star\) is a **partial associative and commutative product** on generated interfaces, with empty identity. Adjoin a **new** absorbing conflict value \(\bot\) for an invalid merge; monotonicity makes the total product associative, including all invalid triples. This \(\bot\) is **not** a stellar empty star, an empty constellation, inconsistency of \(\Gamma\) or a logical falsehood.

**Theorem 5 (observational correctness and contextual congruence):** Define \(\operatorname{Obs}(I)\) by waiting until observation to solve each component's **entire \(\Gamma\)**, discarding a component if the constraints are inconsistent or the free-ray set is empty, and otherwise applying one MGU to its remaining \(U+B\). By Corollary 2 and Lemma 3,

\[
\operatorname{Obs}(I(\Phi))=\operatorname{Ex}_{2020}(\Phi)
\]

on the guarded source fragment. If \(I(\Phi)=I(\Psi)\), the original-port inventories agree and all future contexts admitted by the typed forest/uniqueness guard are identical. For every such context \(T\),

\[
\operatorname{Ex}_{2020}(\Phi\uplus T)
=\operatorname{Obs}(I(\Phi)\star I(T))
=\operatorname{Obs}(I(\Psi)\star I(T))
=\operatorname{Ex}_{2020}(\Psi\uplus T).
\]

This is a **source-qualified contextual congruence theorem for a restricted testing language**, not unrestricted context equivalence or Lean-certified mathematical meaning. A context rejected by the guard is **ill typed in the new protocol**, even if the original ES2020 language permits it.

### An actual nontrivial quotient

Take two different original indexed sources with the **same original owner IDs A and B**, the **same coloured ports**, but place a neutral \(u\) on a different star:

\[
\begin{aligned}
\Phi&=[u,+a(0)]_A+[-a(X),+b(X)]_B,\\
\Psi&=[+a(0)]_A+[u,-a(X),+b(X)]_B .
\end{aligned}
\]

Both symbolic interfaces have owner set \(\{A,B\}\), the same original colored ports, boundary \(+b(X_B)\), equation \(0=X_B\), and free neutral \(u\). Therefore \(I(\Phi)=I(\Psi)\) despite distinct raw star partitions; all compatible future contexts have identical results. This verifies a **nontrivial quotient within the declared source-ID convention**. It does **not** prove that the interface is the *minimal* state or provide an anonymous source-ID quotient.

## 4. The Study-14 counterexample is resolved precisely—and only inside this construction

Set

\[
L=[u,+a(0)],\quad C=[-a(X),+b(X)],\quad R=[-b(1),v].
\]

The graph L--C--R satisfies the **structural guard** and its two edges are individually unifiable. First symbolic merge gives pending boundary \(+b(X_C)\) and \(\Gamma_1=\{0=X_C\}\), **without substituting** \(0\) into the boundary. Adding R adds a second edge equation \(\Gamma_2=\{0=X_C,\ X_C=1\}\). The symbolic connected component persists, but **observation returns no output** because \(\Gamma_2\) is unsolvable.

The alternate grouping adds the b-equation first and the a-equation second. Since equations are stored as an **edge-indexed family** and neither partial merge applies substitution or discards failed components, both groupings reach the **same symbolic state** and same **empty constellation** after observation, matching the direct full-source ES2020 execution.

This does **not** make eager stellar execution associative. The Study-14 left- and right-eager results remain different. **The operation has changed** from eager normalise-after-every-merge to *accumulate the source interaction forest with delayed final actualisation*.

**Controls:** with R changed to \([-b(0),v]\), both equations agree, observation gives \([u,v]\). If C uses independent \(X,Y\), the constraints \(X=0,Y=1\) agree, and observation again gives \([u,v]\). Both controls, the 3×3 endpoint matrix, longer paths, and compatible contexts were independently checked.

## 5. The minimal 2026 algebraic bridge is now explicit, but still not type adequacy

On the **new totalized symbolic-state monoid** \(C\), one can choose \(p(\bot)=-1\) and \(p(x)=|\operatorname{Obs}(x)|\) for a legal state x, counting actualised output occurrences after global constraint solving. Define

\[
M(x,y)=p(x\cdot y)-p(x)-p(y).
\]

Associativity of the *new symbolic composition* implies by cancellation

\[
M(x,y)+M(x\cdot y,z)=M(y,z)+M(x,y\cdot z).
\]

Thus the **bare associative-product + unary real measurement** assumptions of Gastaldi–Jarvis–Seiller–Terilla's [_A Calculus of Types in Isbell Nuclei_](https://arxiv.org/abs/2606.03369) can be met in this deliberately constrained example; this derived M is also a primitive 2-cocycle permitted by Lucquin–Pellissier–Seiller's [_Linear Realisability and Implicative Algebras_](https://arxiv.org/abs/2602.06576).

**Not proved:** the resulting weighted orthogonality coincides with ES2020's finite-output pole, ES2022's **different** fin/one/root poles, Girard-IV visible proofs, nondegenerate proof-theoretic type meaning, the extra exchange/symmetry/identity hypotheses of the linear implicative algebra representation theorem, or general substitution/formation of dependent mathematics. The derived weight is an **experimental choice**, not a theorem about source-published stellar weights.

## 6. Exact finite checks, independent of an unverified source theorem

Companion: [\`scripts/symbolic_forest_constraint_microcheck.py\`](../scripts/symbolic_forest_constraint_microcheck.py), Python standard library only, with first-order terms, occurs-check MGUs, star-local scopes, a **direct flat source-graph oracle** independently implemented from the symbolic composition algorithm, exact source guard, historical original-port inventory, pending equations, and final observation.

**Executed and passed locally (not Lean):**

- **Study 14 path:** observe both symbolic grouping orders = **empty**, equal to direct source execution, while still retaining both inconsistent equations.
- **Historical consumed-port guard:** a new \(-a(1)\) context competing with a consumed \(+a(X)\) is **rejected**, despite that port being absent from the exposed boundary.
- **Nontrivial quotient:** move a neutral ray between star A and B without changing original coloured ports; symbolic interfaces are **identical**, and tested external contexts agree.
- **18** scoped three-star endpoint controls: **six** globally inconsistent shared-variable cases, **zero** inconsistency under independent central X/Y.
- **36** four-star source/parenthesization comparisons (all structurally admissible; some may have inconsistent equations).
- **32,768** associative product/trefoil triple checks over **32 generated source-subset interfaces** from a five-star universe, including invalid ownership/partner/cycle combinations; source execution also compared with symbolic observation for each subset.
- **1,331** additional triple checks over eleven generated interface states.
- Nested first-order constructor test \(f(X)=f(0)\), \(g(X)=g(1)\): inconsistent; compatible counterpart succeeds.
- Negative **competing-partner** fixture rejected in **both** grouping orders.

These checks corroborate the **general elementary graph/constraint accumulation proof** under its restrictions. They are **not** full Lean proofs, all-diagram source semantics outside this fragment, a cross-edition translation, or a global theorem about first-order logical judgments.

## 7. What is still missing and the next falsification

This construction retains richer information than Study 13 and avoids its variable-sharing failure. Its cost is that it deliberately **refuses** external contexts that create competition or cycles. It also defers normalization in a way that differs from the original paper's binary normalisation operator.

Outstanding questions before considering it as a foundation for Synthetic:

1. **Alternatives and witness multiplicity:** when one port has **two individually matchable partners**, multiple competing correct saturated diagrams can coexist. A *single component equation store* is then inadequate. The next experiment must preserve an explicitly indexed **family of alternative diagram hypotheses** and count their actualised outputs, or prove a smaller sufficient abstraction.
2. **Nontrivial efficiency/minimality:** Can historical port data and equation families be **safely summarized** (e.g. by principal solved constraints, congruence closure plus exposed boundary) without losing eligibility or output witnesses? Equality of terms under a chosen MGU is not, by itself, a proof of future-context congruence.
3. **Graph complexity:** adding \(\ge3\) ports per source star creates genuine branching even without competing partners. Whether forest edges suffice as a compositional interface is a separate theorem target.
4. **Source completeness:** formalize precise α/diagram-isomorphism and output-occurrence quotients and the direct graph/port correspondence in Lean. Existing #58 **A/B0/B1** gates, rather than an unrelated architecture roadmap, govern that proof effort.
5. **User-intended meaning:** nothing here proves full type theory, arbitrary mathematical notation, dependent judgments, or an effective semantic interpretation for a mathematical editor.

**Decision:** We now have a **positive variable-bearing compositional observation theorem**, at the price of keeping pending constraints, historical port terms and a strong no-alternatives/forest guard. The next mathematically informative falsification is a **competing-partner/branching witness example** that the new interface currently rejects. This should determine whether the next state primitive is a family of candidate diagrams, a provenance-sensitive automaton, or some mathematically smaller representation.
