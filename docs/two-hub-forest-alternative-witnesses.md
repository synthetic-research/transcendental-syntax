# Study 18 — Two interacting hubs, competing ports, and a forest witness factorization

**20 October 2026 · Source-qualified independent mathematical experiment**  
Continues [Study 17 / merged PR #122](https://github.com/synthetic-research/transcendental-syntax/pull/122).

**Primary source:** Boris Eng and Thomas Seiller, [_Stellar Resolution: Multiplicatives_](https://arxiv.org/pdf/2007.16077v1), 2020, **Defs. 2–5, 8, 10–13, 15–19, 22–25, 27 and 29**, especially the source's rendered PDF p. 5 (Def. 18, Notation 19, Def. 22, Def. 23). We use **finite connected ray-injective diagrams**, **star-occurrence-local variables**, saturation among **all diagrams, including incorrect ones**, and correctness requiring a global first-order MGU **and nonempty free rays**. This does **not** import ES2022's simple-ray-link graph, subjective rays or arbitrary source equivalence.

**Status:** A complete **elementary structural lemma** for finite potential-interaction **forests**, a **fixed two-hub** exact witness-factorization theorem, and independent bounded Python checks. The §3 forest immersion lemma is now a Lean theorem (`DiagramOver.vertex_injective_of_acyclic`, #151). Otherwise **no Lean theorem**, no unrestricted diagram enumerator, and no assertion that ES2020 Def. 27 resolves equal-valued output multiplicity. See [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58) (sole theorem/priorities), [#99](https://github.com/synthetic-research/transcendental-syntax/issues/99) (source research), #30 (errata), #17 (proven Lean correspondence).

## 1. Why two hubs sharing ordinary leaves are not a meaningful stress test

If two two-port hubs have the same **positive** polarized colours and share only **one-port negative** leaf templates, their alternatives may overlap in the **potential interaction graph**, but **a single connected ray-injective diagram cannot pass from one hub to the other through a one-port leaf**. A leaf occurrence would require two selected incidences on its only port, violating 2020 Def. 18. Thus “two hubs share a partner” does not itself give a connected two-hub unification family. Both hubs may produce **separate** diagrams (each may independently use the *same source template* in different producing witnesses).

To study actual coupling, add a **two-port bridge**.

## 2. A concrete source: two hub variables connected by a shared bridge variable

Let all colours a,b,c,d be selected unary prefixes and let u,v,t,p,q,r,s be unpolarized ray constructors (some applied to a variable).

\[
\begin{array}{ll}
H_1=[u(X),+a(X),+b(X)],& J=[t(Z),-a(Z),-c(Z)],\\
H_2=[v(Y),+c(Y),+d(Y)],&\\
A=[-a(0),p],\quad B=[-b(0),q],&
C=[-c(1),r],\quad D=[-d(1),s].
\end{array}
\]

All source indices are distinct; X,Z,Y are scoped to their respective source occurrences. The full **pairwise potential-interaction graph** has exactly six edges:

\[
A\!-\!H_1,\quad H_1\!-\!B,\quad
H_1\!-\!J,\quad J\!-\!H_2,\quad
H_2\!-\!C,\quad H_2\!-\!D .
\]

As a source-template graph this is a **tree**. But **H₁'s +a port** has two potential partners (A or J), and **H₂'s +c port** has two (C or J). These choices cannot occur simultaneously within the same diagram because each pair competes for the *same ray position*. A partial diagram must therefore retain both *graph branch selection* and *joint equations within the selected branch*.

### Three maximal connected diagram classes

The complete saturated diagram family (modulo source-labelled graph isomorphism) consists of:

1. **Local H₁ branch:** \(A-H_1-B\) with \(X=0\) and \(X=0\). Correct, residual \([p,q,u(0)]\).
2. **Local H₂ branch:** \(C-H_2-D\) with \(Y=1\) and \(Y=1\). Correct, residual \([r,s,v(1)]\).
3. **Cross-hub bridge branch:** \(B-H_1-J-H_2-D\), requiring
   \[
   X=0,\qquad X=Z,\qquad Z=Y,\qquad Y=1.
   \]
   It is **saturated but globally inconsistent**, and contributes no output.

There are **three structurally saturated witnesses, two correct**, with **two distinct residual values**. The failed bridge cannot be replaced by one of its proper subpaths: those are **structurally extendible**, even when the extended equation family is incorrect.

Crucially, conjoining equations from **all six source potential edges** would also be wrong: the local branches **choose A or J** and **C or J**. Existence of *pairwise potential* links does not imply their simultaneous presence in a *single* diagram.

### A context creates a new correct cross-hub witness

Add the fresh one-port source \(D_0=[-d(0),s_0]\) (leaving the original D in place).

Now there are **five** saturated diagram witnesses:
- the local H₁ branch \(A-H_1-B\) (correct);
- the two H₂ branches \(C-H_2-D\) (correct) and \(C-H_2-D_0\) (incorrect);
- the two bridge branches \(B-H_1-J-H_2-D\) (incorrect) and \(B-H_1-J-H_2-D_0\) (**correct**).

The correct bridge has \(X=Y=Z=0\) and residual \([u(0),t(0),v(0),q,s_0]\). Thus the context **creates a different successful maximal graph choice**; it does **not fix** the old inconsistent diagram.

## 3. A general structural lemma for finite template-interaction forests

**Lemma (forest immersion).** Suppose a finite ES2020 source's *entire ray-position-labelled potential-interaction multigraph* \(G\) is a **forest**, with loops and parallel edges treated as cycles. Then **every finite connected ray-injective diagram over the source uses each source-template vertex at most once**. Its graph is isomorphic to a connected subtree of \(G\) in which no source ray position is used by two selected edges.

**Proof:** Pick a simple path in a hypothetical diagram between two different occurrences mapped to the **same** source-template vertex. Its image under the graph homomorphism is a closed walk in the source forest. Because the map is **ray-injective**, two consecutive edges along this path cannot map to the same source edge and immediately backtrack at the middle occurrence: that would reuse the same local ray position. Every nontrivial closed walk in a forest has an immediate backtrack. Contradiction. Thus source-template vertices are not repeated. The selected edge set is a connected subtree, and the port-use condition is inherited from the diagram.

*Lean (#151):* `DiagramOver.vertex_injective_of_acyclic` in `TranscendentalSyntax/AcyclicConstellation.lean`, for the dependency graph of ES2022 Def 2.14, where it is the first step of the proof of ES2022 Lemma 3.11. `Calibration.ForestImmersion` shows that ray-injectivity and acyclicity are both needed.

**Saturation criterion:** such a subtree is saturated iff there is **no** potential source edge from a vertex of the subtree to a vertex *outside* it whose ray position at the included endpoint remains unused. Because the source graph is a tree/forest, there is no other way to add an eligible edge or source occurrence without violating ray injectivity. **Global joint unifiability is NOT part of this criterion**; that is checked separately for correctness.

**Finite consequence:** For a finite source forest, there are **finitely many** connected saturated diagram witnesses (up to source-labelled diagram isomorphism), even with arbitrarily scoped first-order variables and competing partners. This does **not** extend to cyclic source graphs: Studies 13 and the 2020 paper illustrate unbounded repeated-template diagrams on cycles.

**Important domain restriction:** This lemma requires **the full source interaction multigraph to be a forest**. It is not enough for the *selected diagram* to be tree-like, since a cyclic source may admit arbitrarily many tree-like occurrences. Nor does it say that every saturated witness is correct.

## 4. Exact factored witness formulas for the fixed two-hub grammar

Extend §2 by allowing **nonempty finite groups** of ground one-port alternatives \(A_i=[-a(k_i),p_i]\), \(B_j=[-b(l_j),q_j]\), \(C_h=[-c(m_h),r_h]\) and \(D_t=[-d(n_t),s_t]\). Keep exactly **one** hub H₁, one bridge J and one hub H₂, with their shared variables/scopes and prefix polarities unchanged. The original potential graph remains a tree with each leaf group attached to one hub.

**Lemma (three exhaustive structural forms):**

- Local H₁: choose **one** \(A_i\) and **one** \(B_j\).
- Local H₂: choose **one** \(C_h\) and **one** \(D_t\).
- Cross-hub bridge: choose **one** \(B_j\) and **one** \(D_t\), plus H₁, J and H₂.

No other maximal connected subtree exists because each hub must use both its ports when an eligible option exists; choosing J at one hub forces inclusion of the other hub through J's second port. Choosing a local competitor blocks J on that same port.

Thus the **number of saturated (correct or incorrect) witnesses** is

\[
W_{\mathrm{sat}} = |\!A\!|\cdot|\!B\!|+
                   |\!C\!|\cdot|\!D\!|+
                   |\!B\!|\cdot|\!D\!|.
\]

For any ground constant \(k\), write \(A_k\) for the **indexed** A leaves with ground argument k, likewise B,C,D. A diagram is correct precisely when its one *selected* component's equations agree. Consequently,

\[
\boxed{W_{\mathrm{correct}}=
\sum_k \big(|A_k||B_k|+|C_k||D_k|+|B_k||D_k|\big).}
\]

The corresponding residuals are, respectively:

\[
[p_i,q_j,u(k)],\qquad
[r_h,s_t,v(k)],\qquad
[q_j,s_t,u(k),t(k),v(k)].
\]

All have a neutral ray, so **nonempty free-ray correctness** is automatic after the joint equations are satisfied.

This is an exact **factored, three-branch relational join** of source-template alternatives. It avoids explicit diagram enumeration for this fixed grammar and correctly keeps **three separate conjunctions of selected-edge equations** beneath **a disjunction of producing branch shapes**.

**Multiplicity warning:** these formulas unambiguously count **distinct indexed producing diagrams**. The 2020 source's Def. 27 set/union notation does not by itself settle whether equal-valued actualisations appear with these multiplicities in the *canonical output constellation*. The document reports (a) support of residual values and (b) an **explicit witness-counted refinement**, not a claim that the source's published output carrier is necessarily the refinement.

**Source carrier caveat:** A counted table of A/B/C/D templates plus the fixed H₁/J/H₂ shape is basically **the original source constellation reorganised**. It is a factored computation of the diagram-witness *family*, **not a proven smaller contextually sufficient mathematical representation**. Accumulating these source tables is associative as data union; eager stellar execution is **not** proven associative.

## 5. Independent verification: two graph algorithms plus a factored observer

Companion script: [\`scripts/two_hub_alternatives_microcheck.py\`](../scripts/two_hub_alternatives_microcheck.py), stdlib only.

Three independently implemented checks:

1. **Edge-subset source enumerator:** enumerate all edge subsets in the finite potential forest, filter by connectedness, distinct used ray positions, and inability to extend along an unused source boundary port; **only afterward** solve each selected diagram's *entire* scoped first-order equation family.
2. **Vertex-subset source enumerator:** enumerate connected induced vertex subtrees independently; enforce injective ray incidence and unextendibility using a separate port counter and external adjacency scan.
3. **Factored three-branch counted join:** derive candidate counts, correct counts and all residual-value witness counts from the three source-template joins, **without enumerating diagrams**.

**Actually executed with passing assertions:**
- Base 7-template tree: **3 saturated, 2 correct**; sole two-hub bridge is globally inconsistent.
- Add D₀ context: **5 saturated, 3 correct**; one additional bridge witness is globally solvable.
- **27** deterministic three-way ground endpoint controls (B/D/C arguments), verifying the exact predicate
  \( [B=0]+[C=D]+[B=D]\) for the three candidate diagram classes.
- Two ground-identical D₀ source occurrences: **two distinct correct bridge witnesses of one identical residual value**; witness-counted multiset differs from value support.
- **80** independently generated family cases, each compared against **both** graph enumerators and the **separate factored join** for saturated count, globally correct count and complete counted residual values.

These finite runs corroborate the proofs. Apart from the §3 lemma (#151), there is **no Lean theorem**, complete general stellar interpreter, verified proof of ES2020 output-multiset semantics or full mathematical type/logic model.

## 6. Next meaningful falsification

This experiment establishes a nontrivial fixed two-hub **forest** calculus even with alternative choices and globally inconsistent constraints. Its witness family admits a clean three-branch factorization, but this is not yet a universal compositional semantic representation.

The next question should separate two possible obstacles:

1. **Topology:** allow exactly **one cycle** in the original potential-interaction graph. Does repeated-template occurrence make even a single output value's **witness multiplicity infinite**, or can a finite-state/rational formalism preserve observations with a defensible quotient? Studies 13/2020 already warn that a cycle can yield infinitely many distinct outputs.
2. **Constraint coupling:** keep a **forest** but replace a ground leaf by a variable-bearing, multi-port subcomponent so that branch choices induce constraints on other parts of the tree. Test whether a **tree-decomposition/message-passing relation** can preserve actualisation and witness multiplicity under future contexts without retaining all original star-level incidence.

Neither direction is a licence to change #58's research priorities or commit a Synthetic production architecture. In particular, a correct algebraic join over a hand-picked source grammar does not by itself establish Girard-IV visibility, ES2022 source equivalence, general dependent judgments or a useful next-generation foundation-model representation.
