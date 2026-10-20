# A boundary-indexed associative interface for ground one-port stellar execution

**20 October 2026 · Independent mathematical construction — positive counterpart to [Study 11 / PR #112](https://github.com/synthetic-research/transcendental-syntax/pull/112).**

**Research question:** After proving that even a *total*, finite, closed one-port stellar execution product can be nonassociative, is there a **nontrivial composition-closed interface with a justified associative product**, not just an arbitrary declaration that constellations form a monoid?

**Answer:** Yes, in a narrowly specified **ground, single-polarized-port, noncompeting signed-inventory fragment of Eng–Seiller 2020**, by retaining both (i) the exact executed normal form and (ii) an **immutable resource footprint** of *all original signed ports*, including consumed ones. The resulting structure is a **partial commutative monoid**, and adding a **distinguished conflict/ill-typed state** yields a **total commutative monoid** that *genuinely performs source stellar pair-execution on its legal inputs*.

This is **our proposed repair/restriction**, **not a theorem printed by Girard or Eng–Seiller**, not the general stellar/ES2022 calculus, not a foundation for unrestricted dependent mathematical syntax, and not yet a Lean formalization.

**Tracking:** canonical experiment tracker [#58](https://github.com/synthetic-research/transcendental-syntax/issues/58), specifically B1.2/B1.4/B1.5 and D; source/literature tracker [#99](https://github.com/synthetic-research/transcendental-syntax/issues/99); #30 for source-definition fidelity; #17 for independently Lean-checked theorems. The 2026 [linear-realisability and Isbell nuclei audit](https://github.com/synthetic-research/transcendental-syntax/pull/110) explains why associative base execution is a **prerequisite**, not a consequence of middle-type closure.

## 1. Precise source fragment and exact finite execution

**Primary:** Eng–Seiller, [_Stellar Resolution: Multiplicatives_](https://arxiv.org/pdf/2007.16077v1) (2020), Defs. 8, 10, 13, 15, 18–19, 22–25, 27, 29, using its **ray-injective occurrence diagrams**, **source-template renaming** (vacuous here since terms are ground), **correct = joint-unifiable and with at least one free ray**, and **saturated = maximal among diagrams**.

The base carrier \(\mathcal F\) consists of **finite indexed multisets** of nonempty ground stars. Each star has:

- any finite number of unpolarized rays, perhaps none;
- **at most one** polarized ray chosen from a fixed set of selected colours.

Each polarized ray has a **signed ground key** \(+a(t)\) or \(-a(t)\). Complementarity means *same colour and same ground term, opposite sign*. As proven in [PR #112](https://github.com/synthetic-research/transcendental-syntax/pull/112), every connected ray-injective diagram on such stars has **at most two vertices**. Its complete 2020 execution \(N(\Phi)=\mathrm{Ex}^{2020}(\Phi)\) is therefore:

1. For every indexed star **with no opposite-polarity matching partner anywhere in the source**, retain one unchanged output star (a saturated singleton).
2. For each **pair of distinct occurrence vertices** with complementary polarized rays, output **one star of all their unpolarized residual rays**, but only if that star is nonempty (2020 correctness excludes closed diagrams).
3. No other outputs. Equal-valued outputs are counted with their **producing occurrence multiplicity**. We also indicate which negative results survive a value-set quotient.

This is a **finite, total, closed** normalizer on \(\mathcal F\). Its naive binary extension \(E(\Phi,\Psi)=N(\Phi\uplus\Psi)\) is **not associative**, as Study 11 proves.

## 2. Internal ownership typing and the boundary-indexed interface

Let \(K\) denote the set of **signed ground port keys**. Define the *footprint/inventory* \(S(\Phi)\subseteq K\) to contain every polarized source ray in \(\Phi\), including rays erased by execution.

A source is **well-owned** when no exact signed key appears more than once across all its indexed stars. This is a stronger, deliberately chosen input condition than Eng–Seiller's 2020 well-formedness. It allows both \(+a(t)\) and \(-a(t)\) to appear once each, so **nontrivial interactions still occur**.

For well-owned \(\Phi\), define

\[
I(\Phi)=\big(S(\Phi),N(\Phi)\big).
\]

The second component is an **indexed/multiset of actual residual stars**, not just a truth flag or hash.

### Lemma 1: normal-form ownership invariant

If \(\Phi\) is well-owned, then:

- its paired source ports form a **matching** (no source occurrence has more than one partner);
- all matched pairs are independent; their residual outputs contain no polarized ports;
- each unmatched source star's polarized ray, if present, remains in \(N(\Phi)\);
- every port occurring in \(N(\Phi)\) belongs to the original \(S(\Phi)\);
- **no complementary pair is left in \(N(\Phi)\)**, so \(N(N(\Phi))=N(\Phi)\).

*Proof:* Under well-ownership, any given signed key has one possible source occurrence and any complementary partner has one possible occurrence. Under the one-port-per-star condition, all selected graph edges are vertex-disjoint, and all such edges, if present, must be used for saturation. Matching removes both ends, leaving only neutral rays; unmatched vertices are retained. Hence the source execution is exactly one output per unmatched vertex and one neutral output per nonempty matched pair. Since neutral stars cannot match again, the result is already normalized. \(\square\)

### Definition 2: partial composition on generated interface states

Take the **generated state set**

\[
\mathcal S=\{\,I(\Phi)\mid \Phi\in\mathcal F
\text{ and }\Phi\text{ well-owned}\,\}.
\]

For \(x=(S_x,N_x)\), \(y=(S_y,N_y)\), declare **compatibility**

\[
x\mathbin{\#}y\quad:\Longleftrightarrow\quad S_x\cap S_y=\varnothing.
\]

On compatible states, define

\[
x\star y =
\big(S_x\cup S_y,\ N(N_x\uplus N_y)\big).
\]

The immutable first component records **original** port ownership, not merely currently exposed ports. The empty state \(\mathbf1=(\varnothing,\varnothing)\) is the identity.

### Theorem 3: compositional adequacy with respect to the source

For well-owned raw sources \(\Phi,\Psi\) with disjoint footprints,

\[
I(\Phi)\star I(\Psi)=I(\Phi\uplus\Psi).
\]

*Proof:* Every source vertex belongs to one of four categories: (i) source star with no complement anywhere, (ii) matched internally inside \(\Phi\), (iii) matched internally inside \(\Psi\), or (iv) a unique partner across \(\Phi\) and \(\Psi\). Since each signed key appears globally at most once, **no star can have an alternative matching partner**. Internal matching produces only neutral output stars; these are inert under further execution. A cross-boundary match joins exactly two still-exposed unmatched polarized stars and yields the source pair's same neutral residual (or, if empty, contributes no output under Def. 25). Thus evaluating sources separately and then interacting their residuals yields **exactly the same multiset of producing components** as direct evaluation. Footprints are simply the disjoint union of original signed inventories. \(\square\)

This proves not just soundness of a particular test but **exact output multiset correspondence** in the stated fragment. The restriction is essential: PR #112's competing-port counterexample refutes the same equation without it.

### Corollary 4: a partial commutative monoid

Whenever \(S_x,S_y,S_z\) are **pairwise disjoint**, both bracketings are defined and

\[
(x\star y)\star z
=x\star(y\star z)
=I(\Phi\uplus\Psi\uplus\Theta)
\]

for any raw sources generating \(x,y,z\). The product is **commutative** and \(\mathbf1\) is an identity.

The proof uses Theorem 3 twice and the associativity/commutativity of **raw indexed multiset union**, together with the **source-preservation theorem on compatible inputs**. It is **not** merely declaring the product to be raw union: on legal inputs it performs real coloured pair interactions and removes consumed ports from normal forms.

**Critical restriction:** \(\#\) is a **partial compatibility condition**, not a proof that all stellar objects can compose. Two internally well-owned objects can be incompatible if they claim the same signed key.

## 3. Totalization: a complete associative algebra with an explicit conflict object

Introduce a distinguished state \(\bot\notin\mathcal S\), representing **incompatible ownership**, not source execution failure.

Define a **total** product \(\cdot\) on \(C=\mathcal S\cup\{\bot\}\):

\[
x\cdot y=
\begin{cases}
\bot & x=\bot\text{ or }y=\bot,\\
\bot & S_x\cap S_y\ne\varnothing,\\
x\star y &\text{otherwise}.
\end{cases}
\]

### Theorem 5: total commutative monoid, with failure absorption

\((C,\cdot,\mathbf1)\) is a **total associative, commutative monoid** with absorbing \(\bot\).

*Proof:* Symmetry and the unit follow directly. For associativity, if an operand is \(\bot\), both bracketings evaluate to \(\bot\). Otherwise, if any two original footprints overlap, **both bracketings must encounter a conflict**, because every legal intermediate state retains the **union of all earlier ownership inventories** and an error is absorbing. If all three footprints are pairwise disjoint, both bracketings are legal and equal by Corollary 4. \(\square\)

This construction **meets the bare associative base-execution axiom** assumed in the 2026 abstract algebraic papers. It does **not** establish that \(\bot\) represents a genuine stellarly produced design, that the new monoid has useful mathematical types, or that all of the *additional* hypotheses of Lucquin–Pellissier–Seiller's Theorem 39 (symmetry/identity/exchange at the chosen measurement and representation level) follow automatically.

### Nontriviality and the Study-11 obstruction

Let \(P=[u,+a(0)]\) and \(Q=[-a(0)]\). The legal product

\[
I(P)\star I(Q)
=\big(\{+a(0),-a(0)\},[u]\big)
\]

**performs an actual stellar pair interaction**, but remembers the used ports. With \(R=[-a(0)]\), the previously nonassociative triple of PR #112 has overlapping ownership. The **typed totalization** sends **both** bracketings to \(\bot\). This is a **changed composition domain/semantics**, not an assertion that the original untyped binary stellar product was actually associative.

## 4. Contextual adequacy: the enriched normal form is a congruence *for admissible contexts*

Fix the context class allowed by this typed algebra: all well-owned \(T\) with signed footprint disjoint from the tested state's footprint.

### Theorem 6: contextual observation preservation

If \(I(\Phi)=I(\Psi)\), then they admit **exactly the same well-owned compatible contexts** \(T\) and, for every such \(T\),

\[
N(\Phi\uplus T)=N(\Psi\uplus T).
\]

*Proof:* \(I(\Phi)=I(\Psi)\) implies equality of their original footprints and of their exact output indexed multisets. Therefore \(T\) satisfies the same disjointness side condition for both. Theorem 3 evaluates either combined source by applying the **same** normalizer to the **same** prior normal form plus \(N(T)\). These are equal. \(\square\)

Consequently **every predicate that depends only on this exact normal form** (such as the number of outputs or the equality of the residual value multiset) is preserved for every admissible context. This is a genuine contextual congruence theorem in a selected operational fragment.

**Root-output caveat:** a root test defined from the original unpolarized ray inventory can also be recovered from the normal form here, because matching never deletes a neutral ray and unmatched stars retain theirs. This needs the same carefully fixed observation convention; it is **not** a proof of ES2022 Def. 5.1's root orthogonality in its **different diagram calculus**.

### A nontrivial quotient, and necessity of consumed-port history

Different raw source objects can have the *same typed interface*, not just the same syntax:

\[
\Phi=[u,+a(0)]+[-a(0)],\quad
\Psi=[+a(0)]+[u,-a(0)].
\]

Both have signed footprint \(\{+a(0),-a(0)\}\) and exact normal form \([u]\). Hence **\(I(\Phi)=I(\Psi)\)** although \(\Phi\ne\Psi\) as indexed star sources, and Theorem 6 proves their indistinguishability for **every permitted external context**. This is a nontrivial, compositional abstraction.

By contrast, let \(\Phi_0=[u]\) and \(\Psi_0=[u,+a(0)]+[-a(0)]\). Both normalize to \([u]\) but their footprints differ, \(\varnothing\) versus \(\{+a(0),-a(0)\}\). The context \(T=[+a(0)]\) is **allowed for \(\Phi_0\)** but **rejected for \(\Psi_0\)**. The old **\(I_0=N\)** interface therefore cannot decide the **exact admissible context class** of this protocol, because it identifies states with different legal future interfaces. This proves consumed-port history is **necessary to enforce this particular ownership protocol**; it does **not** prove that our full footprint is the *minimal* representation or that all logical meanings require such history.

## 5. An explicit realization of the two 2026 papers' *base algebra* assumptions

Choose the total commutative monoid \(C=\mathcal S\cup\{\bot\}\). Define the **real-valued measurement**

\[
p(x)=
\begin{cases}
-1 & x=\bot,\\
|N_x| & x=(S_x,N_x).
\end{cases}
\]

The count is of indexed output **occurrences**, not distinct residual values. \(p(\mathbf1)=0\).

Define \(M(x,y):=p(x\cdot y)-p(x)-p(y)\). By Theorem 5,

\[
M(x,y)+M(x\cdot y,z)
=M(y,z)+M(x,y\cdot z)
\]

for **all** \(x,y,z\in C\) (including the conflict state), because both sides expand to \(p(x\cdot y\cdot z)-p(x)-p(y)-p(z)\).

Therefore:

- **Isbell paper**, Gastaldi–Jarvis–Seiller–Terilla, [arXiv:2606.03369v1](https://arxiv.org/pdf/2606.03369v1), Definition 11 and Proposition 12: our \(C,\cdot,p\) satisfy **their primitive associative-execution and unary-measurement prerequisites**;
- **linear-realisability paper**, Lucquin–Pellissier–Seiller, [arXiv:2602.06576v1](https://arxiv.org/pdf/2602.06576v1), Definition 10: choose \(\Theta=\mathbb R\), \(\mu=M\), and trefoil is satisfied. The weighted-project construction is therefore *formally available*, subject to each later theorem's own hypotheses.

The **measurement is an experimental choice**, not one prescribed by stellar resolution. A legitimate terminated computation with **zero output** and the ownership-conflict state have different p values here, but this alone does **not** prove that any weighted orthogonality of the 2026 papers agrees with **stellar** finiteness, one-result, root-result, Girard-IV visibility, semantic truth or user-intended mathematical validity. The 2026 papers **do not make those identifications**.

**Important boundary:** Theorem 21 in the Isbell paper gives binary Isbell nuclear types; Example 27 shows one-sided closed type multiplication can remain nonassociative *despite* this associative base. Proposition 36 supplies **associative middle types** using two-sided tests. These source results may now be considered **on our newly constructed algebra C**, but that only transfers the theorems' abstract mathematical conclusions; it does **not** establish a useful higher-order logic, decidable type checking, complete proof search, or dependent mathematical judgments.

## 6. Executable bounded diagnostics and independent theorem status

Companion: [\`scripts/typed_one_port_stellar_microcheck.py\`](../scripts/typed_one_port_stellar_microcheck.py) (Python standard library only; exact one-/two-vertex diagram enumerator for this source fragment). **Executed locally** with:

- **75** internally well-owned raw sources of 0, 1 or 2 stars from a 12-star vocabulary;
- **73 distinct generated typed states**, counting \(\bot\);
- **5,329** total state-pair tests for commutativity, unit and absorbing error;
- **389,017** triples checked for **total associativity and trefoil**;
- **3,408** compatible source-pair embedding/execution equations checked, **2,217** conflicting source pairs correctly rejected;
- an explicit **nontrivial pair of distinct raw sources** with identical typed interfaces; **24** eligible contexts from the bounded source vocabulary checked for identical future outputs;
- explicit regression that the old **competing negative-port** triple now becomes \(\bot\) on either grouping, and that the old normal-form-only interface cannot enforce the typed admissibility boundary.

All assertions passed in that finite experiment. The six mathematical statements above have **elementary general proofs**, independent of this bounded sample. **This is not a Lean proof**, no repository build was run, and no theorem of **unrestricted 2020/2022 stellar resolution** is being asserted.

## 7. What this proves for Synthetic—and what it does not

**Proved within a source-qualified research fragment:**

1. Full execution normal forms alone fail to carry all future resource information (PR #112), but **normal form plus immutable signed-port footprint** does preserve **all legal future observations based on exact execution outputs** in the present fragment.
2. A nontrivial partial, typed, associative composition exists; totalization by an explicit conflict state gives a genuine associative base algebra satisfying the **minimal** 2026 Isbell/linear-realisability axioms.
3. This interface identifies some genuinely different source constellations, so the quotient is not merely a copy of the raw syntax graph.

**Not yet proved:**

- **Minimality:** Whether the footprint can be compressed to **consumed** signed keys plus still-open boundary ports, or further reduced.
- **Expressivity:** Whether this construction can accommodate **multiple polarized ports per star**, **variables/unification**, cycles, internal subjective colours, additive coherence, repeated-source diagrams or theorem-prover judgments. Our lemma “every diagram has ≤2 vertices” is lost immediately with two ports.
- **Interaction with untyped contexts:** We make some formerly valid untyped stellar continuations **ill-typed** (reject them as \(\bot\)), rather than preserving every 2020 observation under arbitrary context. This is an explicit restriction that needs a *mathematical and eventually user-facing justification*.
- **Usefulness of derived types:** That Isbell middle types or linear implicative algebra of this totalized carrier yield a rich mathematical logic, not a small algebra polluted by an error element. The additional exchange/identity hypotheses in the 2026 paper must be checked individually.
- **Lean / source translation:** Exact formal proof of the correspondence and ownership invariants in Lean, to be incorporated only under #58's existing theorem/priority gates.

**Next falsification:** deliberately extend the carrier from **one** to **two polarized ports per star**, with **immutable occurrence-indexed footprints** and both **unique signed keys** and **shared-variable terms**, and test if the independent matching argument is already invalidated by *connected paths*, even when all signed keys are distinct. A minimal counterexample would delimit how far an ownership-only interface can generalize; a positive theorem would identify the next viable compositional fragment. Preserve output witnesses and explicit context class throughout.
