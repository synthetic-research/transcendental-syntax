# Interaction groupoids and symmetry-preserving hiding

Research issue #658. Mathematical construction, first stage; not a Lean verification.
Reference: *Compositionality and Information Loss in Transcendental Syntax*, December 10 draft,
Definitions 2.6–2.12, 6.1–6.10, Theorem 6.11, Example 6.23 and Remark 6.24.
Library: Composition/Hiding/{Enriched,Adequacy,Fibres,Rigidity}.lean,
Composition/Fibres.lean, Execution/Rigidity.lean. The library orders the context first in unions;
this note follows the paper. No change to ordinary hiding or to the existing observations.

## 1. Groupoids before truncation

Fix a programme (or an enriched object) X and selection A. Define G_A(X):
objects are accepted interaction presentations; arrows are bijections of the **finite
instance sets** preserving the original clause index and carrying the undirected link set
to the link set, with clause positions fixed. Composition, inverse and identity are the
ordinary operations on bijections. Solvability and completeness are properties, not
additional witness data in the arrows. Do not include substitutions as extra morphisms.

This is a groupoid. Its connected components are exactly the execution classes of
Definition 2.10 or 6.2. If using the Lean Interaction.Iso structure, restrict its maps to
valid instance indices: behaviour of a Nat-to-Nat function outside the instance list
must not create extra automorphisms. Likewise, link orientation and listing order
must not create extra arrows.

Let R denote the set of labelled residual variants (joint renaming of values, independent
renaming of labels, permutation of positions). Residual evaluation defines a functor
G_A(X) -> Disc(R), since isomorphism preserves variants. Ordinary execution is the
family indexed by pi_0 G_A(X); set observation is its image; count observation counts
the fibres of that family. Groupoid cardinality, which weights a component by
1/|Aut|, is a different observation and is not proposed as a replacement.

## 2. An independent one-stage construction

Fix A ⊆ B, W free of A in the sense of Definition 6.1 (including labels and support).
For each class c in pi_0 G_A(X), choose a representative D_c and an enumeration of its
free occurrences F_c, as ordinary hiding does. Write R_c for its labelled residual,
H_c = Aut(D_c) for its finite group of instance bijections, and
a_c : H_c -> Sym(F_c) for its action on free occurrences, transported to residual
positions. Retain obligations O(X) without change. Labels and support retain their
original meaning and are not replaced by group data.

The symmetry-aware staged groupoid S has **exactly the same objects** as the ordinary
accepted interactions over hide_A(X) + W on B. Its arrows are defined without
reference to direct expansion or its isomorphisms:

* an outer bijection f between the finite staged instance sets, preserving the index
  (the hidden class c or the context clause index, with the summands tagged);
* at each hidden instance v of type c, an element h_v of H_c;
* at each context instance, the identity on its clause positions;
* transport of every outer link by the resulting port bijection carries the outer link
  set exactly onto the target link set. On a hidden occurrence (v,p) this bijection is
  (f(v),a_c(h_v)(p)); on a context occurrence it is (f(v),p).

These are intrinsic finite combinatorial conditions. Composition is
(g,k) after (f,h) = (g f, (k_{f(v)} h_v)_v); identities use identity groups and
inverses use f^{-1} and h_v^{-1} at f(v). The link condition is stable under these
operations. Thus S is a groupoid independently of any expansion theorem.

Ordinary staged isomorphisms include into S by choosing all h_v = 1.
The additional arrows are precisely local reattachments combined with outer
isomorphisms. This is not quotienting equal-valued residual positions indiscriminately:
only automorphisms of the underlying hidden interaction are allowed. In particular,
equal residual clauses with different hidden indices remain distinct.

Compatibility of boundary action with labels is literal preservation in the original
presentation (up to the stipulated independent label renaming). Compatibility with
values is joint alpha-variance, not necessarily literal equality of a chosen MGU.
For base interactions this is the residual-invariance result and the reattachment
argument of Theorem 6.11(2); the library proves accepted_reattach_hide and
Staging.solvable_reattach. We use those results rather than impose a new value
equality condition that could remove valid arrows.

## 3. One-stage groupoid hiding theorem

**Theorem (mathematical proof, using the existing hiding adequacy proof).**
For ordinary enriched objects X and W, A ⊆ B and W free of A, the expansion
E : S -> G_B(X+W) is an equivalence of groupoids and preserves labelled residual
variants. No public rigidity or finiteness of the execution is required.

Define E on objects by replacing a hidden instance of type c by a fresh copy of
D_c, using the existing expansion operation, and a context instance by its singleton
copy. For each outer link use the chosen free-occurrence enumeration to attach its
ends. Acceptance is the existing accepted_expand theorem. Use tagged vertices
(v,u) inside the copies, or any fixed finite list enumeration thereof.

On an arrow (f,h), define the expanded vertex bijection by
(v,u) -> (f(v),h_v(u)) on hidden blocks and by f on context singletons.
It preserves original clause indices and positions. Internal links are preserved by h_v;
external links are preserved by the defining port condition. This is a direct
construction on morphisms, not a pullback definition of S. Its composition and identity
laws follow pointwise from the composition formula in §2.

**Essential surjectivity.** The direct contraction in Theorem 6.11(1) partitions a
direct interaction into the connected components of its A-link subgraph, including
isolated vertices. Every X component is an accepted interaction over X on A; W
vertices are isolated because W avoids A. Contract X components to their hidden
class and leave W singletons as context instances. The existing proof checks
admissibility, joint solvability and completeness, and expansion recovers the original
direct interaction up to isomorphism. Equivalently use expansionClass_surjective.

**Fullness.** An isomorphism j : E(s) -> E(t) preserves link symbols and original
summand tags. Hence it maps the A-components bijectively to A-components; all A-links
are internal to hidden blocks, since an A-labelled residual cannot have a partner
among the retained obligations and W avoids A. Context singletons map to context
singletons of the same index. X blocks map to X blocks of the same hidden class,
since their restrictions are isomorphisms. In the chosen copies these restrictions
are h_v in H_c. The induced outer bijection f and h_v satisfy the port condition
because j preserves each remaining link. Their image is exactly j.

**Faithfulness.** The expanded vertex bijection determines the target block of every
source block (all blocks are nonempty), hence f; its restriction determines h_v on
each finite instance set. It therefore determines the staged arrow uniquely.
No independent arbitrary permutation of edge identities is needed: disjoint ports
determine the links. This covers loops and parallel links as well as trees, repeated
uses of templates, empty residuals and singleton components.

**Residual compatibility.** Object-level preservation of labelled residual variants
is the existing residual_expand_variant theorem. All new arrows preserve variants
because their expansions are isomorphic; equivalently use the reattachment
invariance. Thus the equivalence commutes with residual evaluation to Disc(R).
This proves the theorem at the mathematical level, conditional only on the existing
adequacy and invariance results. It is not yet a formalised Lean equivalence.

**Representative independence.** For another representative of each c, choose an
isomorphism j_c from D_c to the new representative. Transport each attachment position
by the induced boundary bijection, transport h by j_c h j_c^{-1}, and transport
values by the corresponding joint alpha-renaming of the principal residual.
This is an equivalence of the two staged groupoids; different choices of j_c are
related by block automorphisms. More formally, the one-stage equivalences to the same
direct groupoid already imply equivalence independent of choices (over Disc(R)).
Coherence for arbitrary repeated choices and multiple hides is a separate target.

## 4. Counts and relation to the present theorem

Taking pi_0 gives a residual-preserving bijection from symmetry-aware staged classes
to direct classes, including on each residual-variant fibre. It does not merely give
equal cardinalities at infinite fibres. The old surjection q factors through the
quotient of ordinary staged classes by the new reattachment arrows. Public rigidity
makes the latter quotient trivial on classes; it need not make it trivial on arrows.

For the cycle [b+, b-, e+] of n copies, with b-links to the next copy, the automorphism
group is C_n. Attach [e-, a] or [e-, d] at each of the n ports. With exactly k markers a,
ordinary staged classes count binomial(n,k), while the direct count is the number of
binary necklaces of length n with k ones:

    (1/n) sum_{r | gcd(n,k)} phi(r) binomial(n/r,k/r).

Proof: Burnside's lemma. Rotation by j splits the positions into gcd(n,j) orbits of
size r = n/gcd(n,j). A fixed assignment exists iff r divides k, and then there are
binomial(n/r,k/r) assignments; phi(r) rotations have orbit size r.
For (n,k)=(2,1), 2 ordinary staged classes become 1 direct class. This is exactly
Example 6.23. Formula concerns the indicated family, not arbitrary programmes.
For (6,2) it gives 15 -> 3, the three cyclic distances between a markers.

## 5. Boundary faithfulness: a useful stronger fact specific to this calculus

**Lemma.** Let D be an ordinary admissible interaction and F its unlinked occurrences.
If F is nonempty, Aut(D) -> Sym(F) is injective. More strongly the group acts freely
on F (and on the set of instances). If F is empty, the boundary action is trivial,
even when Aut(D) is not.

Proof: if an automorphism fixes one occurrence, it fixes its instance. An automorphism
fixing an instance fixes every port at that instance (positions are preserved).
Disjointness of links implies that every linked port has exactly one partner.
Consequently it fixes all adjacent instances. Connectedness propagates this to every
instance. It is the identity on the finite instance set. Apply the argument to
h^{-1}g if g and h agree at one boundary occurrence. This uses no solvability,
completion or acyclicity. The key propagation is **already proved in Lean** as
Interaction.Iso.toFun_eq_self_of_fixes in Execution/Rigidity.lean. The categorical
corollary and the faithful group action packaging are new deductions, not claimed as
new compiled declarations.

Corollaries: |Aut(D)| divides the number of instances, and, if nonempty, the number
of free occurrences. For any nonempty invariant subset of the boundary (for example
free ports whose labels have a selected symbol), its action is faithful and free.

Thus for ordinary connected hidden blocks with nonempty boundary, recording the
actual boundary permutation subgroup already retains the full group up to isomorphism.
For empty boundary, a cycle of n copies of [b+,b-] is a counterexample: the group
C_n survives while the boundary permutation group is trivial. Such a block has no
attachment ports and can occur only alone in a connected staged interaction. One may
discard its group for one-stage class counts but not for a full groupoid equivalence
or weighted cardinality. It must still retain its index (different closed classes
may have identical empty residuals).

## 6. What this does not yet establish

The construction proves a one-stage theorem starting from the current plain-position
enriched syntax. For an independently defined *iterable* symmetric enriched object,
one must generalise acceptance and residual equivariance to input clauses already
equipped with groups; build the composite automorphism group from outer maps and
local maps with their semidirect composition; restrict its action to the remaining
boundary. Then compare two and three stages by independent flattening functors.
For previously enriched symmetric clauses the action on the boundary need not be
free; the lemma in §5 must not be transferred without proof.

In a generalised stage, replacing local groups by their image on the entire
attachment boundary preserves existence of morphisms (every allowed permutation lifts);
this suggests it preserves orbits and the induced group of permutations of the remaining
boundary. But compatibility with generalised substitution/acceptance and coherent
iteration still needs to be checked. Closed-block isotropy may matter to a full
groupoid semantics even if it does not matter to pi_0.

Lean next: use a finite-domain arrow type, not raw function equality on Nat; define
outer and block morphisms and their operations independently; prove the expansion
bijection on hom sets using the existing reattachment and component lemmas.
Reuse Interaction.Iso.toFun_eq_self_of_fixes for boundary faithfulness.
The present library depends only on Lean, so do not add mathlib as an unapproved
dependency. The note is a theorem-level research deliverable, not an implementation.
