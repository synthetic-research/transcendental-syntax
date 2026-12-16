# Ordinary Cayley interactions and finite-domain arrows

Research #658. Consolidation slice; complements the character-equivalence
counterexample and the coherent-symmetry probes. Mathematical proof in this
note; the finite-domain Lean adapter in Execution/FiniteIsomorphism.lean
is a candidate implementation pending build evidence. No new dependencies.

## 1. The finite-domain adapter

The existing Interaction.Iso has total Nat -> Nat forward and inverse
maps, constrained only on valid instance indices and by the listed links.
For graph interpretation use admissible interactions; raw isomorphisms of
arbitrary invalid presentations have the anomalies documented in
Interactions/Isomorphism.lean.

FiniteIso keeps a function between Fin instance lengths and the proposition
that some old Iso realises that function on the valid domain.
Thus equality of arrows is equality of their finite forward maps.
This adapter intentionally reuses the old notion of isomorphism instead
of defining an independent symmetric syntax yet. It does not require
mathlib or introduce an additional proof-relevant extension choice.

Candidate declarations: ofIso, toIso and ofIso_toIso (chosen total
representative), ofIso_eq_iff, nonempty_iff (preservation of the existing
Isomorphic relation), refl/trans/symm with unit, associativity and inverse
laws, and eq_of_apply_eq. The latter says two arrows from an admissible
interaction agreeing on one instance coincide: compose the first with
the inverse of the second and invoke the existing Lean theorem
Interaction.Iso.toFun_eq_self_of_fixes. In particular agreeing at one
boundary occurrence is enough, since positions are fixed.

The new file is reachable from the library root. No independent
symmetric interaction hom type, boundary functor, hom-set expansion
equivalence or generalized hiding theorem has been mechanised here.
The local execution environment has no Lean/Lake binary. Check CI on
the actual final branch SHA before reporting compilation; an absence
of runs is not a pass. This is a draft, not a merge recommendation.

## 2. Every finite group is realised by an ordinary interaction

Let G be a finite group and s_1,...,s_k a generating tuple, with k>=1
(identity/repeated generators allowed). Take an ordinary programme with
one indexed clause and k distinct internal heads b_i and one public head e:

    [b_1+(t), b_1-(t), ..., b_k+(t), b_k-(t), e+(t)]

where t is a fixed ground term. Hide/select the internal heads only.
Use one instance v_g per g in G, with the link on b_i from the positive
port at v_g to the negative port at v_(g s_i).

Every selected port is linked once because right multiplication by s_i
is bijective. The endpoint pairs are distinct (positions differ even
on a loop), and graph connectivity follows from generation. The
complementary ground arguments unify; identity substitution solves all
equations and is principal. Every selected occurrence is required by
the ordinary structural maximality rule, and it is linked. Thus the
presentation is admissible, solvable and complete, in particular accepted
by the existing ordinary calculus on these heads. The only residual
occurrences are the e ports, with unchanged ground arguments and labels.

An ordinary automorphism f preserves clause index and all positions.
Its action on the b_i links necessarily gives
    f(g s_i)=f(g) s_i.
As this also implies the equation with s_i^-1, generation gives
    f(g)=f(1)g.
Conversely each left translation preserves every link and position.
Composition of the translations is the multiplication of G.
Consequently the group of finite-domain arrows is G, and its action on
the public residual is regular, one free occurrence per vertex.
This is a direct proof, not an appeal to an arbitrary graph-realisation
theorem. Empty public boundary is also possible by removing the e port.

The order-16 groups C4 x C4 and Q8 x C2 can use the SAME one-clause
programme with three internal heads: generating tuples (a,b,1) and
(i,j,c), respectively. Both accepted classes have sixteen public e
occurrences with the same values and labels, but nonisomorphic regular
groups and equal permutation characters. Thus the earlier counterexample
symmetry types arise as individual summands of ordinary symmetric hiding,
not just as artificially supplied symmetric input groups.

## 3. The entire output is a family of transitive actions

For the one-clause programme above, every accepted presentation with n
instances must match all b_i ports. Each b_i matching determines a
permutation p_i of the n instances. Conversely any k-tuple of permutations
with transitive generated action gives such an accepted interaction.
Isomorphisms are simultaneous conjugations of the tuple (port positions
fixed). Equivalently this is the groupoid of nonempty finite transitive
sets for the free group F_k on k named generators, with equivariant
bijections. The public boundary functor is their underlying finite set.

For a stabiliser subgroup S of finite index in F_k, the corresponding
transitive set is F_k/S (choose left/right convention consistently);
its equivariant automorphism group is N_(F_k)(S)/S up to the conventional
opposite group identification. This follows by determining an equivariant
bijection from its value at the distinguished coset.
The Cayley cases are the normal subgroups given by kernels of
surjective homomorphisms F_k -> G.

This identifies the ordinary output, not just its special components.
In particular, the one-clause programme yields infinitely many classes:
take n>=1, a cyclic n-permutation for the first head, and identity
permutations on the other heads. So the two selected Cayley components
do not constitute two separately generated full states.

## 4. A general one-stage obstruction to isolating nontrivial symmetry

The current library already proves Execution.isTree_of_finiteClasses
(in Execution/Covers.lean) and Interaction.Iso.toFun_eq_self_of_isTree
(in Execution/Rigidity.lean). If the ordinary accepted class family
for a programme/selection is finite, every accepted interaction is a
tree, hence every finite-domain automorphism is identity.

Equivalently, any accepted class with nontrivial automorphism group
forces infinitely many accepted classes of that programme/selection.
The cover theorem supplies accepted covers of all degrees for a
non-bridge link, with distinct instance lengths. This applies to the
existing ordinary accepted interaction semantics, including structural
maximality. No new theorem that arbitrary iterated symmetric hiding
preserves that obstruction is asserted.

Thus a single nontrivial symmetric template cannot be the entire
one-stage groupoid-valued hiding output of an ordinary programme.
The regular-group counterexample is realised at the component level,
but an exact counterexample between two full ordinary-generated objects
with the same count profiles remains open. Selecting one component
or filtering by extra conditions would require an independently justified
operation; do not silently add it. The result also explains why finite
ordinary executions cannot alone motivate all the symmetry observations.

## 5. Finite check

Constructed the two order-16 Cayley graphs explicitly with the common
three-head programme. Each has 16 vertices, 48 links, 96 distinct
matched ports and 16 public ports. For every choice of the image of
the identity, independently propagated the graph-arrow equations along
generator edges. All 16 choices gave consistent bijections, exactly
the left translations; checked all 256 composition pairs per group.
Connectivity verified by the same propagation. These are combinatorial
graph checks, not Lean acceptance or MGU verification.

## 6. Next gates

1. Obtain actual Lean build and axiom/import-boundary check evidence
   for the finite-domain adapter; repair any elaboration failures.
2. Define finite boundary port maps and prove their extensional
   equivariance with existing occurrence/relabel lemmas.
3. Independently define symmetric template actions and staged arrows;
   prove the discrete embedding and expansion hom-set bijection.
4. Investigate whether whole ordinary-generated objects, not merely
   selected components, realise nonconjugate count-equivalent actions.
   The cover obstruction must be respected.

No changes to the original execution/hiding definitions, paper,
or public semantics. No HoTT conclusion. No claim that the previous
conditional mathematical notes are now formally verified.
