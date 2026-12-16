# Iterable symmetry-preserving hiding

Research issue #658; sequel to [groupoid-hiding.md](groupoid-hiding.md).
Mathematical development, not Lean-checked. The existing plain/enriched calculus
and its observations remain unchanged. The one-stage theorem is extended to
a closed domain, with explicit coherence and compression results.

## 1. The domain

Fix the term signature, labels and substitutions of the December 10 paper.
Use groupoids with sets of objects and arrows in an appropriate universe,
and finite automorphism groups. Finite sets below can be represented by
finite ordinals and bijections; no dependence on arbitrary functions outside
the valid indices is intended.

A symmetric enriched object X consists of:

* a small groupoid C of clause templates;
* a functor F : C -> FinBij (finite sets and bijections);
* for each c, an F(c)-indexed tuple of values v_c, modulo **joint variable
  renaming only**, and an F(c)-indexed family of labels l_c, each modulo
  **independent variable renaming**;
* an obligation set O of item variants, containing every label, with the
  existing condition that every value is an instance of its label.

For each arrow h : c -> d, F(h) transports v_c to v_d up to joint variable
renaming, and l_c to l_d pointwise. In particular the signs and head
symbols of literal ports are preserved. There is no additional quotient
of the value tuple by arbitrary permutations: only the port maps supplied
by arrows transport positions. Alpha-equivalence here is the paper's
variable renaming, not arbitrary mutual instantiation. Variables at
distinct uses of a template are scoped independently.

Obligations O are the entire label-plus-support set, rather than just support.
The original enriched object embeds using a discrete groupoid on its original
clause indices, ordinal ports for list positions, and O = labels union support.
The embedding does not identify equal clauses at distinct indices. The
original O can be represented by a support set containing all labels;
this is a representation change, not a change to completion.

The sum X + Y uses disjoint union of groupoids (tag the summands),
the corresponding port functors and data, and union of obligations.
X avoids A when its obligations contain no literal on A. This is the
paper's freeness condition because labels belong to O and W1 makes values
share their label's sign and head symbol.

A map of decorated groupoids consists of a functor on templates and natural
port bijections transporting values and labels in the above sense, with equal
obligations. An equivalence is such a map whose functor is an equivalence.
These are the only maps needed for the coherence claims; no functoriality on
arbitrary programme inclusions is asserted.

## 2. Interactions over symmetric objects

An interaction has a finite nonempty instance set V, a template c_v for
each instance, and an undirected matching L on the port set

    P = disjoint union_{v in V} F(c_v).

The underlying instance graph is connected, allowing loops and parallel
links. Admissibility on A reads complementary labels with head symbol in A,
as in the paper; solvability reads values, with independent variable scopes
for each v; completion requires every port on A whose label is complementary
to O to be linked. The port matching excludes self-links.

Write G_A(X) for the groupoid of accepted interactions. An arrow from D to D'
is an instance bijection f, together with template arrows h_v:c_v -> c'_{f(v)}
such that the induced port bijection (v,p) -> (f(v),F(h_v)(p)) carries L onto L'.
Identity, inverse and composition are componentwise with reindexing, as
in the preceding note. It is a groupoid without invoking expansion.

Acceptance is invariant under these maps: label complementarity and the
obligations are unchanged, and the equations are carried by an instance-wise
joint renaming of values. Local value renamings combine because instance
scopes are disjoint. Principal unifiers are transported by this renaming.
Hence residual values on the remaining ports are jointly alpha-equivalent
under the induced boundary map. This is the same MGU invariance as the
ordinary calculus, with the extra local equivariant maps explicitly allowed.

For an interaction D, put U(D)=P minus the endpoints of L. The assignments

    D -> U(D)
    (f,h) -> restriction of the port bijection to U(D)

are a functor G_A(X) -> FinBij. The residual tuple uses the MGU on the
remaining values; labels do not change. MGU choices give the same joint
alpha-class of this tuple (the finite first-order principal-unifier property
used in Definition 2.7 and Fact 2.15). No choice of a coherent literal
representative of every MGU is required. The existing W1 survives substitution.

The groupoid is essentially small in a suitable universe: use finite ordinal
instance sets if necessary. Each automorphism group is finite, since V is finite
and the local automorphism groups are finite (any nonempty hom-set between
isomorphic templates has the same finite size).

## 3. Hiding is closed on this domain

Define H_A(X) to have template groupoid G_A(X), port functor U, labelled
residual values and labels, and obligation set O(X). Equivariance was proved
in §2. In particular, H_A(X) is another symmetric enriched object.

This is the unskeletonised form of retaining each hidden class's full group
and boundary action. Choosing a skeleton recovers the first note's
construction: one template per hidden class, with its automorphism group.
No hidden graph is *required* in that skeleton, only the residual tuple,
labels, finite group and action, plus the retained obligations.

A useful invariant (private normality):

    If p is an A-labelled port of H_A(X),
    then no obligation in O(X) is complementary to its label.

Proof: p was unlinked in an A-complete interaction. Thus if W avoids A,
no link on A can occur in an interaction over H_A(X)+W, and no occurrence
with head in A is required. In particular selections B and B\A give the
same accepted interactions over H_A(X)+W when A ⊆ B. This concerns
eligible literals, not absence of symbols in the syntax.

For any decorated equivalence K:X -> Y, G_A(K) transports instance
templates, local arrows and link endpoints. It is fully faithful because
K is fully faithful and the port transports are bijections; it is essentially
surjective by choosing template preimages and transporting links.
Equations and completion are preserved and reflected by the decoration and
obligation conditions. The boundary transports are natural, so H_A(K)
is a decorated equivalence. This also applies to the inclusion of a
decorated skeleton.

## 4. Generalised hiding adequacy

**Theorem.** For symmetric enriched objects X,W, A ⊆ B and W avoiding A,
there is a decorated equivalence

    H_B(H_A(X) + W) ≃ H_B(X + W).

In particular, it is an equivalence of accepted-interaction groupoids
with an equivariant boundary bijection and labelled residual preservation,
not just equality after taking pi_0.

**Expansion.** An instance of an H_A(X)-template is an actual accepted
inner interaction D; replace it by that inner graph, with fresh tagged
vertices. A W-instance is unchanged. Outer links attach to the designated
unlinked inner ports. The combined links are a matching, and the connected
inner blocks and connected outer graph give connectivity. Labels, selected
symbols and obligations are preserved. On arrows flatten the outer
bijection and the inner arrows to a bijection of leaf instances with the
corresponding leaf-template arrows. The composite sends a leaf (v,u) to
(f(v),h_v(u)), with the local arrow supplied by h_v at u. Link transport
and composition are pointwise, so this is a functor with natural boundary
bijections.

**Solvability and residual.** Rename all leaf instance variables apart.
Write E for the disjoint union of equations internal to the blocks, Q for
the outer equations on their original free-port values. A blockwise
principal unifier u for E exists by independent scopes. The staged outer
equations are u(Q), up to a joint renaming per block (and identity on
W singletons). Fact 2.15 gives solvability of E union Q iff u(Q) is
solvable, and the composite principal unifier yields the same free-port
values. This proves residual compatibility independently of whether a
local group element has a unique variable renaming. The group elements
themselves are retained as arrows, not as substitutions.

**Completion.** Final free occurrences correspond bijectively to the
outer free occurrences; they have the same labels, and obligations are
O(X) union O(W) on both sides. Internal A-components were accepted,
and no outer link is on A by §3. Hence expansion preserves acceptance.

**Contraction.** In a direct accepted interaction, form the graph of A-links,
including isolated vertices. It decomposes into connected components;
W instances are isolated by freeness. Each X component is A-accepted:
its equations are a subset of the original equations; an unlinked port
on A required by O(X) would have been required by O(X) union O(W) in the
direct interaction. A port linked by a non-A link is not on A. This
proves completeness of the component. Contract each X component to an
H_A(X)-template with its actual free-port set, leave W singletons, and
retain the other links. Matching, connectivity, solvability and
completeness follow by the preceding arguments in reverse. Expansion
recovers the direct graph up to the canonical tagged-vertex bijection.

**Full faithfulness.** Every direct arrow preserves the X/W summand,
and preserves head symbols of ports, hence the A-link subgraph.
It therefore induces an outer bijection; its restriction to every X
component is an arrow of G_A(X), and its restriction to a W singleton
is the corresponding W-template arrow. These restrictions are exactly
the independent data of an outer arrow. The nonempty blocks partition
the vertex set, so both the vertex map and all local template arrows
are uniquely recovered. In particular a local arrow acting trivially on
ports is NOT discarded here. This proves a bijection on hom-sets.

The canonical comparison is an equivalence by essential surjectivity and
full faithfulness, and transports the boundary decorations and O. This
generalises the first note's theorem to inputs already carrying symmetries.
There is no public rigidity hypothesis.

## 5. Iterated hiding and coherence

For arbitrary selections A,D (not necessarily disjoint), private normality
gives G_D(H_A(X)) = G_{A union D}(H_A(X)): the extra A-ports are never
required or linkable. Apply §4 with W empty and B=A union D.

    m_{A,D}: H_D H_A(X) ≃ H_{A union D}(X).

This is a decorated equivalence, so it transports the *whole boundary
action*, including isotropy, not merely residual variants. Thus both orders
of hiding agree at this level, and H_A H_A ≃ H_A. H_empty(X) ≃ X since
connected interactions with no links have one instance, with its template
arrows and unchanged ports.

The equivalences m can be taken to be explicit flattening functors, not
abstract inverses chosen from class bijections. For three stages, there
are two composites

    H_C H_D H_A(X) -> H_{A union D union C}(X)

obtained by applying m first to the inner two or the outer two stages.
On objects both produce the same leaf instances, same transported
leaf-template values, and same union of the three layers of links.
Their difference is solely the bracketing of tags ((v,u),w) versus
(v,(u,w)). The canonical bijection preserving each triple of tags
is a graph isomorphism with identity local leaf arrows. It is natural:
each composite arrow acts by the same successive local maps on the
three tags and by the same leaf-template arrows. It preserves boundary
ports and their decorations. This gives a specified comparison natural
isomorphism, not just an existence assertion.

For four stages, both paths in the pentagon of reassociations preserve
the four tags in their original order and use identity local leaf arrows.
They are the same bijection and the same arrow. The singleton
identifications give the unit triangles by the same argument.
These proofs are valid for unskeletonised decorated groupoids using
finite tagged sets; finite-ordinal encodings transport the comparisons
via their enumeration bijections. This proves associativity coherence
for successive hiding. It does not assert a full traced monoidal category,
a category of interfaces with units, or coherence of additional
independently chosen skeletal representatives without transporting the
comparison isomorphisms.

Since H_A on decorated maps applies to templates and arrows, the
flattening comparisons are natural with respect to decorated equivalences
by the same tag calculation (up to the given natural port transports).
If an implementation selects representatives, carry these comparisons
along equivalences to and from the unskeletonised construction; do not
demand literal equality of arbitrary MGU representatives or lists.

**Composition with contexts.** If Z avoids A, the A-accepted interactions
of X+Z are exactly those over X and the singleton instances of Z (no
A-link can meet Z and no A-obligation comes from Z). Thus

    H_A(X+Z) ≃ H_A(X)+Z.

Together with m, this gives the same separation hypotheses as Theorem
6.22(v), but now at the level of decorated groupoids without rigidity:
for disjoint A,D, Z avoiding A and X avoiding D,

    H_D(H_A(X+Y)+Z) ≃ H_A(X+H_D(Y+Z)).

Both flatten to H_{A union D}(X+Y+Z). This is associativity of the
specified hiding-composition, not a proof of categorical identities.

## 6. Exact compression for class counting

For a decorated template groupoid C with port functor F, define Eff(C)
to have the same objects, and

    Hom_Eff(c,d) = image(Hom_C(c,d) -> Bij(F(c), F(d))).

The composition is composition of bijections; it is well-defined by
functoriality of F. It is a groupoid, and all decorations descend. The
quotient Q:C -> Eff(C) is the identity on objects and full (not generally
faithful). It does not identify distinct isomorphism classes, even when
their residuals happen to be equal. In a skeleton this simply replaces
each local group by its image as a subgroup of the port permutations.

**Theorem (count compression).** G_A(Q) is identity on interaction
objects and full: an effective local arrow lifts independently at each
instance, and the matching condition sees only its port bijection.
The lifted arrow preserves acceptance because the interaction objects and
obligations did not change. Hence it is bijective on pi_0, preserving
each residual variant. Moreover the images of the two boundary functors
on any hom-set are identical, so there is a canonical decorated
isomorphism

    Eff(H_A(X)) ≅ Eff(H_A(Eff(X))).

Eff commutes with disjoint sum, since the template groupoids are disjoint.
By induction it is therefore safe for class counting to effectivise at
every stage, before or after any sum and hiding. This proves the earlier
compression conjecture for arbitrary symmetric inputs under the stated
observation. It also preserves set observations. It does NOT preserve
weighted groupoid cardinality or full isotropy.

For example, an admissible symmetric input template with ports
[c+,c+,t] can carry C2 swapping its first two positions while fixing t.
Add [c-] as a different template with trivial group. An interaction
with two copies of the cap, one at each c+ port, has a C2 automorphism
swapping caps and fixing the remaining t. It has nonempty boundary and
nontrivial invisible isotropy. Thus faithfulness of the boundary action
fails for arbitrary symmetric inputs, even when their template actions
are individually faithful.

## 7. A stronger invariant for the original calculus

Call a decorated groupoid locally free when every automorphism fixing
any one of its ports is the identity. This condition is vacuous for
empty-port templates.

**Lemma.** H_A preserves local freeness.

Proof: if an automorphism of an accepted interaction fixes a boundary
port, it fixes that instance and its local template automorphism fixes
a port. By local freeness the local arrow is identity and all ports of
that instance are fixed. A linked port has a unique partner, so the
automorphism fixes the neighbouring instance and its partner port.
Local freeness again fixes its local arrow. Connectedness propagates
to all vertices, and the entire arrow is identity. The same proof works
if the fixed port was linked, rather than a boundary port. A singleton
empty-port block has no such port, so it is not a counterexample.

Disjoint sums preserve local freeness, and discrete template groupoids
are locally free. Consequently every symmetric object generated from
the original calculus by sums and iterated hiding is locally free.
The previous note's boundary faithfulness extends to **this generated
subclass**, not all symmetric objects. In particular the full group of
an open residual is recoverable as its boundary permutation subgroup.
Closed residuals may have nontrivial groups acting on the empty set;
keep them for full groupoid semantics, or discard their isotropy for
class counting by §6. This is a substantially sharper compression
statement than preserving internal graphs.

## 8. Finite test of repeated hiding

Use n copies of [b+,b-,e+,f+] in a b-cycle; each e port receives one of two
distinct marker templates, each f port independently receives one of two
distinct marker templates. For fixed n the cap choices are pairs (x,y) of
binary cyclic words. Direct equivalence is diagonal rotation by C_n.
First hiding b and then e yields a representative x modulo C_n and the
remaining symmetry Stab(x); hiding f uses that stabiliser. The reverse
order exchanges x and y.

Independently enumerate all pairs and direct rotation orbits, then enumerate
staged representatives of x and y modulo the stabiliser of x. Compare the
canonical direct orbit keys AND the stabiliser orders for each orbit.
Both staging orders agree in all 12 runs (n=2..7, two orders each);
21,840 raw word pairs were examined in the direct enumeration. There
are 3,356 direct orbits across those lengths (6,712 staged orbit records
compared). The finite test is a combinatorial regression, not a test of
unification or the Lean implementation.

| n | direct orbits | stabiliser orders and frequencies |
|---:|---:|---|
| 2 | 10 | 1:6, 2:4 |
| 3 | 24 | 1:20, 3:4 |
| 4 | 70 | 1:60, 2:6, 4:4 |
| 5 | 208 | 1:204, 5:4 |
| 6 | 700 | 1:670, 2:20, 3:6, 6:4 |
| 7 | 2344 | 1:2340, 7:4 |

Reproduce with Node (the test was executed as equivalent JavaScript):

~~~js
const rot = (w,j) => w.slice(j)+w.slice(0,j);
for (let n=2;n<=7;n++) {
  const J=Array.from({length:n},(_,j)=>j);
  const W=Array.from({length:2**n},(_,i)=>i.toString(2).padStart(n,"0"));
  const can=(x,y)=>J.map(j=>rot(x,j)+"|"+rot(y,j)).sort()[0];
  const direct=new Map();
  for(const x of W) for(const y of W)
    direct.set(can(x,y),J.filter(j=>rot(x,j)===x&&rot(y,j)===y).length);
  for(const reverse of [false,true]) {
    const staged=new Map();
    for(const x of W.filter(x=>x===J.map(j=>rot(x,j)).sort()[0])) {
      const K=J.filter(j=>rot(x,j)===x);
      for(const y of W.filter(y=>y===K.map(j=>rot(y,j)).sort()[0])) {
        const k=reverse?can(y,x):can(x,y);
        if(staged.has(k)) throw Error("duplicate");
        staged.set(k,K.filter(j=>rot(y,j)===y).length);
      }
    }
    if(staged.size!==direct.size ||
       [...direct].some(([k,g])=>staged.get(k)!==g)) throw Error("mismatch");
  }
  console.log(n,direct.size);
}
~~~

## 9. Status and next gate

Mathematical results here: a domain closed under H; generalised
one-stage equivalence; explicit associativity coherence and unit
comparisons of hiding; effective-action compression for all iterated
class counts; local freeness of all objects generated from the original
calculus. The proof uses the existing first-order principal-unifier
factorisation and the same acceptance arguments as ordinary hiding,
now with equivariant boundary tuples.

The new categorical objects, hom sets, functors, coherence and compression
are not Lean-checked. The finite regression is separate evidence.
No decision has been made to change the current library's public API or
paper, or add mathlib. A mechanisation should first define finite-domain
arrows and labelled finite boundary transports; check equivalence of
discrete inputs to the current Interaction.Iso/EnrichedExecution quotient;
then formalise symmetric interactions, generalised expansion and the
compression theorem. The next independent mathematical question is
whether a typed interface discipline with true identity morphisms exists;
the present results supply composition and coherent hiding, not identities
or trace. In particular the old count-context equivalence on ordinary
enriched objects is still not shown to be a congruence for old hiding.
