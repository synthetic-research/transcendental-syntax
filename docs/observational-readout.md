# Observational reconstruction by boundary readout

Research #658; follows participation-provenance.md.
Mathematical results conditional on the typed symmetric enriched calculus
developed in #659. No new Lean verification.

## Domain and observation

Use the typed generic-label interfaces with canonical obligations, as
specified in the #659 discussion. Template groupoids have finite isotropy
and finite port sets, including term ports. Values are joint alpha-classes;
labels are independent alpha-classes, with each value an instance of its
label. A scalar observation here is the *entire decorated scalar groupoid*
up to equivalence, including finite residual port sets, value tuples,
labels and their action on arrows. It is not a set of residual variants,
a cardinality, or a predicate of acceptance.

All equivalences compare objects with the same declared interface.
A common conservative extension of the term signature is allowed:
adjoin finitely many fresh constants, leaving literal heads unchanged.
Old values and labels contain none of these constants. Old unification
problems have the same solvability and principal residual variants:
solved forms use only the original constructors and symbols.
For a pair of objects already avoiding a set of reserved marker constants,
no extension is needed. A fixed signature without freshness is treated
separately below.

## 1. One readout test reconstructs a state

For each a in the finite interface A choose a distinct fresh constant k_a.
The test T_A:A->I has one discrete template per a:

    [a-(x), (k_a,x)].

The literal label is generic; the term label is (k_a,z) with z local
to that label. Values share the variable x. Term markers are pairs in
the original term grammar. All obligations are canonical, including
all inert term variants. The test has no isolated scalar template.

For p:I->A, every accepted connected interaction in T_A o p contains
exactly one p instance and one cap leaf at each of its literal ports.
Indeed every p literal and every cap input is required; each cap has
one selected port, so it cannot connect two p instances. A cap-only
component is impossible. Port-free p instances give singletons, and
an empty p has no accepted interactions. This uses typed declared
obligations, not merely maximality in the unrestricted calculus.

The equations set fresh cap variables to the original arguments. They
impose no constraints on p, and the principal residual value tuple is
the original tuple with each a+(t) replaced by (k_a,t); the corresponding
label becomes (k_a,z). Original term ports and their labels are retained.

More precisely define R_A(p) with the same template groupoid and finite
port functor as p and the indicated replacement of decorations. It is
a scalar with canonical inert obligations. There is a decorated equivalence

    T_A o p ~= R_A(p).

On objects choose the star expansion for each template, with one
canonically indexed leaf per literal occurrence. An original template
arrow extends uniquely to the cap leaves, since the channel is preserved
and each leaf has trivial isotropy. Conversely every star arrow restricts
to an original template arrow, and is determined by it. This establishes
full faithfulness and essential surjectivity including template isotropy
acting trivially on ports, arbitrary port symmetries and empty clauses.
The residual port bijection matches original literal ports to leaf term
ports, original term ports to themselves; it is natural on arrows.
Existing provenance grades on p are unchanged if caps have grade zero.

Decoding: a term port of the form (k_a,t) with label (k_a,z) is restored
to a+(t) with generic label; all other ports remain term ports. Freshness
of k_a in BOTH original values and labels makes the identification
unambiguous and invariant under alpha-renaming. The same variable
renaming decodes the entire tuple, so correlations between literal
arguments and term ports are recovered, not merely marginal values.
Original template arrows are retained; the natural port bijection
of any decorated equivalence between encoded objects respects decoding.
Restore canonical obligations O(I,A). Thus R_A reflects equivalence.

**Theorem (readout separation).** For any typed states p,p' on A,
choose common fresh markers (extend the signature if necessary).
Then p ~= p' iff T_A o p ~= T_A o p' as decorated scalars.
Equivalently, equality of all full scalar test observations, allowing
finite fresh signature extensions, is exactly decorated equivalence.
One common readout test suffices; it depends on A and the fresh
marker names, not on the internal template graphs.

This is a reconstruction of the current enriched representation,
not of pre-hiding graphs or causal histories previously discarded.

## 2. The same result for arbitrary morphisms

For f:A->B choose distinct fresh markers k_(in,a), k_(out,b).
P_A:I->A has one discrete [a+(x),(k_(in,a),x)] per a.
Q_B:B->I has one discrete [b-(x),(k_(out,b),x)] per b.
Rename interface copies as in typed composition; all marker leaves
are neutral if grades are retained.

Flatten Q_B o f o P_A. Every connected accepted interaction consists
of exactly one f instance with a rigid leaf at every input and output
literal port. No other edges exist: each leaf has one selected port,
and all selected ports are required. The same unification, arrow
extension and boundary decoding arguments prove a decorated equivalence
to the scalar encoding R_(A,B)(f), replacing signed literal ports by
the respective tagged terms, retaining all original term ports.
The marker names distinguish polarity and channel even when arguments
are identical or a channel name is reused in separate interface copies.

Consequently, for common fresh markers,

    f ~= g  iff  Q_B o f o P_A ~= Q_B o g o P_A.

Full scalar sandwich observations over fresh extensions separate
every typed morphism. This is an exact observational-completeness result
relative to decorated equivalence. It supplies no decidability algorithm
for comparing arbitrary small (possibly infinite) groupoids, and no
claim of logical full completeness or dependent type theory.

## 3. Mixed observation loses exactly the isolated scalar templates

For states p:I->A write p_live for the full union of template components
having at least one literal port; keep the same canonical obligations.
All other components are scalar templates. Under any binary typed test,
a port-free p template can appear only alone in a connected interaction,
so never contributes to the mixed (both sources) subgroupoid. Deleting
these templates cannot change completion of other components because
the canonical obligation set remains unchanged.

Conversely apply the readout test and mark all original state templates
P and all cap templates Q freshly and persistently. The mixed subgroupoid
is exactly R_A(p_live) up to decorated equivalence; a p template with at
least one literal must have a cap leaf, and a port-free template cannot.
It follows that, allowing fresh markers, equality of all full mixed
scalar observations is equivalent to p_live ~= p'_live.

Thus ignoring scalar padding is not free: it intentionally forgets
every isolated scalar component. This is an exact kernel description,
not a claim that mixed observations recover the whole state. In
particular at A=I the live part is empty and all states are mixed-equivalent.

## 4. Effective boundary observations

Use Eff from iterable-groupoid-hiding.md: retain objects and replace
hom-sets by their images under the finite port functor. It retains
all template isomorphism classes, but forgets invisible isotropy.
The port map of readout is a natural bijection, so

    Eff(R_A(p)) ~= R_A(Eff(p))

and similarly for the sandwich. Decoding reflects equivalence on
effective decorated groupoids. The earlier full/identity-on-objects
lifting argument for Eff shows that all typed compositions, with
normalisation of obligations, preserve equality up to Eff. Thus
equality of all effective scalar observations (still retaining residual
port actions) is exactly equivalence after Eff; one readout suffices.
The converse follows by applying the effective quotient to any
decorated equivalence of the effective inputs, and using the fact that
effectivisation commutes with hiding up to effectivisation.

This also gives a strict limitation for all class-count observations,
even counts by residual and by additive grade. Compare one scalar
template [ ] with trivial group to one scalar template [ ] with C2
acting trivially on its empty port set, with the same grade. They are
not equivalent as groupoids but have isomorphic effective objects.
No test/context built using sum, hiding, typed composition, tensor or
feedback can distinguish them by counts or sets, even after fresh
extension. In the general symmetric domain the same phenomenon can
occur with nonempty boundaries (a trivially acting kernel). In the
locally free domain open templates have faithful action, but the
closed scalar example still applies; no assertion is made that this
particular scalar can be generated alone by hiding a discrete programme.
This does not characterise the kernel of count-only observations:
effective equality is sufficient, not asserted necessary.

## 5. Fixed-signature obstruction: infinite scalar absorption

Freshness is not merely a proof convenience. In the countable fragment
with a fixed countable signature, countable template skeletons and finite
isotropy, there is a counterexample to unmarked full scalar separation.

A connected decorated scalar type is determined up to equivalence by
one finite group, its action on a finite residual port set, and the
finite tuple of term values and labels (modulo the stated renamings).
There are countably many such types: finite group tables, finite
permutations and finite terms over a countable signature/variable set
are all countably enumerable. Let U be the scalar with countably many
disjoint copies of each such type, using the canonical inert obligations.
It is a legitimate countable-skeleton object. For every scalar s in
the same fragment, U+s ~= U: for each connected type the number of
components remains countably infinite, and componentwise equivalences
combine to a decorated equivalence (using choice).

View U as a state on a declared one-channel interface A, with no
literal ports and canonical O(I,A). Compare p=U and p'=U+[a+(t)],
where t is a ground term. They are not decorated-equivalent (p has no
literal-bearing template). Yet for every fixed-signature typed test q,
q o p and q o p' are each U plus some scalar in the countable fragment.
The U templates are isolated and contribute unchanged. Finite
interactions over countable skeletons have a countable skeleton, and
their automorphism groups are finite, so absorption applies. Therefore

    q o p ~= U ~= q o p'

for ALL such q, even for full decorated scalar observation. This
counterexample is in the general symmetric category, not asserted
in the subcategory generated from discrete programmes. It uses unmarked
observation, no fresh signature extension, and infinite scalar padding.
It does not contradict readout separation: fresh marker terms are
outside the fixed original U, and mixed observations ignore U.

## 6. Finite regression and limits

Enumerated 1,746 star assignment/group cases for 0..5 ports, two signed
channel tags, trivial or full channel-preserving central permutation
group, and all same-channel leaf assignments. Checked 39,958 central
automorphism extensions for uniqueness and decoded 8,332 emitted
marker ports. All passed. This is a combinatorial regression on stars,
not a Lean check or an independent test of general MGU behaviour.
The mathematical proof uses the fresh-variable unit equations.

Decisions: retain the entire decorated scalar (not just unlabelled
groupoid equivalence), use a common finite conservative extension when
necessary, and do not equate fresh recolouring with persistent marking.
The new result identifies an observational semantics for the typed
symmetric domain: full readout is separating, effective readout
separates up to invisible isotropy, and mixed readout separates the
live part. It does not identify a single intrinsic Boolean pole or
show that arbitrary logical behaviours distinguish all morphisms.
A later task is whether a family of Boolean poles can encode these
observations naturally, or whether one pole with sufficiently expressive
tests can do so in a useful restricted fragment. The theorem is not
a novelty claim relative to other testing/readout semantics.
No Lean code, paper or public API changes.
