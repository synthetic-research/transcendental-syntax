# Separating Boolean poles and scalar translations

Research #658; follows [observational-readout.md](observational-readout.md).
Mathematical results conditional on the proposed typed symmetric calculus,
not Lean-checked. No changes to the library or manuscript.

## 1. Scalar reduction and known algebraic context

Work in the countable-skeleton fragment with finite isotropy, a countable
term signature, canonical obligations and finite interface port sets.
Scalar equivalence retains the entire decorated template groupoid.
Every scalar decomposes into connected decorated types. Let T be their
set of equivalence classes. Each type has a finite group acting on a
finite term-port set, with the specified value and label decorations.
T is countable. The scalar monoid is isomorphic to

    S = (N union {infinity})^T

under pointwise cardinal addition (infinity means countably infinite).
Every such vector is realised by a countable family of components,
and decorated equivalence is exactly equality of the vectors. Composition
at the empty interface is disjoint union. This description counts by
FULL connected decorated type, not merely by residual clause variant,
and uses a universe of groupoids allowing these countable families.

For P subset S define s ~_P t iff for every u in S,
s+u belongs to P iff t+u belongs to P. This is the syntactic congruence
of P on a commutative monoid: it is the largest monoid congruence saturating
P (use the identity translation and closure under extra translations).
A subset with equality as syntactic congruence is conventionally called
disjunctive; see e.g. "On the Syntactic Monoids Associated with a Class
of Synchronized Codes", https://pmc.ncbi.nlm.nih.gov/articles/PMC3886586/
and Adamek et al., "A Categorical Approach to Syntactic Monoids",
https://lmcs.episciences.org/4505. We use the equivalent descriptive
term translation-separating. This algebraic concept is established;
the specific scalar monoid and following applications are the subject here.

Necessary for full Boolean separation on any fixed scalar domain is
translation separation at I: scalar tests do nothing but add.
Sufficient across interfaces, given the earlier fresh-marker readout:
if p and p' are inequivalent, the readout scalars s=T_A p and t=T_A p'
differ. Choose u separating their translations. The typed test T_A+u
has exactly the result s+u or t+u by disconnectedness of scalar templates.
For arbitrary morphisms use the readout sandwich Q_B f P_A and append
u to Q_B. This proves separation by the same uniform pole in the common
extended signature. It is not separation of arbitrary states over a
fixed signature: the previous universal absorber counterexample stands.

## 2. Exact criterion for uniform coordinate poles

Let D subset N union {infinity}, containing 0 and infinity, and define

    P_D = {s | for every tau in T, s_tau in D}.

Assume T nonempty. Then P_D is translation-separating iff the finite
characteristic sequence of D is NOT eventually periodic:
there do not exist N>=0,d>=1 with chi(n)=chi(n+d) for every n>=N.

Proof: on a single finite coordinate, equality of all translates of
m<n is exactly d=n-m periodicity from m onwards. If the finite
sequence is not eventually periodic, every distinct finite pair is
separated by some finite k. Infinity is always accepted, while
aperiodicity implies arbitrarily large rejected finite values, so
any finite/infinite pair is also separated by some finite k.
For unequal scalar vectors choose a differing coordinate tau and
such a k. At all other coordinates pad with infinity (or any padding
making the selected vector acceptable); this is a legal countable
scalar since T is countable. The chosen coordinate separates the
results. Conversely, an eventually periodic tail gives two different
one-type vectors with identical translates in that coordinate and
all other coordinates identical; even arbitrary padding cannot
distinguish them. This proves the criterion.

Example: D consists of the perfect squares (including zero) and infinity.
It is not eventually periodic: for any positive d and tail start N,
choose a large square j^2>=N with 2j+1>d; j^2+d is not a square.
Hence a single uniform square-multiplicity pole separates full
decorated scalars. Via the previous readout this yields Boolean
separation of typed states and morphisms, with fresh markers and
possibly countably infinite padding. The same rule is used in every
finite extension of the signature. No type enumeration or arbitrary
family of Boolean predicates is built into the pole.

This is a constructive mathematical existence result in the sense
of a specified predicate and separating witnesses, not a decision
algorithm for equality of arbitrary infinite programmes. It inspects
the full connected decorated type, including isotropy. Square counts
have no demonstrated logical or computational correctness motivation.

## 3. Finite padding: exact limitation

For the square pole define Bad(s) = {tau | s_tau not in D}.
A finite scalar padding can make s accepted iff Bad(s) is finite:
each finite nonsquare can be raised to a square, and finite padding
changes only finitely many coordinates. Thus all scalars with
infinitely many bad coordinates are indistinguishable by finite
translations (all reject).

Any two distinct scalars with finite bad sets are separated by finite
padding: choose a differing coordinate and a finite shift that makes
one acceptable and the other unacceptable there. Repair the other
bad coordinates of the accepted vector with finite padding.
A finite-bad scalar also separates from an infinite-bad scalar by
some finite repair. This characterises the kernel of the square
pole with finite padding exactly: all finite-bad vectors are
individual classes, the infinite-bad vectors form one class.

In particular finite template families are separated by finite tests
after readout. Do not claim finite families form a compact subcategory:
composition/feedback can produce infinitely many classes even from
finite inputs.

## 4. A finite-reference pole without square arithmetic

Use the preceding provenance construction with an additional reserved
grade in (N,+,0), independent of any existing grades. Data and readout
leaves carry grade 0 in this coordinate. A reference scalar has grade
1 on each of its template components. Define one fixed pole P_ref on
graded scalars as follows:

* no component has reserved grade >=2;
* the grade-1 components form a nonempty finite family of r components
  of a SINGLE connected decorated type tau, forgetting only this
  reserved grade (retain all other grades);
* the number of grade-0 components of type tau is exactly r-1.

This is a fixed Boolean equality check, not a family of poles.
All grade-0 types other than tau are irrelevant to the check.
For unequal grade-zero scalars s,t in the countable fragment, choose
a differing type tau. At least one of the two counts is finite m.
Add exactly m+1 copies of tau as grade-1 isolated references.
The scalar with multiplicity m passes, the other fails. This uses a
finite reference family, even when the original scalars have infinitely
many components. A reference may have finite local isotropy and a
finite port action; a general symmetric reference is allowed, not
necessarily a discrete clause. The extra 1 encodes the zero query.

Hence the same finite readout test plus a finite reference separates
every pair of inequivalent grade-zero typed states (and sandwiches
separate morphisms) in a common fresh signature extension. In
particular, infinite scalar padding of unrelated types does not
interfere. The pole is not claimed to separate arbitrary grade-1
or mixed-grade input objects; freshness of the reserved query grade
is a domain restriction. It is a comparison protocol, not yet a
correctness criterion arising without a specified type classifier.
It does not solve fixed-signature readout absorption when readout
results themselves are indistinguishable. Provenance cannot recover
information not retained by the readout.

## 5. Logical consequences and limits

For any pole on a fixed category, equality of singleton polars is
equivalent to equality of singleton biorthogonal closures (triple
orthogonal law). Thus either separating construction embeds the
tested source domain injectively into its behaviour lattice by
p -> {p}^{perp perp}, allowing the common extension and, for P_ref,
the zero-query-grade restriction. This is injectivity, not a claim
that all behaviours are principal, that logical connectives recover
the syntax, or that proofs are fully complete.

For the square pole on the scalar monoid one can describe the order
of singleton polars exactly:

    s^perp subset t^perp
      iff for every tau, t_tau = s_tau or t_tau = infinity.

Sufficiency: infinity is always accepted. Necessity: if some coordinate
has two distinct finite counts, choose a sufficiently large square
for s and a nonsquare for t, irrespective of the order of the counts
(choose j with both adjacent square gaps exceeding their difference).
If s_tau=infinity and t_tau finite, choose a shift rejecting t.
Pad all other coordinates to infinity so s passes. Therefore the
singleton closure of s consists exactly of vectors obtained by
saturating any subset of its finite coordinates to infinity.
In particular every nonempty behaviour contains the universal scalar
U with all counts infinity; indeed U passes every scalar test and
belongs to the bottom behaviour too, and bottom={U} on scalars.
The full proof follows since the only scalar passing every test
is U (any finite coordinate can be made nonsquare).
This illustrates that separation does not remove the earlier
unrelated-scalar correctness problem.

No predicate factoring through a finite monoid quotient can separate
this infinite scalar monoid: equal quotient images remain equal
under every translation. In particular finite-state or eventually
periodic uniform-coordinate numerical checks fail. A count-only pole
ignores different scalar decorations with equal total counts, regardless
of padding. The square and reference poles avoid these failures by
explicitly reading full connected decorated types. They do not explain
why those types should count as intrinsic mathematical meanings.

## 6. Finite regression

Enumerated 182 ordered distinct pairs in {0,...,12,infinity} and
7,750 unordered distinct vectors in {0,1,2,3,infinity}^3.
For the former searched a finite shift separating square membership
(max observed shift 11); for vectors selected a differing coordinate,
used its separating shift, and padded all other coordinates to
infinity. Independently compared finite-reference queries at the
finite count of a differing coordinate. All passed. These are
finite scalar arithmetic tests, not Lean, unification or graph tests.

Reproduction (JavaScript):

~~~js
const D=n=>n===Infinity||Number.isInteger(Math.sqrt(n));
const vals=[...Array.from({length:13},(_,i)=>i),Infinity];
const shift=(a,b)=>{let k=0;while(D(a+k)===D(b+k))k++;return k;};
for(const a of vals)for(const b of vals)if(a!==b){
  const k=shift(a,b), m=Number.isFinite(a)?a:b;
  if(D(a+k)===D(b+k)||(a===m)===(b===m))throw Error("pair");
}
const V=[0,1,2,3,Infinity];
const W=V.flatMap(a=>V.flatMap(b=>V.map(c=>[a,b,c])));
for(let i=0;i<W.length;i++)for(let j=i+1;j<W.length;j++){
  const x=W[i],y=W[j],l=x.findIndex((a,k)=>a!==y[k]);
  const n=shift(x[l],y[l]);
  const [s,t]=D(x[l]+n)?[x,y]:[y,x];
  const p=s.map((_,k)=>k===l?n:Infinity);
  if(!s.every((a,k)=>D(a+p[k]))||t.every((a,k)=>D(a+p[k])))
    throw Error("vector");
  const m=Number.isFinite(x[l])?x[l]:y[l];
  if((x[l]===m)===(y[l]===m))throw Error("reference");
}
~~~

## 7. Research decision

The existence of a single separating Boolean pole is now a mathematical
result with stated assumptions, not an open existence conjecture on
this fragment. The unresolved problem is an intrinsically motivated
pole whose observations do not presuppose the full decorated type
classifier. Avoid treating a syntactic equality oracle embedded in
a pole as a reconstruction of logic. Investigate which connected
types can be classified by unification/matching tests themselves,
or identify a weaker logical equivalence that should deliberately
forget some of this information. Before additional foundations,
formalise and review the accumulated groupoid/typed constructions.
No new Lean declarations, builds, or novelty claim.
