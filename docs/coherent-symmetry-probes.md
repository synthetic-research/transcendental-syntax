# Coherent symmetry probes and relative reconstruction

Research #658; follows character-equivalence.md. Mathematical proofs
conditional on the proposed symmetric typed calculus; no Lean verification.
We distinguish new observations on actual arrows from ordinary execution.

## 1. Marks as framed interaction observations

For the homogeneous state p_G with d identical ground ports and G<=P=S_d,
take the previous q_K cap (K<=P). Restrict to one source and one test
instance using grades. Presentations are bijections x from source ports
to test ports, i.e. P. Arrows (g,k) act by x -> k x g^-1, retaining both
local groups. The action groupoid D=(G x K) acting on P comes with a
projection pi:D -> BK given by the test arrow k.

Define a *coherent framed K-probe*:
objects (x,sigma), where sigma:K -> Aut_D(x) is a homomorphism with
pi sigma=id_K. Arrows (g,1):x->y conjugate sigma to the target lift.
Only test-identity arrows are allowed; this retains the test frame,
rather than quotienting it by K a second time.

For faithful G<=P, the lift of k must be (x^-1 k x,k). Therefore
a lift exists iff x^-1 K x<=G, and is unique when it exists.
The G-action on matching bijections is free. Hence the probe groupoid
is equivalent to the discrete set (P/G)^K, and its class count is

    m_G(K)=|(P/G)^K|.

This obtains a Burnside mark as an interaction observation using the
ordinary accepted matching set, its arrows, projection to a labelled
test group, and a new simultaneous lift condition. It does not ask
whether G and K are conjugate; it checks compatible automorphisms.
It is NOT an operation of the old unification/matching calculus,
as the preceding Gassmann no-go theorem shows.

For K cyclic, the mark is the old permutation character at a generator.
For all K, marks separate subgroups up to conjugacy: m_G(K)>0 iff K
is conjugate into G. If marks agree for G,H, use K=G and K=H to get
both inclusions up to conjugacy and then equality of orders. In fact
two probes suffice to distinguish a given pair, with one probe enough
when |G|=|H| and they are nonconjugate. This is a special case of the
standard table-of-marks theorem for arbitrary finite P-sets:
https://gap-system.github.io/gap/doc/ref/chap70_mj.html .
For finite unions of transitive P-sets all marks recover the orbit
multiplicities by triangular subtraction in descending subgroup order.
The established Burnside theory is not a novelty claim.

For the 16-port G=C4 x C4, H=Q8 x C2 pair, use K=G.
m_G(G)=|N_P(G)|/|G|>0, m_H(G)=0.
In the regular action the normalizer is the holomorph, so the first
value is |Aut(G)|=|GL_2(Z/4)|=16*6=96.
The second is zero since H is nonabelian of the same order.
This separates them with a single existence observation on coherent
lifts. Earlier ordinary counts cannot.

## 2. Coherent execution and staged hiding

For any finite probe group K and accepted interaction groupoid D,
define D^[K]=Fun(BK,D). Objects are (delta,rho), rho:K->Aut(delta),
arrows conjugate the chosen actions. This is a groupoid with boundary
functor inherited from D; the action on the boundary can also be
recorded explicitly. Precomposition changes the probe group.

There is an independent combinatorial description using the existing
outer/local arrow definition. For each k in K, specify an instance
permutation f_k and local template arrows h_(k,v) from c_v to
c_(f_k(v)), transporting the matching to itself. Require
    f_1=id, h_(1,v)=id,
    f_(kl)=f_k f_l,
    h_(kl,v)=h_(k,f_l(v)) h_(l,v).
This is exactly an action of K on the accepted presentation.
Equivariant arrows intertwine both the instance and local actions.
These are finite arrow/equation checks for a finite presentation and
finite K (assuming finite local hom-set data). They introduce no new
term equations or acceptance rule.

The previous expansion E:S->D is an equivalence, and hence induces
    Fun(BK,S) ~= Fun(BK,D).
Proof: full faithfulness lifts all component arrows of a natural
transformation uniquely; essential surjectivity chooses an isomorphic
preimage of the single object and transports each automorphism by
full faithfulness. The group laws lift because E is faithful.
Concretely, a flat K-action maps the A-components to A-components
since it preserves head symbols and summand tags. Restriction recovers
the outer f_k and each block arrow h_(k,v). Conversely the independent
staged action data flatten to the flat action. The same pointwise
composition law ensures these constructions are inverse up to
isomorphism. Residual port transports intertwine the K-actions.
Reassociation comparisons for multi-stage hiding lift by applying
Fun(BK,-); the earlier pentagon holds on equivariant arrows as well.

Framed probes with a specified boundary action also transport along
these equivalences: transport the boundary frame by the natural port
bijection, lift the action along the fully faithful equivalence,
and preserve the condition that arrows respect the chosen frame.
For the q_K probe, one may track the test summand and its unique
instance using the use grade and retain the projection pi; do not
erase pi before taking the lift fibre. If earlier hiding retains only
ordinary residuals, the projection may already be lost. Equivariance
of boundary decorations alone does not promise retention of arbitrary
internal source projections.

**Obstruction to naive local marking.** One cannot calculate the
global action by giving each input template an independent K-action
and hiding as usual: K may permute instances and even whole blocks.
Example: the discrete template [b+,b-] on a single head, hide b,
restrict to exactly two instances. The connected directed two-cycle
has automorphism C2. For K=C2, its action groupoid has two components
(trivial and nontrivial actions), each with isotropy C2.
At the discrete input template there is only a trivial action.
Local-only marking therefore misses the swapping action. Retain the
outer action and cocycle, not just fixed local templates.
We have coherent observations after hiding and coherent staged
execution with that extra action data, not an equation saying that
Fun(BK,-) commutes with hiding applied to input templates.

## 3. Beyond faithful actions: relative homomorphism probes

A connected template with fixed underlying decorated port tuple D
is described by a finite group G and a homomorphism alpha:G->P,
where P is the finite group of port permutations preserving D
(values modulo JOINT alpha-renaming, labels independently).
Allow alpha to have a kernel. Two such objects over D are equivalent
iff there is a group isomorphism and conjugation by a member of P
intertwining the actions. This follows directly from decorated
groupoid equivalence. Fix a representative tuple D only for defining
the probe; its group action is not part of the tuple being fixed.

For a finite group K and homomorphism beta:K->P, define a probe on
a template groupoid C restricted to the underlying tuple variant D:
objects (c,b,rho), with b:F(c)->F(D) a decoration-preserving
bijection, rho:K->Aut(c), satisfying
    b F(rho(k)) b^-1=beta(k) for every k.
Arrows h:c->c' must satisfy b' F(h)=b and h rho(k)=rho'(k) h.
This is a finite groupoid for a finite template skeleton in this
tuple fibre, and each connected component has finite isotropy.
Use its weighted cardinality, i.e. sum of inverse automorphism orders.
For a single component (G,alpha) it is
    L_(K,beta)(G,alpha)
     = (1/|G|) sum_(b in P)
          #{rho:K->G homomorphism |
                b alpha(rho(-)) b^-1=beta}.
Indeed the groupoid is the action groupoid of this finite set by G
(changing the frame and conjugating rho). No full group equivalence
classifier is queried. Only finite homomorphism equations and their
effect on ports are tested. One can first use the earlier boundary
readout to turn all literal ports into tagged terms; its natural
port equivalence transports these probes, including correlations
and the declared frame. Thus these are scalar observations with
fresh readout, but they still read tuple variants, not just existence
of unification. The tuple variant is a finite syntactic object;
no claim that ordinary matching itself decides joint alpha-identity.

For faithful alpha and beta the inclusion of a subgroup K<=P,
a homomorphism lift exists uniquely at a given frame exactly when
K is in the conjugate image. The formula reduces to the ordinary
mark. Without faithfulness a lift may not exist even if the image
contains K: C4 -> C2 by reduction mod 2 has no section, while
C2 x C2 -> C2 by projection has two sections. Here P=C2 acting
on two identical ports, K=C2 and beta=id. The effective boundary
actions coincide but the relative probe cardinalities are 0 and 1
respectively (two frames, two lifts per frame, group order four).
This shows the importance of the actual arrow group.

**Relative reconstruction theorem (connected).**
If all L_(K,beta) agree for two connected objects over D, then the
two objects are decorated-equivalent.

Proof: the trivial group probe returns |P|/|G|, hence group orders
agree. Recover the weighted counts I_(K,beta) of injective rho by
subtracting noninjective contributions using normal kernels:
    L_(K,beta) = sum_(N normal K, N<=ker beta)
                      I_(K/N,beta_bar).
Each rho factors uniquely through an injective map from its quotient,
and admissible kernels lie in ker beta. The group actions preserve
kernel, so the formula holds for weighted cardinalities, not only
raw counts. Induction on |K| recovers I from L. Take K=G and beta=alpha.
The identity homomorphism with identity frame gives a positive
injective count. Equality forces an injection G->H compatible with
the action up to a frame. Equal order makes it an isomorphism,
proving decorated equivalence. Converse follows by transporting
frames and actions.

**Finite-family extension.** For finite template families up to
equivalence (finitely many components, finite isotropy), all these
probes in each tuple variant recover the full decorated object.
Counts are additive over components. Compare two finite families
and let n be the maximum order of a group occurring in either.
For each relative action type of order n occurring in either, take
K=that group and beta=its action; the injective count receives no
contribution from smaller groups and is positive precisely on its
own action type among order-n groups. Therefore its coefficient
determines its multiplicity. Subtract those contributions from both
profiles and descend in n. The same argument works if each tuple
fibre is finite, without requiring finitely many tuple variants.
Do not extend the argument to arbitrary infinite multiplicities or
unbounded group orders within one fibre: infinite absorption or
absence of a maximal order invalidates the subtraction. The result
is about a family of exact rational observations, not a single
Boolean pole or a normalization procedure.

## 4. Computational calibration

Enumerated all 30 subgroups of S4, their cosets and subgroup
conjugates, using explicit permutation multiplication.
For every subgroup pair and each coset representative, compared
simultaneous fixedness to the direct lift equations k x=x g.
All 7,020 checks agreed. The 30 mark rows have exactly 11 distinct
profiles, matching the 11 conjugacy classes of subgroups.
This is a finite group-theoretic check of marks, not Lean or
unification verification.

## 5. Research position

We have an exact missing observation for the homogeneous fragment,
and a stronger relative reconstruction for finite template fibres.
This is a genuinely arrow-sensitive observer, without embedding a
whole decorated-groupoid equality predicate in the pole. The
implementation must retain actual finite local arrows and their
composition, not only permutation characters or class counts.
The original execution cannot express it through ordinary count
tests by the preceding no-go result. It remains to verify the
groupoid calculus in Lean, decide whether these new primitives are
computationally justified for logical orthogonality, and investigate
the discrete-generated fragment. No higher identities, univalence,
dependent elimination or HoTT model has been obtained.
