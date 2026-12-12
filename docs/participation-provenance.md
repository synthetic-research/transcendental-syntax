# Participation and provenance under hiding

Research #658; mathematical results conditional on the groupoid/typed calculus.
No new Lean verification.

## Scalar no-go

Let p=[a+(t)], q=[a-(t)], with generic labels and canonical obligations.
Their composite is one empty residual with trivial isotropy. The empty
state p' and test q' consisting of one empty clause (on the same declared
interface) give an equivalent scalar without any interaction involving p'.
Hence no predicate on unmarked scalars, even full decorated groupoids,
can detect participation of both sources.

## Compositional provenance

For a commutative monoid (M,+,0), add a grade g(c) in M to each template,
constant along template arrows. Neither admissibility, solvability nor
completion reads grades. The grade of an accepted interaction is the finite
sum of grades of its instance templates, counted per use. Addition retains
grades and hiding assigns this sum to the new template. All original
groupoids and boundary decorations are retained.

Expansion preserves grades by partitioning leaf instances into blocks:
sum_v sum_u g(c_vu) = sum_(v,u) g(c_vu). Therefore the preceding decorated
hiding equivalences and their coherent flattenings lift. Typed wire, cup
and cap grades must be zero; their unit/snake/trace proofs then preserve
grades. This yields a graded dagger compact category conditional on the
previous construction. Dagger keeps grades; commutativity handles reversal.
Forgetting grades gives a strict-on-classes structure-preserving functor.
Monoid homomorphisms induce regrading functors. Finite multisets of source
tokens give the free commutative monoid, and finite sets with union the
free join-semilattice with bottom. This is universal only for additive
per-instance grading, not for arbitrary graph provenance.

Take M=finite subsets of {P,Q}. Freshly mark p's templates P and q's Q.
A scalar template with both marks comes from a component containing both
sources, iff it includes a boundary link (there are no other link types
between or within a typed state and test). Thus restriction to both marks
is a full union of interaction components; scalar-only padding on either
side cannot alter that groupoid. For the no-go example the genuine scalar
has {P,Q}, the spurious one {Q}. A fixed pole on the graded category can
require a mixed-grade scalar, or count mixed classes, or inspect their
residuals/isotropy. Ordinary focused orthogonality applies to that category.
For a fresh-source reading, marks must not be forged by padding or middle
morphisms: neutral grades for intermediates, fresh distinct state/test
tokens, no resetting marks after composition. The pole on arbitrary
graded objects is a predicate of recorded grades, not a guarantee that
the marks were honestly assigned.

Alternative without changing the syntax: over a reserved fresh ground
term marker k, append one distinguished term k to each input-bearing
test template, fixed by its local group, none to port-free templates.
Source has no marker. On full state/test composition, every residual
with a marker comes from a test with input, hence a genuine link to
the state. Conversely every mixed interaction has such a marker.
Adding these inert ports does not affect link matching or equations,
and isomorphisms extend/restrict uniquely; selecting marked results and
deleting the appended marker ports recovers the full mixed groupoid.
Reserve the marker or extend the signature when freshness is unavailable.
This tests a binary state/test pair, not a canonical scalar observation
on the original unmarked category.

## Recolouring obstruction and exact cut-stability criterion

For p:I->A, f:A->B, q:B->I, flatten q f p into a connected accepted
interaction over three tagged families. Let M(p,f,q) be the full subgroupoid
of components containing both p and q. Let M(x,y) denote the analogous
binary mixed subgroupoid, with the two operands freshly recoloured as
whole objects. These groupoids carry residual values/labels, but not the
recolouring labels for the purpose of comparing them.

Theorem. For fixed f, the canonical flattening restricts to an equivalence
M(f p,q) ~= M(p,f,q) for ALL p,q iff every template of f with at least one
output port has at least one input port. Dually M(p,q f) ~= M(p,f,q) for all
p,q iff each input-bearing template has an output. These claims concern
canonical componentwise equivalence, not accidental equality of counts.

Proof (first direction). Under flattening M(f p,q) selects components
containing q and at least one p or f vertex. Because the graph is connected,
there must be a B-link to an f output. By the condition, that f vertex has
an A-input. It is required, so linked to a p vertex. Conversely a connected
component with p and q necessarily selects both operands. The chosen
full subgroupoids correspond under the existing decorated equivalence.
For necessity take p empty with declared obligations. If f has an output-
bearing input-free template, attach generic singleton q caps to every
output occurrence (one cap template per channel, reusable). The fresh
cap variables unify with arbitrary arguments. That component survives
f p and is mixed after recolouring; the direct mixed subgroupoid is
empty, since there are no p vertices. The dual proof reverses signs.
No assumption on finiteness of programme families or local symmetries.

Call f balanced when each template either has both an input and output
or has neither. Then both mixed pairings agree under the cut. Balanced
maps form a wide dagger symmetric monoidal subcategory: units balanced;
for composition X then Y, any surviving input port lies on an X instance
with intermediate output, which is required and connects to a Y instance
with outer output. The dual argument works for any output; tensor and
dagger immediate. Port-free scalar templates are permitted.

But this subcategory has no nontrivial boundary-bearing states or tests
at the empty interface. It is not compact closed: for nonempty A any
cup/cap in the balanced domain has only port-free templates, and the snake
cannot recover A's identity wires. Nor is it closed under the inherited
trace: the balanced one-template morphism A+U->U,
[a-(x),u_in-(x),u_out+(x)], has an accepted self-loop after feedback U,
leaving [a-(x)] with no output. Thus balanced maps should act on the
external full state/test spaces; they do not replace the original
compact category as a logical foundation.

The distinction is essential: persistent marks give functorial cut
stability for all neutral middle morphisms; fresh recolouring without
marks gives it exactly for the balanced ones. The relation defined by
freshly recolouring every binary operand is not a focused scalar pole
on the old category, and should not be asserted to support ordinary
double glueing without further work.

## Regression

Enumerated all 166 perfect-matching presentations with 0..2 vertices
per layer p,f,q, at most one port on each adjacent interface per vertex,
including port-free templates. Compared direct component source masks
to recolouring on either cut. All 103 presentations satisfying the
right criterion, 103 satisfying the left and 58 balanced presentations
passed the corresponding comparisons. Negative fixtures: p empty,
one output-only f vertex, one q cap; and its dual. Combinatorial tests
only, not Lean/unification or exhaustive unrestricted tests.

## Next

Study what poles on persistent graded scalars can express, whether a
grade-aware type system can enforce freshness and neutral intermediates,
and whether richer observations discriminate graph structure beyond
additive provenance. Compare with Green/Karvounarakis/Tannen,
Provenance semirings (PODS 2007), and Hyland/Schalk, Glueing and
orthogonality (2003). Neither establishes these calculus-specific results.
Formalisation of all new constructions remains outstanding.
