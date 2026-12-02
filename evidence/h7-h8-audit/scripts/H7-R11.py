"""Checks of the diagram counts stated in H7-R11 (issue #58, comment 7339066639).

H7-R11 reports no executed computation ("New hand results; do not upgrade verified ledger").
Its counts are hand claims about saturated and correct diagrams, in terms of the repository's
Lean definitions, which the note cites and does not restate.  This script computes them in MY
MODEL of those definitions (stated in the code below).  A result here is evidence about the
note's geometry, not a run of the repository's definitions.

An arrow f : A -> B is a list of K stars [+i(guard_k), -o(output_k)]; A = B = 2; R = its
relation on closed values.

Fixtures (my reading of the note):
* R11a: inputs P_x = [+I(x), -c(x)], a wire [+c(X), -i(X)], f, a wire [+o(Y), -d(Y)], outputs
  T_y = [+d(y), -O(y)]; active c, i, o, d.
* R11b: the hub H = [+I((z, x)), -c(x), -r(z)], the wire [+c(X), -i(X)], and f; active c, i.
* R11c (1): a rectangle S x T on Q is never the nonempty full diagonal when |Q| >= 2 (set level).
* R11c (2): S = [+I((*, *)), -r(*), -o(*)] and the packer P = [+r(q), +o(y), -O((q, y))];
  active r, o.  The search is bounded by a number of vertices.

Usage: python3 -I scripts/H7-R11.py
"""
import itertools
import platform

# ---------------------------------------------------------------------------------------------
# MY MODEL OF DIAGRAMS.  The notes cite the repository's Lean definitions (LinkDiagram, Saturated,
# Correct, IsoRel, DualD) and do not restate them; this is my reading of how the notes use them.
#
# * A term is a variable ('?', name) or (functor, arg, ...).  A ray is (polarity, site, term).
#   A star is a tuple of rays; a constellation is a list of stars (occurrences).
# * Two rays are LINKABLE ("DualD") iff they have opposite polarities, the same site, the site is
#   active, and their terms unify after renaming apart.
# * A DIAGRAM is a connected graph whose vertices carry stars of the constellation (the same star
#   may label several vertices; variables are scoped per vertex) and whose edges join linkable
#   rays; a ray of a vertex lies on at most one edge.
# * SATURATED ("static"): every ray of every vertex that is linkable to some ray of some star of
#   the constellation lies on an edge.
# * CORRECT: the edge equations have a simultaneous unifier.
# * Diagrams are counted up to isomorphisms preserving star labels and ray positions.
# * The RESIDUAL of a correct diagram: its rays that lie on no edge, under the unifier.
# Sorts and typing are not modelled.  The search is bounded by a number of vertices; a search
# that reaches the bound is reported.
# ---------------------------------------------------------------------------------------------


def V(name):
    return ('?', name)


def K(c):
    return (c,)


def pair(x, y):
    return ('pair', x, y)


def is_var(t):
    return t[0] == '?'


def walk(t, s):
    while is_var(t) and t in s:
        t = s[t]
    return t


def occurs(v, t, s):
    t = walk(t, s)
    if t == v:
        return True
    if is_var(t):
        return False
    return any(occurs(v, a, s) for a in t[1:])


def unify(a, b, s):
    a, b = walk(a, s), walk(b, s)
    if a == b:
        return s
    if is_var(a):
        if occurs(a, b, s):
            return None
        s = dict(s)
        s[a] = b
        return s
    if is_var(b):
        return unify(b, a, s)
    if a[0] != b[0] or len(a) != len(b):
        return None
    for x, y in zip(a[1:], b[1:]):
        s = unify(x, y, s)
        if s is None:
            return None
    return s


def rename(t, tag):
    if is_var(t):
        return ('?', (tag, t[1]))
    return (t[0],) + tuple(rename(a, tag) for a in t[1:])


def resolve(t, s):
    t = walk(t, s)
    if is_var(t):
        return t
    return (t[0],) + tuple(resolve(a, s) for a in t[1:])


def show(t):
    if is_var(t):
        return '_'
    if len(t) == 1:
        return str(t[0])
    if t[0] == 'pair':
        return '(' + show(t[1]) + ',' + show(t[2]) + ')'
    return str(t[0]) + '(' + ','.join(show(a) for a in t[1:]) + ')'


def linkable(r1, r2, active):
    if r1[0] == r2[0] or r1[1] != r2[1] or r1[1] not in active:
        return False
    return unify(rename(r1[2], 0), rename(r2[2], 1), {}) is not None


def canon(stars, labels, edges):
    adj = {}
    for (v, i), (w, j) in edges:
        adj[(v, i)] = (w, j)
        adj[(w, j)] = (v, i)
    best = None
    for root in range(len(labels)):
        order = {root: 0}
        queue = [root]
        while queue:
            v = queue.pop(0)
            for i in range(len(stars[labels[v]])):
                if (v, i) in adj and adj[(v, i)][0] not in order:
                    order[adj[(v, i)][0]] = len(order)
                    queue.append(adj[(v, i)][0])
        lab = tuple(labels[v] for v in sorted(order, key=order.get))
        es = tuple(sorted(tuple(sorted(((order[v], i), (order[w], j)))) for (v, i), (w, j) in edges))
        cand = (lab, es)
        if best is None or cand < best:
            best = cand
    return best


def saturated_diagrams(stars, active, max_vertices=14):
    """All saturated diagrams up to isomorphism, as {canonical form: (labels, edges)}."""
    n = len(stars)
    partners = {(s, i): [(s2, j) for s2 in range(n) for j, r2 in enumerate(stars[s2]) if linkable(r, r2, active)]
                for s in range(n) for i, r in enumerate(stars[s])}
    found = {}
    bound_hit = [False]
    seen_states = set()

    def extend(labels, edges, used):
        state = canon(stars, labels, edges)
        if state in seen_states:
            return
        seen_states.add(state)
        for v, s in enumerate(labels):
            for i in range(len(stars[s])):
                if partners[(s, i)] and (v, i) not in used:
                    for (s2, j) in partners[(s, i)]:
                        for w, sw in enumerate(labels):
                            if sw == s2 and (w, j) not in used and (w, j) != (v, i):
                                extend(labels, edges + [((v, i), (w, j))], used | {(v, i), (w, j)})
                        if len(labels) < max_vertices:
                            w = len(labels)
                            extend(labels + [s2], edges + [((v, i), (w, j))], used | {(v, i), (w, j)})
                        else:
                            bound_hit[0] = True
                    return
        found.setdefault(state, (labels, edges))

    for s in range(n):
        extend([s], [], frozenset())
    return found, bound_hit[0]


def solve(stars, labels, edges):
    s = {}
    for (v, i), (w, j) in edges:
        s = unify(rename(stars[labels[v]][i][2], v), rename(stars[labels[w]][j][2], w), s)
        if s is None:
            return None
    return s


def residual(stars, labels, edges, s):
    used = {p for e in edges for p in e}
    out = []
    for v, lab in enumerate(labels):
        for i, (pol, site, t) in enumerate(stars[lab]):
            if (v, i) not in used:
                out.append((pol, site, resolve(rename(t, v), s)))
    return tuple(out)


def show_star(star):
    return '[' + ', '.join(f"{pol}{site}({show(t)})" for pol, site, t in star) + ']'


def execute(stars, active, max_vertices=14):
    """(saturated classes, correct classes, residual stars of the correct classes, bound reached)."""
    found, hit = saturated_diagrams(stars, active, max_vertices)
    res = []
    for labels, edges in found.values():
        s = solve(stars, labels, edges)
        if s is not None:
            res.append(residual(stars, labels, edges, s))
    return len(found), len(res), res, hit


def unvar(star):
    """A residual star as a star of a new constellation: one fresh variable name per old variable."""
    names = {}

    def go(t):
        if is_var(t):
            return ('?', names.setdefault(t, f"v{len(names)}"))
        return (t[0],) + tuple(go(a) for a in t[1:])
    return tuple((pol, site, go(t)) for pol, site, t in star)


A_, B_, U_ = K('a'), K('b'), K('*')
ZERO, ONE = K('0'), K('1')

VALS = ['a', 'b']
ARROWS = {
    "split identity": [(A_, A_), (B_, B_)],
    "generic identity": [(V('w'), V('w'))],
    "constant a": [(V('w'), A_)],
    "independent variables": [(V('w'), V('v'))],
    "a to anything, b to b": [(A_, V('v')), (B_, B_)],
}


def relation(f):
    return {(x, y) for g, o in f for x in VALS for y in VALS
            if unify(pair(g, o), pair(K(x), K(y)), {}) is not None}


def main():
    out = [f"Python {platform.python_version()}", "", "## R11a: ground normalisation"]
    m = n = len(VALS)
    rows = []
    for name, f in ARROWS.items():
        R = relation(f)
        stars = [(('+', 'I', K(x)), ('-', 'c', K(x))) for x in VALS]
        stars += [(('+', 'c', V('X')), ('-', 'i', V('X')))]
        stars += [(('+', 'i', g), ('-', 'o', o)) for g, o in f]
        stars += [(('+', 'o', V('Y')), ('-', 'd', V('Y')))]
        stars += [(('+', 'd', K(y)), ('-', 'O', K(y))) for y in VALS]
        nsat, ncor, res, hit = execute(stars, {'c', 'i', 'o', 'd'})
        got = sorted(show_star(r) for r in res)
        want = sorted(f"[+I({x}), -O({y})]" for (x, y) in R)
        rows.append((name, len(f), len(R), nsat, ncor, got == want))
        out.append(f"{name}: K = {len(f)}, |R| = {len(R)}; saturated classes {nsat} (m K n = {m * len(f) * n}); correct {ncor}; "
                   f"output is exactly one star [+I(x), -O(y)] per pair of R: {got == want}; bound reached: {hit}")
    out.append("")
    out.append("## R11b: split-port address formation")
    b_rows = []
    for name, f in ARROWS.items():
        stars = [(('+', 'I', pair(V('z'), V('x'))), ('-', 'c', V('x')), ('-', 'r', V('z'))),
                 (('+', 'c', V('X')), ('-', 'i', V('X')))]
        stars += [(('+', 'i', g), ('-', 'o', o)) for g, o in f]
        nsat, ncor, res, hit = execute(stars, {'c', 'i'})
        b_rows.append((name, len(f), nsat, ncor))
        out.append(f"{name}: K = {len(f)}; saturated classes {nsat}; correct {ncor}; residuals {sorted(show_star(r) for r in res)}")
    out.append("")
    out.append("## R11c (1): rectangles against the diagonal")
    rect_ok = True
    for q in (2, 3):
        Q = range(q)
        subsets = [frozenset(x for x, b in zip(Q, bits) if b) for bits in itertools.product((0, 1), repeat=q)]
        diag = {(x, x) for x in Q}
        hits = sum(1 for S in subsets for T in subsets if {(s, t) for s in S for t in T} == diag)
        rect_ok = rect_ok and hits == 0
        out.append(f"|Q| = {q}: rectangles equal to the full diagonal: {hits} of {len(subsets) ** 2}")
    out.append("")
    out.append("## R11c (2): the split-output packer")
    S = (('+', 'I', pair(U_, U_)), ('-', 'r', U_), ('-', 'o', U_))
    Pk = (('+', 'r', V('q')), ('+', 'o', V('y')), ('-', 'O', pair(V('q'), V('y'))))
    found, hit = saturated_diagrams([S, Pk], {'r', 'o'}, max_vertices=12)
    sizes = sorted(len(labels) for labels, edges in found.values())
    correct = sum(1 for labels, edges in found.values() if solve([S, Pk], labels, edges) is not None)
    free = sorted({(sum(1 for lab in labels if lab == 0), sum(1 for lab in labels if lab == 1)) for labels, edges in found.values()})
    out.append(f"search bounded at 12 vertices: saturated classes {len(found)}, with vertex counts {sizes}; correct {correct}; "
               f"(copies of S, copies of P) per class {free}; bound reached: {hit}")
    out.append("")
    out.append("## Comparison with H7-R11")
    rep = [
        ("R11a: exactly m K n saturated classes", [m * r[1] * n for r in rows], [r[3] for r in rows]),
        ("R11a: |R_f| correct classes", [r[2] for r in rows], [r[4] for r in rows]),
        ("R11a: one star [+I(x), -O(y)] per pair of R", [True] * len(rows), [r[5] for r in rows]),
        ("R11b: one saturated and correct class per f occurrence", [(r[1], r[1]) for r in b_rows], [(r[2], r[3]) for r in b_rows]),
        ("R11c (1): no rectangle is the diagonal for |Q| >= 2", True, rect_ok),
        ("R11c (2): one correct saturated class with k copies of S and of P for every k (here k = 1..6), and the search does not end",
         [[2, 4, 6, 8, 10, 12], 6, True], [sizes, correct, hit]),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: stated {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
