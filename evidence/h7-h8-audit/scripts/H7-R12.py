"""Blind reproduction of the computation reported in H7-R12 (issue #58, comment 7339179704),
end of section R12c: "Ran standalone Python enumeration on cycles of lengths 3k, k=1..6:
assignment counts 0,2,0,2,0,2; checked exact rational uniform marginals."  Also: checks of
R12a, b, e on two small networks in my model of diagrams.

My reading of the note's definitions (R12c, d).
* The triangle: Boolean variables x, y, z; constraints x != y, y != z, z != x; each factor table
  has the rows (a, b), (b, a); each variable hub has the rows "all copies a" and "all copies b".
  A connected k-sheet cover of the incidence cycle is a cycle of 3k variable copies with 3k
  disequality constraints.  "Assignment count" = Boolean assignments of the 3k copies with
  adjacent copies different.
* "Exact rational uniform marginals": from a decorated cover, p_v(t) = (copies of slot v
  carrying row t) / k.  The check: these weights are 1/2 on every row, and they satisfy R12d's
  marginal equations.

Classes as well as counts: assignments modulo the cover's deck transformations (rotation by
multiples of 3).

In the diagram model (the note's R12a encoding: one star per allowed row of a slot, one ray per
incident edge, a two-ray variable wire on every edge):
* a tree network x - y - z of Boolean hubs with equality (R12b);
* a cyclic network: two Boolean hubs joined by two parallel edges, with an anchor ray on the
  rows of the first hub (R12a, d, e).  The search is bounded by a number of vertices.

Nothing below reads the note's numbers; they appear only in the final comparison.
Usage: python3 -I scripts/H7-R12.py
"""
from fractions import Fraction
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


def main():
    out = [f"Python {platform.python_version()}", "", "## Disequality triangle: cycles of length 3k"]
    counts, classes, marg_ok = [], [], True
    half = Fraction(1, 2)
    for k in range(1, 7):
        n = 3 * k
        sols = [a for a in itertools.product('ab', repeat=n) if all(a[i] != a[(i + 1) % n] for i in range(n))]
        counts.append(len(sols))
        classes.append(len({min(tuple(a[(i + 3 * s) % n] for i in range(n)) for s in range(k)) for a in sols}))
        for a in sols:
            hub, fac = {}, {}
            for i in range(n):
                hub[(i % 3, a[i])] = hub.get((i % 3, a[i]), 0) + Fraction(1, k)
                fac[(i % 3, (a[i], a[(i + 1) % n]))] = fac.get((i % 3, (a[i], a[(i + 1) % n])), 0) + Fraction(1, k)
            uniform = all(hub.get((v, x), 0) == half for v in range(3) for x in 'ab') and \
                all(fac.get((e, r), 0) == half for e in range(3) for r in (('a', 'b'), ('b', 'a')))
            eqs = all(hub.get((e, x), 0) == sum(w for (ee, r), w in fac.items() if ee == e and r[0] == x)
                      and hub.get(((e + 1) % 3, x), 0) == sum(w for (ee, r), w in fac.items() if ee == e and r[1] == x)
                      for e in range(3) for x in 'ab')
            if not (uniform and eqs):
                marg_ok = False
    out.append(f"assignment counts for k = 1..6: {counts}; classes under deck transformations: {classes}; "
               f"every assignment gives uniform rational marginals satisfying the marginal equations: {marg_ok}")
    hubp = {(v, x): half for v in range(3) for x in 'ab'}
    facp = {(e, r): half for e in range(3) for r in (('a', 'b'), ('b', 'a'))}
    feas = all(hubp[(e, x)] == sum(w for (ee, r), w in facp.items() if ee == e and r[0] == x)
               and hubp[((e + 1) % 3, x)] == sum(w for (ee, r), w in facp.items() if ee == e and r[1] == x)
               for e in range(3) for x in 'ab') and \
        all(sum(hubp[(v, x)] for x in 'ab') == 1 for v in range(3)) and \
        all(sum(w for (ee, r), w in facp.items() if ee == e) == 1 for e in range(3))
    out.append(f"the uniform weights are a feasible point of the local marginal system: {feas}; base solutions: {counts[0]}")

    out.append("")
    out.append("## Diagram model: a tree network x - y - z (equality on each edge)")
    stars = []
    for v in (A_, B_):
        stars += [(('-', 'e1x', v),), (('+', 'e1y', v), ('-', 'e2y', v)), (('+', 'e2z', v),)]
    stars += [(('+', 'e1x', V('X')), ('-', 'e1y', V('X'))), (('+', 'e2y', V('X')), ('-', 'e2z', V('X')))]
    found, hit = saturated_diagrams(stars, {'e1x', 'e1y', 'e2y', 'e2z'})
    tree_sizes = sorted({len(labels) for labels, _ in found.values()})
    tree_correct = sum(1 for labels, edges in found.values() if solve(stars, labels, edges) is not None)
    out.append(f"saturated classes {len(found)}; vertex counts {tree_sizes} (one sheet = 5 vertices); correct {tree_correct}; bound reached: {hit}")

    out.append("")
    out.append("## Diagram model: two Boolean hubs joined by two parallel edges, anchor on the first hub")
    stars = []
    for v in (A_, B_):
        stars += [(('-', 'p1', v), ('-', 'p2', v), ('-', 'anchor', v)), (('+', 'q1', v), ('+', 'q2', v))]
    stars += [(('+', 'p1', V('X')), ('-', 'q1', V('X'))), (('+', 'p2', V('X')), ('-', 'q2', V('X')))]
    found, hit = saturated_diagrams(stars, {'p1', 'p2', 'q1', 'q2'}, max_vertices=12)
    by_degree = {}
    anchors_ok = True
    for labels, edges in found.values():
        d = len(labels) // 4
        used = {p for e in edges for p in e}
        free_anchor = sum(1 for v, lab in enumerate(labels) for i, ray in enumerate(stars[lab])
                          if ray[1] == 'anchor' and (v, i) not in used)
        if len(labels) % 4 or free_anchor != d:
            anchors_ok = False
        ok = solve(stars, labels, edges) is not None
        s, c = by_degree.get(d, (0, 0))
        by_degree[d] = (s + 1, c + ok)
    out.append(f"search bounded at 12 vertices: (saturated, correct) classes by cover degree {sorted(by_degree.items())}; "
               f"every class has exactly as many free anchor rays as its degree: {anchors_ok}; bound reached: {hit}")
    one_sheet = by_degree.get(1, (0, 0))

    out.append("")
    out.append("## Comparison with H7-R12")
    rep = [
        ("assignment counts on cycles of length 3k, k = 1..6", [0, 2, 0, 2, 0, 2], counts),
        ("exact rational uniform marginals", True, marg_ok),
        ("R12b: on a tree every saturated diagram is one sheet; correct ones = base solutions", [[5], 2], [tree_sizes, tree_correct]),
        ("R12d: cyclic and solvable: correct classes at every degree, and the search does not end", True,
         all(c > 0 for _, (s, c) in by_degree.items()) and hit),
        ("R12e: exactly d free anchor rays; one anchor selects the base solutions", [True, 2], [anchors_ok, one_sheet[1]]),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: reported {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
