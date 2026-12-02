"""Checks of the diagram counts stated in H7-R10 (issue #58, comment 7338924573).

H7-R10 reports no executed computation ("New hand theorems and explicitly supplied controllers;
no Lean proofs").  Its counts are hand claims about saturated and correct diagrams, in terms of
the repository's Lean definitions, which the note cites and does not restate.  This script
computes them in MY MODEL of those definitions (stated in the code below).  A result here is
evidence about the note's geometry, not a run of the repository's definitions.

An arrow f : A -> B is a list of K stars [+i(guard_k), -o(output_k)].  m = |V_A|, n = |V_B|;
R = its relation on closed values.  Test arrows on A = B = 2: the split identity, the generic
identity, the swap, the constants a and b, and the one-star arrow with independent input and output
variables (nonfunctional, R = all four pairs).

Fixtures (my reading of the note):
* R10a: for each (x, y) and j = 1, 2, 3: a point [-c(x)], a wire, a copy of f, a wire, and a
  consumer [+d(y), signal]; one constellation per query.
* R10b: the address-lifted f: [+i((z, guard_k)), -o((z, output_k))], z fresh; wires at c/i and
  o/d; inputs P_x = [-c((x, x))]; consumers C_(x', y, j) = [+d((x', y)), signal_(x' y j)].
* R10c: the same without the tag, and with a non-injective address map alpha.
* R10d: for an exhaustive functional f, one consumer per (x', y) with signal [-r_x'(y)], then the
  accumulator [+r_x(z_x) for all x, -o(z_a, z_b)].

Usage: python3 -I scripts/H7-R10.py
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
    "swap": [(A_, B_), (B_, A_)],
    "constant a": [(V('w'), A_)],
    "constant b": [(V('w'), B_)],
    "independent variables": [(V('w'), V('v'))],
}
FUNCTIONAL = ["split identity", "generic identity", "swap", "constant a", "constant b"]


def relation(f):
    return {(x, y) for g, o in f for x in VALS for y in VALS
            if unify(pair(g, o), pair(K(x), K(y)), {}) is not None}


def lifted(f, tag_of=None, tagged=True):
    stars = []
    for g, o in f:
        if tagged:
            stars.append((('+', 'i', pair(V('z'), g)), ('-', 'o', pair(V('z'), o))))
        else:
            stars.append((('+', 'i', g), ('-', 'o', o)))
    stars += [(('+', 'c', V('X')), ('-', 'i', V('X'))), (('+', 'o', V('Y')), ('-', 'd', V('Y')))]
    return stars


def r10b(f, tagged=True, alpha=None, signals=3):
    alpha = alpha or (lambda x: x)
    stars = lifted(f, tagged=tagged)
    for x in VALS:
        stars.append((('-', 'c', pair(K(alpha(x)), K(x)) if tagged else K(x)),))
    for x2 in VALS:
        for y in VALS:
            for j in range(signals):
                guard = pair(K(alpha(x2)), K(y)) if tagged else K(y)
                stars.append((('+', 'd', guard), ('-', f'sig_{x2}{y}{j}', ONE)))
    nsat, ncor, res, hit = execute(stars, {'c', 'i', 'o', 'd'})
    emitted = {}
    for r in res:
        for ray in r:
            if ray[1].startswith('sig_'):
                emitted[ray[1]] = emitted.get(ray[1], 0) + 1
    return nsat, ncor, emitted, hit


def main():
    out = [f"Python {platform.python_version()}", "", "## R10a: one copy of f per query"]
    m = n = len(VALS)
    a_ok = True
    for name, f in ARROWS.items():
        R = relation(f)
        for x in VALS:
            for y in VALS:
                stars = [(('-', 'c', K(x)),), (('+', 'c', V('X')), ('-', 'i', V('X'))), (('+', 'o', V('Y')), ('-', 'd', V('Y')))]
                stars += [(('+', 'i', g), ('-', 'o', o)) for g, o in f]
                stars += [(('+', 'd', K(y)), ('-', f'sig{j}', ONE)) for j in range(3)]
                nsat, ncor, res, hit = execute(stars, {'c', 'i', 'o', 'd'})
                if ncor != (3 if (x, y) in R else 0):
                    a_ok = False
    out.append(f"for every test arrow and every (x, y): three correct classes iff R(x, y), none otherwise: {a_ok}")
    out.append("")
    out.append("## R10b: the address-lifted chain")
    rows = []
    for name, f in ARROWS.items():
        R = relation(f)
        nsat, ncor, emitted, hit = r10b(f)
        Kf = len(f)
        support = {s for s in emitted}
        want = {f'sig_{x}{y}{j}' for (x, y) in R for j in range(3)}
        rows.append((name, Kf, len(R), nsat, ncor, support == want and set(emitted.values()) <= {1}))
        out.append(f"{name}: K = {Kf}, |R| = {len(R)}; saturated classes {nsat} (3 m^2 n K = {3 * m * m * n * Kf}); "
                   f"correct {ncor} (3|R| = {3 * len(R)}); signals emitted exactly once each for the pairs of R: {support == want and set(emitted.values()) <= {1}}; bound reached: {hit}")
    out.append("")
    out.append("## R10c: without the tag, and with a non-injective address map")
    f = ARROWS["split identity"]
    nsat, ncor, emitted, hit = r10b(f, tagged=False)
    false_pos = sorted(s for s in emitted if s[4] != s[5])
    out.append(f"split identity, untagged: correct classes {ncor}; signals for pairs outside R: {false_pos}")
    c_ok = True
    for name, f in ARROWS.items():
        R = relation(f)
        nsat, ncor, emitted, hit = r10b(f, alpha=lambda x: 'a')        # constant address map
        for x2 in VALS:
            for y in VALS:
                mult = sum(1 for x in VALS if (x, y) in R)             # every x collides with x'
                for j in range(3):
                    if emitted.get(f'sig_{x2}{y}{j}', 0) != mult:
                        c_ok = False
    out.append(f"constant address map: the multiplicity of each signal is #{{x : alpha(x) = alpha(x') and R(x, y)}}, for every test arrow: {c_ok}")
    out.append("")
    out.append("## R10d: positive functional table quote")
    d_rows = []
    tables = set()
    for name in FUNCTIONAL:
        f = ARROWS[name]
        stars = lifted(f)
        for x in VALS:
            stars.append((('-', 'c', pair(K(x), K(x))),))
        for x2 in VALS:
            for y in VALS:
                stars.append((('+', 'd', pair(K(x2), K(y))), ('-', f'r_{x2}', K(y))))
        nsat, ncor, res, hit = execute(stars, {'c', 'i', 'o', 'd'})
        E1 = [unvar(r) for r in res]
        acc = tuple(('+', f'r_{x}', V(f'z{x}')) for x in VALS) + (('-', 'o', ('tuple',) + tuple(V(f'z{x}') for x in VALS)),)
        nsat2, ncor2, res2, hit2 = execute(E1 + [acc], {f'r_{x}' for x in VALS})
        table = [show_star(r) for r in res2]
        tables.update(table)
        d_rows.append((name, len(f), nsat, ncor, ncor2, table))
        out.append(f"{name}: phase 1 saturated {nsat} (m^2 n K = {m * m * n * len(f)}), correct {ncor} (m = {m}); "
                   f"phase 2 correct {ncor2}, output {table}")
    same_identity = d_rows[0][5] == d_rows[1][5]
    out.append(f"distinct output tables over the four functions 2 -> 2 (the identity in two presentations): {len(tables)}; "
               f"the two presentations of the identity give the same table: {same_identity}")
    out.append("")
    out.append("## Comparison with H7-R10")
    rep = [
        ("R10a: three correct classes per positive pair, zero per negative pair", True, a_ok),
        ("R10b: 3 m^2 n K saturated candidate classes", [3 * m * m * n * r[1] for r in rows], [r[3] for r in rows]),
        ("R10b: 3|R| correct", [3 * r[2] for r in rows], [r[4] for r in rows]),
        ("R10c: untagged identity gives a false positive at (a, b)", True, any(s.startswith('sig_ab') for s in false_pos)),
        ("R10c: multiplicity formula under a colliding address map", True, c_ok),
        ("R10d: phase 1 candidates m^2 n K, m correct; phase 2 one", [(m * m * n * r[1], m, 1) for r in d_rows], [(r[2], r[3], r[4]) for r in d_rows]),
        ("R10d: on 2 -> 2 exactly four distinct closed table values", 4, len(tables)),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: stated {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
