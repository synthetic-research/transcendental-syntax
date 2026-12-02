"""Checks of the diagram counts stated in H7-R8 (issue #58, comment 7329445953).

H7-R8 reports no executed computation ("New hand theorems/fixtures, not Lean proofs").  Its
counts are hand claims about saturated and correct diagrams, in terms of the repository's Lean
definitions, which the note cites and does not restate.  This script computes them in MY MODEL
of those definitions (stated in the code below).  A result here is evidence about the note's
geometry, not a run of the repository's definitions.

Fixtures (my reading of the note):
* R8b, stage 1: p = [-c(t)], N = [+c(g)], W = [+c(X), -d(X)], P = [+d(g), -r(1)]; active c, d.
  Stage 2: the residual stars of stage 1 plus D = [-c(g), -r(0)]; active c.  Selection: discard
  residual stars with a ray at c ("relative concealment"), keep those with a ray at r ("anchor").
* R8c: values y_1..y_n; N_i = [+c(y_i)], W_i = [+c(X), -d_i(X)], P_i = [+d_i(y_i), -r_i(1)];
  stage 2 adds D_i = [-c(y_i), -r_i(0)] and C = [+r_1(z_1), ..., +r_n(z_n), -o(z_1, ..., z_n)];
  active c and the r_i.  The three-stage alternative runs the D_i without C first.
* R8d: everything in one constellation, all sites active.
The point p has instance set F: t closed (one value) or a variable (all values).

Usage: python3 -I scripts/H7-R8.py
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


def tup(zs):
    return ('tuple',) + tuple(zs)


def select(res, answer):
    return [r for r in res if not any(ray[1] == 'c' for ray in r) and any(ray[1] == answer for ray in r)]


def r8c(vals, t):
    n = len(vals)
    F = [y for y in vals if unify(t, K(y), {}) is not None]
    stage1 = [(('-', 'c', t),)]
    for i, y in enumerate(vals):
        stage1 += [(('+', 'c', K(y)),), (('+', 'c', V('X')), ('-', f'd{i}', V('X'))), (('+', f'd{i}', K(y)), ('-', f'r{i}', ONE))]
    act1 = {'c'} | {f'd{i}' for i in range(n)}
    nsat1, ncor1, res1, hit1 = execute(stage1, act1)
    E1 = [unvar(r) for r in res1]
    Ds = [(('-', 'c', K(y)), ('-', f'r{i}', ZERO)) for i, y in enumerate(vals)]
    C = tuple(('+', f'r{i}', V(f'z{i}')) for i in range(n)) + (('-', 'o', tup(V(f'z{i}') for i in range(n))),)
    act2 = {'c'} | {f'r{i}' for i in range(n)}
    nsat2, ncor2, res2, hit2 = execute(E1 + Ds + [C], act2)
    blanks = sum(1 for r in res2 if not r)
    sel = select(res2, 'o')
    # three-stage alternative: the D_i without the accumulator
    nsat3, ncor3, res3, hit3 = execute(E1 + Ds, {'c'})
    # its third stage: conceal at c, anchor at each r_i, then the accumulator alone
    bits = [unvar(r) for r in res3 if not any(ray[1] == 'c' for ray in r) and any(ray[1].startswith('r') for ray in r)]
    nsat4, ncor4, res4, hit4 = execute(bits + [C], {f'r{i}' for i in range(n)})
    # flattened: everything at once
    nsatf, ncorf, resf, hitf = execute(stage1 + Ds + [C], act1 | act2, max_vertices=2 * n + 2)
    zero_out = tup(ZERO for _ in vals)
    flat_zero = any(len(r) == 1 and r[0][1] == 'o' and r[0][2] == zero_out for r in resf)
    return dict(n=n, F=len(F), cor1=ncor1, e1=sorted(show_star(r) for r in res1), nonblank2=ncor2 - blanks, blanks2=blanks,
                selected=[show_star(r) for r in sel], cor3=ncor3, cor4=ncor4, out4=[show_star(r) for r in res4], flat_zero=flat_zero,
                chi=show_star(((('-', 'o', tup(ONE if y in F else ZERO for y in vals))),)),
                hit=hit1 or hit2 or hit3, hit_flat=hitf, sat2=nsat2)


def main():
    out = [f"Python {platform.python_version()}", "", "## R8b: two-stage single query"]
    r8b = {}
    for name, t, g in (("hit (t = a, g = a)", A_, A_), ("hit (t generic, g = a)", V('v'), A_), ("miss (t = a, g = b)", A_, B_)):
        stage1 = [(('-', 'c', t),), (('+', 'c', g),), (('+', 'c', V('X')), ('-', 'd', V('X'))), (('+', 'd', g), ('-', 'r', ONE))]
        nsat, ncor, res, hit = execute(stage1, {'c', 'd'})
        E1 = [unvar(r) for r in res]
        D = (('-', 'c', g), ('-', 'r', ZERO))
        nsat2, ncor2, res2, hit2 = execute(E1 + [D], {'c'})
        sel = select(res2, 'r')
        r8b[name] = (ncor, sorted(show_star(r) for r in res), [show_star(r) for r in sel])
        out.append(f"{name}: stage 1 saturated {nsat}, correct {ncor}, E1 = {sorted(show_star(r) for r in res)}; "
                   f"stage 2 residuals {sorted(show_star(r) for r in res2)}; after selection {[show_star(r) for r in sel]}")
    out.append("")
    out.append("## R8c: full transcript")
    rows = []
    for vals in (['a', 'b'], ['a', 'b', 'e']):
        for name, t in (("closed a", A_), ("generic", V('v'))):
            r = r8c(vals, t)
            rows.append(r)
            out.append(f"n = {r['n']}, p = {name} (|F| = {r['F']}): stage 1 correct classes {r['cor1']} (n + |F| = {r['n'] + r['F']}); "
                       f"stage 2 saturated {r['sat2']}, nonblank correct {r['nonblank2']} (2^|F| = {2 ** r['F']}), blank {r['blanks2']}; "
                       f"selected {r['selected']} (chi_F = {r['chi']}); three-stage alternative, stage 2 classes {r['cor3']} "
                       f"(n + 2|F| = {r['n'] + 2 * r['F']}), stage 3 classes {r['cor4']} with output {r['out4']}; flattened constellation has the all-zero output: {r['flat_zero']}; bound reached in the staged runs: {r['hit']}; "
                       f"in the flattened search (bounded at 2n + 2 vertices): {r['hit_flat']}")
    out.append("")
    out.append("## Comparison with H7-R8")
    rep = [
        ("R8b: E1 on hit is {empty star, [-r(1)]}", ['[-r(1)]', '[]'], r8b["hit (t = a, g = a)"][1]),
        ("R8b: E1 on miss is {[+c(g)]}", ['[+c(b)]'], r8b["miss (t = a, g = b)"][1]),
        ("R8b: selection gives [-r(1)] on hit, [-r(0)] on miss", [['[-r(1)]'], ['[-r(0)]']],
         [r8b["hit (t = a, g = a)"][2], r8b["miss (t = a, g = b)"][2]]),
        ("R8c: stage 1 has n + |F| correct classes", [r['n'] + r['F'] for r in rows], [r['cor1'] for r in rows]),
        ("R8c: stage 2 has 2^|F| nonblank correct classes", [2 ** r['F'] for r in rows], [r['nonblank2'] for r in rows]),
        ("R8c: plus |F| isolated empty stars", [r['F'] for r in rows], [r['blanks2'] for r in rows]),
        ("R8c: selection leaves exactly [-o(chi_F)]", [[r['chi']] for r in rows], [r['selected'] for r in rows]),
        ("R8c: three-stage alternative, stage 2 count n + 2|F|", [r['n'] + 2 * r['F'] for r in rows], [r['cor3'] for r in rows]),
        ("R8c: three-stage alternative, stage 3 count 1, with the same output", [(1, [r['chi']]) for r in rows], [(r['cor4'], r['out4']) for r in rows]),
        ("R8d: the flattened constellation has the all-zero diagram", [True] * len(rows), [r['flat_zero'] for r in rows]),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: stated {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
