"""Checks of the diagram counts stated in H7-R7 (issue #58, comment 7329289623), and of two
fixtures of H7-R2 and H7-R1 in the same model.

H7-R7 reports no executed computation ("New hand theorems and explicitly supplied comparison
constructions; no Lean proofs").  Its counts are hand claims about saturated and correct
diagrams, in terms of the repository's Lean definitions, which the note cites and does not
restate.  This script computes them in MY MODEL of those definitions (stated in the code below).
A result here is evidence about the note's geometry, not a run of the repository's definitions.

Fixtures (my reading of the note):
* R7a: p = [-c(t)], wires W_i = [+c(X_i), -d_i(X_i)], collector C = [+d_1(g_1), ..., +d_k(g_k),
  -o(1)]; active sites c, d_i.  Calibration: p generic Boolean with g_1 = a, g_2 = b; p = a.
* R7b's counterexample: p = [-c(a)] or [-c(v)] with the controller [+c(b), -o(0)], no wire.
* R7c: every monotone map H from the points of 2 (instance sets {a}, {b}, {a,b}) to subsets of
  the answers {0, 1} is realised by collectors: one collector per answer z and per
  inclusion-minimal F0 with z in H(F0), with one closed guard per y in F0.
* H7-R15's R15c: the collector [+d_1(q), +d_2(w), -o((q, w))] over one generic Boolean point.
* H7-R2's R2e: a generic point [-c(v)], a wire [+c(X), -d(X)], and the identity on 2 either as
  one generic star [+d(w), -o(w)] or as two closed stars.
* H7-R1's R1c: f = [+i(*), -m(v)], g = [+m(w), -n(*)], h = [+n(*), -o(u)], cut at m and at n.

Usage: python3 -I scripts/H7-R7.py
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


def collector_fixture(t, guards):
    stars = [(('-', 'c', t),)]
    for i, _ in enumerate(guards):
        stars.append((('+', 'c', V('X')), ('-', f'd{i}', V('X'))))
    stars.append(tuple(('+', f'd{i}', g) for i, g in enumerate(guards)) + (('-', 'o', ONE),))
    active = {'c'} | {f'd{i}' for i in range(len(guards))}
    return stars, active


def main():
    out = [f"Python {platform.python_version()}", "", "## R7a: the repeated-vertex collector"]
    r7a = {}
    for name, t in (("generic Boolean", V('v')), ("closed a", A_), ("closed b", B_)):
        stars, active = collector_fixture(t, [A_, B_])
        nsat, ncor, res, hit = execute(stars, active)
        r7a[name] = (nsat, ncor)
        out.append(f"p = {name}, guards a and b: saturated classes {nsat}; correct {ncor}; residuals {[show_star(r) for r in res]}; bound reached: {hit}")
    stars, active = collector_fixture(A_, [A_, A_, A_])
    nsat, ncor, res, hit = execute(stars, active)
    out.append(f"p = a, three guards a: saturated classes {nsat}; correct {ncor}; residuals {[show_star(r) for r in res]}")
    # H7-R15's R15c: the same collector with variable guards q, w and the output (q, w)
    stars = [(('-', 'c', V('v')),), (('+', 'c', V('X')), ('-', 'd0', V('X'))), (('+', 'c', V('X')), ('-', 'd1', V('X'))),
             (('+', 'd0', V('q')), ('+', 'd1', V('w')), ('-', 'o', pair(V('q'), V('w'))))]
    nsat15, ncor15, res15, hit15 = execute(stars, {'c', 'd0', 'd1'})
    found15, _ = saturated_diagrams(stars, {'c', 'd0', 'd1'})
    pverts = [sum(1 for lab in labels if lab == 0) for labels, _ in found15.values()]
    out.append(f"H7-R15, R15c: variable guards q, w, output (q, w): saturated classes {nsat15}; correct {ncor15}; "
               f"vertices carrying p in it {pverts}; residuals {[show_star(r) for r in res15]}")
    out.append("")
    out.append("## R7b: dropping discharge")
    r7b = {}
    for name, t in (("a", A_), ("v", V('v'))):
        stars = [(('-', 'c', t),), (('+', 'c', B_), ('-', 'o', ZERO))]
        nsat, ncor, res, hit = execute(stars, {'c'})
        r7b[name] = (nsat, ncor, sorted(show_star(r) for r in res))
        out.append(f"p = [-c({name})] with [+c(b), -o(0)]: saturated classes {nsat}; correct {ncor}; residuals {sorted(show_star(r) for r in res)}")
    out.append("")
    out.append("## R7c: monotone maps on the points of 2")
    points = {'a': A_, 'b': B_, 'ab': V('v')}
    inst = {'a': {'a'}, 'b': {'b'}, 'ab': {'a', 'b'}}
    upsets = [frozenset(u) for u in ([], ['ab'], ['a', 'ab'], ['b', 'ab'], ['a', 'b', 'ab'])]
    tested = bad = 0
    for up0 in upsets:
        for up1 in upsets:
            H = {F: {z for z, up in ((0, up0), (1, up1)) if F in up} for F in points}
            # collectors: for each z, each inclusion-minimal F0 with z in H(F0)
            cols = []
            for z, up in ((0, up0), (1, up1)):
                mins = [F for F in up if not any(inst[G] < inst[F] for G in up)]
                cols += [(z, F0) for F0 in mins]
            for F, t in points.items():
                stars = [(('-', 'c', t),)]
                active = {'c'}
                for ci, (z, F0) in enumerate(cols):
                    rays = []
                    for y in sorted(inst[F0]):
                        site = f'd{ci}{y}'
                        active.add(site)
                        stars.append((('+', 'c', V('X')), ('-', site, V('X'))))
                        rays.append(('+', site, K(y)))
                    stars.append(tuple(rays) + (('-', 'o', K(str(z))),))
                nsat, ncor, res, hit = execute(stars, active)
                support = {int(show(ray[2])) for r in res for ray in r if ray[1] == 'o'}
                tested += 1
                if support != H[F] or hit:
                    bad += 1
    out.append(f"monotone maps {len(upsets) ** 2}; (map, point) cases {tested}; output support differs from H(F) in {bad}")
    const = [bits for bits in itertools.product((0, 1), repeat=3) if (bits[0] == bits[2] and bits[1] == bits[2])]
    out.append(f"single-valued Boolean answers b_F on the three points with b_F = b_G whenever F is inside G: {len(const)} (the two constants)")
    out.append("")
    out.append("## H7-R2, R2e: a generic point through the generic and the split identity")
    wire = (('+', 'c', V('X')), ('-', 'd', V('X')))
    pt = (('-', 'c', V('v')),)
    gen = [pt, wire, (('+', 'd', V('w')), ('-', 'o', V('w')))]
    split = [pt, wire, (('+', 'd', A_), ('-', 'o', A_)), (('+', 'd', B_), ('-', 'o', B_))]
    r2e = {}
    for name, stars in (("generic identity", gen), ("split identity", split)):
        nsat, ncor, res, hit = execute(stars, {'c', 'd'})
        r2e[name] = (nsat, ncor, sorted(show_star(r) for r in res))
        out.append(f"{name}: saturated classes {nsat}; correct {ncor}; residuals {sorted(show_star(r) for r in res)}")
    out.append("")
    out.append("## H7-R1, R1c: the cuts of f, g, h")
    f = (('+', 'i', U_), ('-', 'm', V('v')))
    g = (('+', 'm', V('w')), ('-', 'n', U_))
    h = (('+', 'n', U_), ('-', 'o', V('u')))
    r1c = {}
    for name, stars, active in (("f then g", [f, g], {'m'}), ("g then h", [g, h], {'n'}), ("f, g, h together", [f, g, h], {'m', 'n'})):
        nsat, ncor, res, hit = execute(stars, active)
        r1c[name] = (nsat, ncor, [show_star(r) for r in res])
        out.append(f"{name}: saturated classes {nsat}; correct {ncor}; residuals {[show_star(r) for r in res]}")
    i_gen = (('+', 'i', V('w')), ('-', 'm', V('w')))
    s1, s2 = (('+', 'm', A_), ('-', 'o', A_)), (('+', 'm', B_), ('-', 'o', B_))
    nsat, ncor, res, hit = execute([i_gen, s1, s2], {'m'})
    out.append(f"generic identity then split identity: saturated classes {nsat}; correct {ncor} (the note's m(i, s) = 2)")
    out.append("")
    out.append("## Comparison with the notes")
    rep = [
        ("R7a: one class, correct, for the generic Boolean against a and b", (1, 1), r7a["generic Boolean"]),
        ("R7a: p = a or b fails", [0, 0], [r7a["closed a"][1], r7a["closed b"][1]]),
        ("R15c: exactly one correct saturated class, with two vertices of p", [1, 1, [2]], [nsat15, ncor15, pverts]),
        ("R7b: p = a gives the isolated controller and point", (2, 2), r7b["a"][:2]),
        ("R7b: p = v gives only the linked diagram", (1, 1), r7b["v"][:2]),
        ("R7c: every monotone map realised", 0, bad),
        ("R2e: generic identity one class; split identity two", [(1, 1), (2, 2)], [r2e["generic identity"][:2], r2e["split identity"][:2]]),
        ("R1c: one compatible pair at each cut", [(1, 1), (1, 1)], [r1c["f then g"][:2], r1c["g then h"][:2]]),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: stated {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
