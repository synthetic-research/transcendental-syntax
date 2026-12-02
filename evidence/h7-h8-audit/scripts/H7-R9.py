"""Checks of the diagram counts stated in H7-R9 (issue #58, comment 7338819159).

H7-R9 reports no executed computation ("New hand theorem and typed phase protocol, not Lean
verified").  Its counts are hand claims about saturated and correct diagrams, in terms of the
repository's Lean definitions, which the note cites and does not restate.  This script computes
them in MY MODEL of those definitions (stated in the code below).  A result here is evidence
about the note's geometry, not a run of the repository's definitions.  Freezing is not modelled:
a ray at an inactive site simply stays in the residual star.

Fixtures (my reading of the note):
* R9a, stage 1: p = [-c(t)]; for j = 1, 2, 3 a wire W_j = [+c(X), -d_j(X)] and
  P_1 = [+d_1(y), -o(1)], P_2 = [+d_2(y), -s(a)], P_3 = [+d_3(y), -u(b)]; active c, d_j.
  Stage 2: the residual stars plus D = [+s(x), +u(x), -o(0)]; active s, u.
* R9b: D is in the constellation from the start; phase 1 has active sites c, d_j only.
* R9c: values y_1..y_n; per value three paths as in R9a with outputs [-r_i(1)], [-s_i(a)],
  [-u_i(b)]; phase 2 adds D_i = [+s_i(x_i), +u_i(x_i), -r_i(0)] and the collector
  C = [+r_1(z_1), ..., +r_n(z_n), -o(z_1, ..., z_n)]; active s_i, u_i, r_i.
* R9d: all controllers active from the start (one query); the two partial-signal fixtures.

Usage: python3 -I scripts/H7-R9.py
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


def r9a(t, y):
    stars = [(('-', 'c', t),)]
    outs = [('o', ONE), ('s', A_), ('u', B_)]
    for j, (site, val) in enumerate(outs, 1):
        stars += [(('+', 'c', V('X')), ('-', f'd{j}', V('X'))), (('+', f'd{j}', y), ('-', site, val))]
    return stars, {'c', 'd1', 'd2', 'd3'}


D = (('+', 's', V('x')), ('+', 'u', V('x')), ('-', 'o', ZERO))


def r9c(vals, t):
    n = len(vals)
    F = [y for y in vals if unify(t, K(y), {}) is not None]
    stars = [(('-', 'c', t),)]
    act1 = {'c'}
    for i, y in enumerate(vals):
        for j, (site, val) in enumerate(((f'r{i}', ONE), (f's{i}', A_), (f'u{i}', B_))):
            d = f'd{i}{j}'
            act1.add(d)
            stars += [(('+', 'c', V('X')), ('-', d, V('X'))), (('+', d, K(y)), ('-', site, val))]
    Ds = [(('+', f's{i}', V('x')), ('+', f'u{i}', V('x')), ('-', f'r{i}', ZERO)) for i in range(n)]
    C = tuple(('+', f'r{i}', V(f'z{i}')) for i in range(n)) + (('-', 'o', tup(V(f'z{i}') for i in range(n))),)
    act2 = {f'{k}{i}' for k in 'sur' for i in range(n)}
    nsat1, ncor1, res1, hit1 = execute(stars, act1)
    E1 = [unvar(r) for r in res1]
    nsat2, ncor2, res2, hit2 = execute(E1 + Ds + [C], act2)
    outputs = sorted({show(ray[2]) for r in res2 for ray in r if ray[1] == 'o'})
    # all controllers present from the start, phase 1 restricted to c, d
    nsat1b, ncor1b, res1b, hit1b = execute(stars + Ds + [C], act1)
    # three-stage alternative: decode each bit first (no collector)
    nsat3, ncor3, res3, hit3 = execute(E1 + Ds, {f'{k}{i}' for k in 'su' for i in range(n)})
    return dict(n=n, h=len(F), sat1=nsat1, cor1=ncor1, sat2=nsat2, cor2=ncor2, outputs=outputs,
                chi=show(tup(ONE if y in F else ZERO for y in vals)), cor1b=ncor1b, cor3=ncor3, inc3=nsat3 - ncor3,
                hit=hit1 or hit2 or hit1b or hit3)


def main():
    out = [f"Python {platform.python_version()}", "", "## R9a: one Boolean query"]
    r9 = {}
    for name, t, y in (("hit (t = a, y = a)", A_, A_), ("hit (t generic, y = b)", V('v'), B_), ("miss (t = a, y = b)", A_, B_)):
        stars, active = r9a(t, y)
        nsat, ncor, res, hit = execute(stars, active)
        E1 = [unvar(r) for r in res]
        nsat2, ncor2, res2, hit2 = execute(E1 + [D], {'s', 'u'})
        # R9b: D present from the start
        nsatb, ncorb, resb, hitb = execute(stars + [D], active)
        nsatb2, ncorb2, resb2, hitb2 = execute([unvar(r) for r in resb], {'s', 'u'})
        # R9d: everything active from the start
        nsatf, ncorf, resf, hitf = execute(stars + [D], active | {'s', 'u'})
        r9[name] = dict(sat1=nsat, cor1=ncor, sat2=nsat2, cor2=ncor2, out2=[show_star(r) for r in res2],
                        cor1b=ncorb, out2b=[show_star(r) for r in resb2], flat=(nsatf, ncorf, [show_star(r) for r in resf]))
        out.append(f"{name}: stage 1 saturated {nsat}, correct {ncor}; stage 2 saturated {nsat2}, correct {ncor2}, residuals {[show_star(r) for r in res2]}")
        out.append(f"   R9b (D present from the start): phase 1 correct {ncorb}; phase 2 residuals {[show_star(r) for r in resb2]}")
        out.append(f"   R9d (all active at once): saturated {nsatf}, correct {ncorf}, residuals {[show_star(r) for r in resf]}")
    out.append("")
    out.append("## R9c: full transcript")
    rows = []
    for vals in (['a', 'b'], ['a', 'b', 'e']):
        for name, t in (("closed a", A_), ("generic", V('v'))):
            r = r9c(vals, t)
            rows.append(r)
            out.append(f"n = {r['n']}, p = {name} (h = {r['h']}): phase 1 saturated {r['sat1']} (3n = {3 * r['n']}), correct {r['cor1']} (3h = {3 * r['h']}); "
                       f"phase 2 saturated {r['sat2']} (2^h = {2 ** r['h']}), correct {r['cor2']}, output {r['outputs']} (chi_F = {r['chi']}); "
                       f"all controllers from the start: phase 1 correct {r['cor1b']} (3h + n + 1 = {3 * r['h'] + r['n'] + 1}); "
                       f"three-stage: bit stage correct {r['cor3']}, incorrect {r['inc3']}; bound reached: {r['hit']}")
    out.append("")
    out.append("## R9d: partial signals")
    tokens = [(('-', 'o', ONE),), (('-', 's', A_),)]
    nsat, ncor, res, hit = execute(tokens + [D], {'s', 'u'})
    partial = sorted(show_star(r) for r in res)
    out.append(f"only the token -s(a) present: residuals {partial}")
    D2 = (('+', 's', V('x')), ('+', 'u', V('x2')), ('-', 'o', ZERO))
    nsat, ncor, res, hit = execute([(('-', 'o', ONE),), (('-', 's', A_),), (('-', 'u', B_),), D2], {'s', 'u'})
    indep = sorted(show_star(r) for r in res)
    out.append(f"both gate tokens, default with independent variables: residuals {indep}")
    out.append("")
    out.append("## Comparison with H7-R9")
    hit_, miss_ = r9["hit (t = a, y = a)"], r9["miss (t = a, y = b)"]
    rep = [
        ("R9a stage 1: three saturated classes; all correct iff hit", [(3, 3), (3, 0)], [(hit_['sat1'], hit_['cor1']), (miss_['sat1'], miss_['cor1'])]),
        ("R9a stage 2 on hit: exactly one correct class, output [-o(1)]", [1, ['[-o(1)]']], [hit_['cor2'], hit_['out2']]),
        ("R9a stage 2 on miss: D alone, answer 0 with two unlinked gate rays", [1, ['[+s(_), +u(_), -o(0)]']], [miss_['cor2'], miss_['out2']]),
        ("R9b: same outputs with D present from the start", [['[-o(1)]'], ['[+s(_), +u(_), -o(0)]']], [hit_['out2b'], miss_['out2b']]),
        ("R9d: all active at once: hit keeps [-o(1)], miss has no correct diagram", [['[-o(1)]'], []], [hit_['flat'][2], miss_['flat'][2]]),
        ("R9c phase 1: 3n saturated, 3h correct", [(3 * r['n'], 3 * r['h']) for r in rows], [(r['sat1'], r['cor1']) for r in rows]),
        ("R9c phase 2: 2^h saturated, exactly one correct", [(2 ** r['h'], 1) for r in rows], [(r['sat2'], r['cor2']) for r in rows]),
        ("R9c phase 2 output chi_F", [[r['chi']] for r in rows], [r['outputs'] for r in rows]),
        ("R9c all-controller schedule: 3h + n + 1", [3 * r['h'] + r['n'] + 1 for r in rows], [r['cor1b'] for r in rows]),
        ("R9c three-stage: n correct classes, h incorrect default diagrams", [(r['n'], r['h']) for r in rows], [(r['cor3'], r['inc3']) for r in rows]),
        ("R9d: only -s(a): default with answer 0 coexists with answer 1", ['[+u(a), -o(0)]', '[-o(1)]'], partial),
        ("R9d: independent variables: default also succeeds", True, '[-o(0)]' in indep and '[-o(1)]' in indep),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: stated {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
