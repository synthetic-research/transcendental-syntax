"""WALK: every computed claim of walkthrough.md, checked with stellar.py.

Run as: python3 -I walk_checks.py   (from the notes folder)

Bounds are stated per check.  stellar.py enumerates connected ray-injective diagrams up
to NMAX vertices, keeps the saturated ones (every linkable port linked) that are correct
(unification with occurs check), and counts classes up to label- and position-preserving
isomorphism.  Where an execution is infinite, the check says which classes the bound
captures and why.
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stellar import *  # noqa
from check_A_examples import conditions  # noqa  (Sep, L1, L2, H2' by their template definitions)

X, Y, Z = V('X'), V('Y'), V('Z')
a, b = Fn('a'), Fn('b')
pc, mc = ray(+1, 'c'), ray(-1, 'c')


def nm(s):
    return neutral(Fn(s))


def star_str(s):
    vals = [r[0] for r in s]
    labs = [r[1] for r in s]
    out = show_star(vals)
    if vals != labs:
        out += '{labels ' + show_star(labs) + '}'
    return out


def const_str(c):
    return ' + '.join(star_str(s) for s in c) if c else '(empty)'


def describe(ex, cls):
    """Vertices, links (with each link's equation) and the solution of one class."""
    st = ex.stars
    vs = ', '.join('v%d=%s' % (v, star_str(st[l])) for v, l in enumerate(cls['labels']))
    es = []
    for (p, q) in cls['matching']:
        rp = st[cls['labels'][p[0]]][p[1]][0]
        rq = st[cls['labels'][q[0]]][q[1]][0]
        es.append('v%d.%d %s -- v%d.%d %s' % (p[0], p[1], show_ray(rp), q[0], q[1], show_ray(rq)))
    def vname(t):
        # variables of the per-vertex renaming are (vertex, name); print them as name_v
        if t[0] == 'v':
            k = t[1]
            return '%s_v%s' % (k[1], k[0]) if isinstance(k, tuple) else str(k)
        if not t[2]:
            return str(t[1])
        return '%s(%s)' % (t[1], ','.join(vname(x) for x in t[2]))
    sol = ', '.join('%s_v%s := %s' % (k[1], k[0], vname(resolve(t, cls['sol'])))
                    for k, t in sorted(cls['sol'].items(), key=lambda kv: str(kv[0])))
    return '%s | links: %s | solution: {%s} | entry %s' % (
        vs, '; '.join(es) if es else 'none', sol, show_star(cls['entry']))


def aut_count(cls):
    """Automorphisms of a class's diagram: label-preserving vertex permutations that map
    the set of links (as pairs of ports, positions kept) onto itself."""
    labels = cls['labels']
    n = len(labels)
    groups = {}
    for v, l in enumerate(labels):
        groups.setdefault(l, []).append(v)
    glist = list(groups.values())
    edges = set(tuple(sorted((p, q))) for (p, q) in cls['matching'])
    count = 0
    for perms in itertools.product(*[itertools.permutations(g) for g in glist]):
        mp = {}
        for g, pg in zip(glist, perms):
            for x, y in zip(g, pg):
                mp[x] = y
        img = set(tuple(sorted(((mp[p[0]], p[1]), (mp[q[0]], q[1])))) for (p, q) in cls['matching'])
        if img == edges:
            count += 1
    return count


def run_bracketing(name, psi, psi2, nmax=6, show_classes=False, show_cond=True):
    ex_psi = Execution(psi, nmax)
    staged = ex_psi.as_constellation()
    U = Execution(list(psi2) + list(psi), nmax)
    S_ = Execution(list(psi2) + staged, nmax)
    print('==', name)
    print('   Psi  =', const_str(psi))
    print("   Psi' =", const_str(psi2))
    if show_cond:
        print('   conditions:', conditions(psi, psi2, ex_psi))
    print('   finite (heuristic, bound %d): Ex(Psi) %s, union %s, staged %s' % (
        nmax, ex_psi.probably_finite(), U.probably_finite(), S_.probably_finite()))
    print('   Ex(Psi)            =', entries_str(ex_psi.entries()))
    print("   U = Ex(Psi' + Psi)     =", entries_str(U.entries()))
    print("   S = Ex(Psi' + Ex(Psi)) =", entries_str(S_.entries()))
    eu, es = set(U.entries()), set(S_.entries())
    print('   E_U \\ E_S =', [show_star(e) for e in sorted(eu - es)],
          '; E_S \\ E_U =', [show_star(e) for e in sorted(es - eu)])
    print('   same counts: %s ; same sets: %s' % (same_counts(U.entries(), S_.entries()),
                                                 same_sets(U.entries(), S_.entries())))
    if show_classes:
        for lab, ex in (('Ex(Psi)', ex_psi), ('union', U), ('staged', S_)):
            for c in ex.classes:
                print('     %s class: %s' % (lab, describe(ex, c)))
    return ex_psi, U, S_


def part1():
    print('\n######## PART 1: failures')
    # P1.1 #194's pair as a bracketing
    run_bracketing('P1.1 #194: competition and consumption', [(pc,), (mc,)], [(mc,)],
                   show_classes=True)
    # P1.2 W1, the (Sep) sets row
    d, e = nm('d'), nm('e')
    run_bracketing('P1.2 W1 = (Sep) sets row: competition only', [(pc, d), (mc,)],
                   [(mc, e), (pc,)], show_classes=True)
    # P1.3 drop-out: K alone, then triple B's right bracketing
    K = (mc, pc, pc, ray(+1, 'e'))
    G = (ray(+1, 'b'), ray(+1, "b'"))
    ex_K = Execution([K], 6)
    print('== P1.3a K = [-c, +c, +c, +e] alone: classes up to 6 vertices:', len(ex_K.classes),
          '; Ex(K) =', entries_str(ex_K.entries()))
    run_bracketing('P1.3b drop-out: Psi = K, Psi\' = [-e]', [K], [(ray(-1, 'e'),)])
    run_bracketing("P1.3c drop-out: triple B's right bracketing, Psi = K + G, Psi' = [-e]",
                   [K, G], [(ray(-1, 'e'),)])
    # P1.4 #290's pair
    run_bracketing("P1.4 #290's pair: instantiation",
                   [(ray(-1, 'c', X), ray(+1, 'e', X)), (ray(+1, 'c', a),)],
                   [(ray(-1, 'e', b),), (nm('d'),)], show_classes=True)
    # P1.5 A', counts only
    run_bracketing("P1.5 A' = [+c] + [-c] against [-c] + [+c]: counts", [(pc,), (mc,)],
                   [(mc,), (pc,)])


def part2():
    print('\n######## PART 2: the conditions')
    # P2.1 the repaired pair: +e(Y) in place of +e(X)
    run_bracketing("P2.1 repaired #290 pair: Psi = [-c(X), +e(Y)] + [+c(a)]",
                   [(ray(-1, 'c', X), ray(+1, 'e', Y)), (ray(+1, 'c', a),)],
                   [(ray(-1, 'e', b),), (nm('d'),)], show_classes=True)
    # P2.2 the (L1)-only and (L2)-only rows of the note's table (W2, W3 in my reading)
    f290 = [(ray(-1, 'c', X), ray(+1, 'e', X)), (ray(+1, 'c', a),)]
    run_bracketing("P2.2 (L1) only: #290's Psi + [+e(b)] against [-e(b)] + [d]",
                   f290 + [(ray(+1, 'e', b),)], [(ray(-1, 'e', b),), (nm('d'),)],
                   show_classes=True)
    run_bracketing("P2.3 (L2) only: #290's Psi against [-e(b)] + [-e(a)] + [d]",
                   f290, [(ray(-1, 'e', b),), (ray(-1, 'e', a),), (nm('d'),)],
                   show_classes=True)
    # P2.4 coincidence: (L2) fails, both sides empty
    q = 'q'
    run_bracketing("P2.4 coincidence: Psi = [-c,+c,+c,+e], Psi' = [-e,+q,+q,-q]",
                   [(mc, pc, pc, ray(+1, 'e'))],
                   [(ray(-1, 'e'), ray(+1, q), ray(+1, q), ray(-1, q))])
    # P2.5 (H2') not necessary
    run_bracketing("P2.5 (H2') fails, identity holds: [-d,+d,+d,+c] + [+c] against [-c]",
                   [(ray(-1, 'd'), ray(+1, 'd'), ray(+1, 'd'), pc), (pc,)], [(mc,)])
    # rigidity spot-check: every class of the finite executions above has one automorphism
    print('== P2.6 automorphisms of every class in the finite executions of P1-P2')
    cases = [
        ([(pc,), (mc,), (mc,)], 6),
        ([(pc, nm('d')), (mc,), (mc, nm('e')), (pc,)], 6),
        ([(ray(-1, 'c', X), ray(+1, 'e', Y)), (ray(+1, 'c', a),), (ray(-1, 'e', b),), (nm('d'),)], 6),
    ]
    for c, nmax in cases:
        ex = Execution(c, nmax)
        print('   %s: %d classes, automorphism counts %s' % (
            const_str(c), len(ex.classes), sorted(aut_count(k) for k in ex.classes)))


def part3():
    print('\n######## PART 3: witness symmetry')
    loop = [(ray(+1, 'b', X), ray(-1, 'b', X))]
    ex = Execution(loop, 5)
    print('== P3.1 the loop [+b(X), -b(X)], bound 5 vertices')
    for c in ex.classes:
        print('   k=%d vertices: entry %s, automorphisms %d, links %s' % (
            c['size'], show_star(c['entry']), aut_count(c),
            sorted(c['matching'])))
    # the symmetric block L = [+b, -b, +e] against [-e, a] + [-e, d]
    L = (ray(+1, 'b'), ray(-1, 'b'), ray(+1, 'e'))
    A = (ray(-1, 'e'), nm('a'))
    D = (ray(-1, 'e'), nm('d'))
    exL = Execution([L], 4)
    print('== P3.2 L = [+b, -b, +e]: classes of L up to 4 vertices (k-cycles C_k)')
    for c in exL.classes:
        print('   C_%d: entry %s, automorphisms %d' % (c['size'], show_star(c['entry']), aut_count(c)))
    print('   conditions against [-e, a] + [-e, d]:', conditions([L], [A, D], exL))
    staged = exL.as_constellation()          # [+e], [+e,+e], [+e,+e,+e], [+e x4]
    S_ = Execution([A, D] + staged, 5)       # centre [+e^k] with k <= 4 leaves: <= 5 vertices
    U = Execution([A, D, L], 8, max_ports=20)  # C_k with k leaves, k <= 4: <= 8 vertices
    print('   staged (bound 5, captures every class with <= 4 leaves):', entries_str(S_.entries()))
    print('   union  (bound 8, captures every class with <= 4 leaves):', entries_str(U.entries()))
    print('   truncated: staged %s, union %s' % (S_.truncated, U.truncated))
    # Burnside: union multiplicity of [a^i d^j] = number of binary necklaces
    from math import comb, gcd

    def necklaces(k, i):
        # number of rotation orbits of words of length k with i letters A
        tot = 0
        for s in range(k):
            g = gcd(s, k)        # rotation by s has g cycles of length k/g
            m = k // g
            if i % m == 0:
                tot += comb(g, i // m)
        return tot // k
    print('   prediction (words C(k,i); necklaces by Burnside):')
    for k in range(1, 5):
        for i in range(k, -1, -1):
            print('     k=%d, [a^%d d^%d]: staged %d, union %d' % (k, i, k - i, comb(k, i), necklaces(k, i)))
    # automorphism groups of the union classes for k = 2, 3
    print('   automorphisms of union classes (by entry, k <= 3):')
    for c in U.classes:
        if c['size'] <= 6:
            nL = sum(1 for l in c['labels'] if l == 2)
            print('     %s: %d copies of L, automorphisms %d' % (show_star(c['entry']), nL, aut_count(c)))


def private_stage(psi, priv, nmax=6):
    return Execution(psi, nmax, sel=set(priv))


def stubs(psi, public):
    """One stub [r, +z, +z, -z] per public template r of psi (z fresh, private)."""
    out = []
    for s in psi:
        for r in s:
            t = r[1]
            if t[0] == 'c' and t[2] in public:
                out.append(((t, t), ray(+1, 'z'), ray(+1, 'z'), ray(-1, 'z')))
    return out


def part4():
    print('\n######## PART 4: templates and values')
    # P4.1 #290's pair as a module: c private, e public
    psi = [(ray(-1, 'c', X), ray(+1, 'e', X)), (ray(+1, 'c', a),)]
    exP = private_stage(psi, {'c'})
    print("== P4.1 #290's pair as a module, c private, e public")
    print('   Ex_P(Psi) =', entries_str(exP.entries()))
    for c in exP.classes:
        print('     class: %s' % describe(exP, c))
    plain = exP.as_constellation()
    labelled = exP.as_constellation(labelled=True)
    st = stubs(psi, {'e'})
    reoblige = [(ray(-1, 'e', Z), ray(+1, 'z'), ray(+1, 'z'), ray(-1, 'z'))]
    cands = {
        'plain residual': plain,
        'plain + template stub': plain + st,
        'plain + re-obliging stub': plain + reoblige,
        'labelled + template stub (K3)': labelled + st,
    }
    for k, v in cands.items():
        print('   %-31s %s' % (k + ':', const_str(v)))
    contexts = {
        '{}': [],
        '[-e(b)] + [d]': [(ray(-1, 'e', b),), (nm('d'),)],
        '[-e(b)]': [(ray(-1, 'e', b),)],
        '[-e(a)]': [(ray(-1, 'e', a),)],
        '[-e(Z)]': [(ray(-1, 'e', Z),)],
        '[+e(a)]': [(ray(+1, 'e', a),)],
    }
    for name, T in contexts.items():
        U = Execution(T + psi, 6)
        line = '   T = %-14s union %-24s' % (name, entries_str(U.entries()))
        for k, K in cands.items():
            E = Execution(T + K, 6)
            line += ' | %s: %s' % (k.split(' ')[0] + ('+re' if 're-' in k else '+st' if 'stub' in k else ''),
                                   'ok' if same_counts(E.entries(), U.entries()) else entries_str(E.entries()))
        print(line)
    # P4.2 drop-out: K with c private, e public
    K = (mc, pc, pc, ray(+1, 'e'))
    exK = private_stage([K], {'c'})
    print('== P4.2 K = [-c,+c,+c,+e] as a module, c private, e public')
    print('   Ex_P(K) =', entries_str(exK.entries()), '(classes up to 6 vertices: %d)' % len(exK.classes))
    stK = stubs([K], {'e'})
    for name, T in {'{}': [], '[-e]': [(ray(-1, 'e'),)], '[-e, m]': [(ray(-1, 'e'), nm('m'))]}.items():
        U = Execution(T + [K], 6)
        E0 = Execution(T + exK.as_constellation(labelled=True), 6)
        E1 = Execution(T + exK.as_constellation(labelled=True) + stK, 6)
        print('   T = %-8s union %-10s without support %-14s with stub %s' % (
            name, entries_str(U.entries()), entries_str(E0.entries()), entries_str(E1.entries())))
    # P4.3 sharing between rays: values must keep it, labels need not
    psi3 = [(ray(-1, 'c', X), ray(+1, 'e', X), ray(+1, 'f', X)), (ray(+1, 'c', Y),)]
    ex3 = private_stage(psi3, {'c'})
    lab3 = ex3.as_constellation(labelled=True)   # labels renamed apart per port
    # a wrong enrichment that also splits the values: rename each value apart
    split = []
    for s in lab3:
        split.append(tuple((r_rename(v, lambda x, i=i: ('s', i, x)), l) for i, (v, l) in enumerate(s)))
    st3 = stubs(psi3, {'e', 'f'})
    print('== P4.3 sharing: Psi = [-c(X), +e(X), +f(X)] + [+c(Y)], c private')
    print('   Ex_P(Psi) =', entries_str(ex3.entries()))
    print('   labelled residual:', const_str(lab3))
    print('   split residual   :', const_str(split))
    for name, T in {'[-e(a)] + [-f(b)]': [(ray(-1, 'e', a),), (ray(-1, 'f', b),)],
                    '[-e(a)] + [-f(a)]': [(ray(-1, 'e', a),), (ray(-1, 'f', a),)],
                    '[-e(a), -f(b)]': [(ray(-1, 'e', a), ray(-1, 'f', b))]}.items():
        U = Execution(T + psi3, 6)
        E1 = Execution(T + lab3 + st3, 6)
        E2 = Execution(T + split + st3, 6)
        print('   T = %-18s union %-14s labelled %-14s split values %s' % (
            name, entries_str(U.entries()), entries_str(E1.entries()), entries_str(E2.entries())))
    # P4.4 I.2's module, as in the note's section 2.4
    zero, one = ZERO, ONE
    i2 = [(ray(+1, 'a', X), ray(+1, 'b', X)), (ray(-1, 'b', zero),), (ray(-1, 'a', Y), ray(+1, 'c', Y))]
    exI = private_stage(i2, {'a', 'b'})
    print("== P4.4 I.2's module, a and b private, c public")
    print('   Ex_P =', entries_str(exI.entries()), '; Ex (all colours) =', entries_str(Execution(i2, 6).entries()))
    stI = stubs(i2, {'c'})
    for name, T in {'{}': [], '[-c(1)]': [(ray(-1, 'c', one),)], '[+c(0)]': [(ray(+1, 'c', zero),)]}.items():
        U = Execution(T + i2, 6)
        E0 = Execution(T + exI.as_constellation(), 6)
        E1 = Execution(T + exI.as_constellation() + stI, 6)
        E2 = Execution(T + exI.as_constellation() + [(ray(-1, 'c', Z), ray(+1, 'z'), ray(+1, 'z'), ray(-1, 'z'))], 6)
        E3 = Execution(T + exI.as_constellation(labelled=True) + stI, 6)
        print('   T = %-8s union %-14s plain %-24s +template stub %-14s +re-obliging stub %-10s labelled+stub %s' % (
            name, entries_str(U.entries()), entries_str(E0.entries()), entries_str(E1.entries()),
            entries_str(E2.entries()), entries_str(E3.entries())))


def part4b():
    # P4.5 the module's own exposed ray loses its partner by drop-out
    psi = [(ray(+1, 'e'),), (ray(-1, 'e'), mc, pc, pc)]
    exP = private_stage(psi, {'c'})
    st = stubs(psi, {'e'})
    print("== P4.5 Psi = [+e] + [-e, -c, +c, +c], c private, e public")
    print('   Ex(Psi) (all colours) =', entries_str(Execution(psi, 6).entries()),
          '; Ex_P(Psi) =', entries_str(exP.entries()))
    print('   stubs:', const_str(st))
    for name, T in {'{}': [], '[-e]': [(ray(-1, 'e'),)], '[+e]': [(ray(+1, 'e'),)]}.items():
        U = Execution(T + psi, 6)
        E0 = Execution(T + exP.as_constellation(labelled=True), 6)
        E1 = Execution(T + exP.as_constellation(labelled=True) + st, 6)
        print('   T = %-6s union %-12s labelled residual alone %-14s with stubs %s' % (
            name, entries_str(U.entries()), entries_str(E0.entries()), entries_str(E1.entries())))


if __name__ == '__main__':
    part1()
    part2()
    part3()
    part4()
    part4b()
