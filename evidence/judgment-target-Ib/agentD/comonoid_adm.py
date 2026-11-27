"""Agent N: a commutative par-comonoid on the negative atom in R00's ADMISSIBLE *-polycategory.

Y = X^perp. delta': [Y] -> [Y, Y] is |- X, X^perp, X^perp with the one star [+in(x), -a(x), -b(x)]
(a G-net: sign-tested, degree 1). eps: [Y] -> [] is |- X with the generator [+e(u)] (a member of
the basis, admissible, not sign-tested: degree -1). Composition is the executed wired cut (frozen at
the cut sites). We check the comonoid laws, the comonoid structure on P = Y par Y, that the two
projections are comonoid morphisms with (p1 par p2) o delta'_P = id_P, and that a test of the
universe separates p1 from p2. Then a finite search for the positive atom X (evidence only).
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stellar as M
from a1 import execute, canon

V = lambda n: ('v', n)


def wired(f, g, pairs):
    """Cut f against g: pairs = [(site in f, site in g, member sign in f)]; returns the output
    (stars after ~E-erasure) and the number of rays left frozen (0 means ~E coincides with ~ps)."""
    K = [[('s', -s, sf, V('z')), ('s', s, sg, V('z'))] for sf, sg, s in pairs]
    frozen = {p[0] for p in pairs} | {p[1] for p in pairs}
    X = f + K + g
    verdict, stars = execute(X, frozen)
    assert verdict == 'ok', verdict
    # count free rays at frozen sites (they would stay as plain rays up to ~ps)
    edges, _ = M.links(X)
    linked = {a for e in edges for a in e}
    nfrozen = sum(1 for i, st in enumerate(X) for p, r in enumerate(st)
                  if r[0] == 's' and r[2] in frozen and (i, p) not in linked)
    return [[('s', r[1], r[0], r[2]) for r in st] for st in stars], nfrozen


def rename(stars, mp):
    return [[('s', r[1], mp.get(r[2], r[2]), r[3]) if r[0] == 's' else r for r in st]
            for st in stars]


def cf(stars):
    return canon([[(r[2], r[1], r[3]) for r in st if r[0] == 's'] for st in stars])


def main():
    out = []
    delta = lambda i, a, b: [[('s', 1, i, V('x')), ('s', -1, a, V('x')), ('s', -1, b, V('x'))]]
    eps = lambda e: [[('s', 1, e, V('u'))]]
    ident = lambda i, o: [[('s', 1, i, V('x')), ('s', -1, o, V('x'))]]
    d = delta('in', 'a', 'b')
    # counit laws
    l, fa = wired(d, eps('e'), [('a', 'e', -1)])
    r, fb = wired(d, eps('e'), [('b', 'e', -1)])
    out.append(('eps o_a delta = id', cf(l) == cf(ident('in', 'b')), 'frozen rays', fa))
    out.append(('eps o_b delta = id', cf(r) == cf(ident('in', 'a')), 'frozen rays', fb))
    # coassociativity
    left, _ = wired(d, delta('in2', 'a1', 'a2'), [('a', 'in2', -1)])     # (a1, a2, b)
    right, _ = wired(d, delta('in2', 'b1', 'b2'), [('b', 'in2', -1)])    # (a, b1, b2)
    L = rename(left, {'a1': 'p1', 'a2': 'p2', 'b': 'p3'})
    R = rename(right, {'a': 'p1', 'b1': 'p2', 'b2': 'p3'})
    out.append(('coassociative', cf(L) == cf(R)))
    out.append(('cocommutative', cf(rename(d, {'a': 'b', 'b': 'a'})) == cf(d)))
    # P = Y par Y at sites (pa, pb); its dual X (x) X at (qa, qb)
    dP = [[('s', 1, 'qa', V('x')), ('s', -1, 'a1', V('x')), ('s', -1, 'a2', V('x'))],
          [('s', 1, 'qb', V('y')), ('s', -1, 'b1', V('y')), ('s', -1, 'b2', V('y'))]]
    eP = [[('s', 1, 'ea', V('u'))], [('s', 1, 'eb', V('v'))]]
    p1 = lambda ia, ib, o: [[('s', 1, ia, V('u')), ('s', -1, o, V('u'))], [('s', 1, ib, V('v'))]]
    p2 = lambda ia, ib, o: [[('s', 1, ib, V('u')), ('s', -1, o, V('u'))], [('s', 1, ia, V('v'))]]
    # P's own counit laws and coassociativity, componentwise
    l, _ = wired(dP, eP, [('a1', 'ea', -1), ('b1', 'eb', -1)])
    out.append(('eps_P o_1 delta_P = id_P', cf(l) == cf(ident('qa', 'a2') + ident('qb', 'b2'))))
    for name, pr in (('p1', p1), ('p2', p2)):
        # eps_Y o p = eps_P
        e1, _ = wired(pr('qa', 'qb', 'o'), eps('e'), [('o', 'e', -1)])
        out.append(('eps_Y o %s = eps_P' % name, cf(e1) == cf(eP and [[('s', 1, 'qa', V('u'))],
                                                                       [('s', 1, 'qb', V('v'))]])))
        # delta_Y o p  versus  (p par p) o delta_P
        lhs, _ = wired(pr('qa', 'qb', 'o'), delta('in', 'c1', 'c2'), [('o', 'in', -1)])
        s1, _ = wired(dP, pr('ra', 'rb', 'c1'), [('a1', 'ra', -1), ('b1', 'rb', -1)])
        rhs, _ = wired(s1, pr('sa', 'sb', 'c2'), [('a2', 'sa', -1), ('b2', 'sb', -1)])
        out.append(('%s is a comonoid morphism (delta)' % name, cf(lhs) == cf(rhs)))
    # (p1 par p2) o delta_P = id_P
    s1, _ = wired(dP, p1('ra', 'rb', 'c1'), [('a1', 'ra', -1), ('b1', 'rb', -1)])
    pairing, _ = wired(s1, p2('sa', 'sb', 'c2'), [('a2', 'sa', -1), ('b2', 'sb', -1)])
    out.append(('(p1 par p2) o delta_P = id_P', cf(pairing) ==
                cf(ident('qa', 'c1') + ident('qb', 'c2'))))
    out.append(('p1 != p2', cf(p1('qa', 'qb', 'o')) != cf(p2('qa', 'qb', 'o'))))
    # a test of the universe at {qa, qb, o} separating p1 from p2
    T = [[('s', -1, 'qa', V('w')), ('s', 1, 'o', V('w'))], [('s', -1, 'qb', V('z'))]]
    Lsites = {'qa', 'qb', 'o'}
    ok1 = M.orthogonal(Lsites, T, [[(r[0], r[1], r[2], r[3]) for r in st] for st in p1('qa', 'qb', 'o')])[0]
    ok2 = M.orthogonal(Lsites, T, [[(r[0], r[1], r[2], r[3]) for r in st] for st in p2('qa', 'qb', 'o')])[0]
    out.append(('test T: p1 orthogonal', ok1, 'p2 orthogonal', ok2))
    for row in out:
        print(' ', *row)


def positive_search():
    """Positive atom X: delta' = one star [-in(p0), +a(p1), +b(p2)] (member_count forces one star
    covering the three leaves), eps a one-ray member [-e(q)] of |- X^perp. Payloads from a small
    pool. Necessary membership condition: orthogonal to the tests [+in(V)] + [-a(t1)] + [-b(t2)] with
    t1, t2 in {i.l, i.r, i.Y, W} (i = index 0). Then both counit laws (identity up to ~E)."""
    idx = ('f', 'r', ())                     # indexTerm 0 = r
    dot = lambda a, b: ('f', '.', (a, b))
    l, r = M.colour(0), M.colour(1)
    pool = [V('x'), V('y'), V('z'), dot(idx, V('x')), dot(idx, V('y')), dot(V('x'), V('y'))]
    tests_payloads = [dot(idx, l), dot(idx, r), dot(idx, V('Y')), V('W')]
    member_cands = 0
    counital = 0
    for p0, p1_, p2_ in itertools.product(pool, repeat=3):
        d = [[('s', -1, 'in', p0), ('s', 1, 'a', p1_), ('s', 1, 'b', p2_)]]
        ok = True
        for t1, t2 in itertools.product(tests_payloads, repeat=2):
            T = [[('s', 1, 'in', V('V'))], [('s', -1, 'a', t1)], [('s', -1, 'b', t2)]]
            if not M.orthogonal({'in', 'a', 'b'}, T, d)[0]:
                ok = False
                break
        if not ok:
            continue
        member_cands += 1
        for q in [V('q'), dot(idx, l), dot(idx, r), dot(idx, V('q'))]:
            e = [[('s', -1, 'e', q)]]
            la, _ = wired(d, e, [('a', 'e', 1)])
            lb, _ = wired(d, e, [('b', 'e', 1)])
            ida = [[('s', -1, 'in', V('x')), ('s', 1, 'b', V('x'))]]
            idb = [[('s', -1, 'in', V('x')), ('s', 1, 'a', V('x'))]]
            if cf(la) == cf(ida) and cf(lb) == cf(idb):
                counital += 1
                print('   COUNITAL CANDIDATE for X:', d, e)
    print('  positive atom: one-star candidates passing the test family:', member_cands,
          '| counital pairs found:', counital)


if __name__ == '__main__':
    print('Negative atom Y = X^perp in the admissible *-polycategory:')
    main()
    positive_search()
