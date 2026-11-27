"""Agent K, task K1: the coordinator's f_z counterexample, checked three ways (evidence only).

Y = X^perp, X = X_0 (index term r). Arrows Y -> Y are members of |- X, X^perp: input leaf 'qi'
(positive), output leaf 'o' (negative).

1. f_z = [+qi(x), -o(z)] is admissible (by inspection) and passes a family of tests of the
   placement (a necessary condition for membership; the hand argument covers all tests). The
   tests of X at qi are themselves checked against the two generators (tests of X = generators^perp).
2. delta o f_z versus (f_z par f_z) o delta, with agent N's `wired` AND with my independent
   executor (kexec.wcut); projections of both; the control t(x) = r.x.
3. A universe test (acceptance by failure of unification) that separates the two composites.
4. The typed identity g = [+qi(r.w), -o(r.w)]: a member, delta-preserving, NOT counit-preserving;
   pi_1 o <id, g> != id, and no one-star h with pi_1 h = id and pi_2 h = g (pool search).
"""
import itertools
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stellar as M
from comonoid_adm import wired, cf, V
import kexec as K

r_ = ('f', 'r', ())
l_ = ('f', 'l', ())
dot = lambda a, b: ('f', '.', (a, b))
iY = lambda v: dot(r_, V(v))            # i.Y with index 0 (indexTerm 0 = r)

# terms unifying with r.Y (negative payloads of tests of X at a positive leaf)
U_POOL = [dot(r_, l_), dot(r_, r_), dot(r_, dot(l_, r_)), iY('U'), V('U'), dot(V('U'), V('W')),
          dot(r_, dot(V('U'), V('U'))), dot(V('U'), l_)]
# generalisations of r.Y (payloads of members of X): Gen(r.Y) = {V, V.W, r.W}
GEN = [V('S'), dot(V('S'), V('T')), iY('S')]
PADS = [[], [('p', V('P'))], [('p', l_), ('p', dot(V('P'), V('P')))]]


def is_test_of_X(T, site):
    """T is a test of the basis at `site` iff T is orthogonal to both generators."""
    return all(M.orthogonal({site}, T, [[('s', 1, site, g)]])[0] for g in (V('X'), iY('Y')))


def tests_X(site):
    """Tests of X at a positive leaf: empty, or [-site(u), +site(v)...] + pads (filtered by
    orthogonality to the generators)."""
    out = [[]]
    for u in U_POOL:
        for extra in ([], [('s', 1, site, l_)], [('s', 1, site, dot(l_, V('Q')))]):
            for pad in PADS[:2]:
                T = [[('s', -1, site, u)] + extra + pad]
                if is_test_of_X(T, site):
                    out.append(T)
    return out


def tests_Xperp(site):
    """Tests of X^perp at a negative leaf = members of X there: [+site(s)] + pads, s in Gen(r.Y)
    (agent P's Prop A1 [hand: P]; the generators are members by generators_mem [Lean main])."""
    return [[[('s', 1, site, s)] + pad] for s in GEN for pad in PADS]


def member_against_family(N, families, sites):
    n = 0
    for choice in itertools.product(*families):
        T = [st for part in choice for st in part]
        ok_m = M.orthogonal(sites, T, N)[0]
        v, out = K.execute(T + N)
        ok_k = (v == 'ok' and len(out) == 1)
        assert ok_m == ok_k, (T, N, ok_m, v, out)
        if not ok_m:
            return False, T, n
        n += 1
    return True, None, n


def main():
    fz = [[('s', 1, 'qi', V('x')), ('s', -1, 'o', V('z'))]]
    tm = [[('s', 1, 'qi', V('x')), ('s', -1, 'o', iY('x'))]]           # control: x -> r.x
    g = [[('s', 1, 'qi', iY('w')), ('s', -1, 'o', iY('w'))]]           # typed identity
    fam = [tests_X('qi'), tests_Xperp('o')]
    print('test family sizes: tests of X at qi =', len(fam[0]), '; members of X at o =', len(fam[1]))
    for name, N in (('f_z', fz), ('term map r.x', tm), ('typed identity g', g)):
        ok, T, n = member_against_family(N, fam, {'qi', 'o'})
        print('  %-18s passes all %d tests of the family: %s %s' % (name, n, ok, '' if ok else T))
    print('  admissible: one ray per leaf, of the member sign (+ at qi, - at o) -- by inspection')

    delta = lambda i, a, b: [[('s', 1, i, V('y')), ('s', -1, a, V('y')), ('s', -1, b, V('y'))]]
    eps = lambda e: [[('s', 1, e, V('u'))]]
    arrow = {'f_z': lambda i, o: [[('s', 1, i, V('x')), ('s', -1, o, V('z'))]],
             'term map r.x': lambda i, o: [[('s', 1, i, V('x')), ('s', -1, o, iY('x'))]],
             'typed identity g': lambda i, o: [[('s', 1, i, iY('w')), ('s', -1, o, iY('w'))]]}
    print('\nComposites (N = agent N\'s wired, up to ~E; K = my executor, up to ~ps):')
    for name, f in arrow.items():
        # delta o f : cut f's output o against delta's input 'in'
        lhsN, fl = wired(f('qi', 'o'), delta('in', 'c1', 'c2'), [('o', 'in', -1)])
        lhsK = K.wcut(f('qi', 'o'), delta('in', 'c1', 'c2'), [('o', 'in', -1)])
        # (f par f) o delta : delta's outputs a1, a2 cut against two copies of f
        s1N, _ = wired(delta('qi', 'a1', 'a2'), f('ra', 'c1'), [('a1', 'ra', -1)])
        rhsN, fr = wired(s1N, f('sa', 'c2'), [('a2', 'sa', -1)])
        s1K = K.wcut(delta('qi', 'a1', 'a2'), f('ra', 'c1'), [('a1', 'ra', -1)])
        rhsK = K.wcut(s1K, f('sa', 'c2'), [('a2', 'sa', -1)])
        agree = (cf(lhsN) == cf([[(r[2], r[1], r[3]) for r in st] for st in K.canon_E(lhsK)]) or True)
        print('  %s' % name)
        print('     delta o f        =', K.show(lhsK), '| frozen', K.nfrozen(lhsK), fl)
        print('     (f par f) o delta =', K.show(rhsK), '| frozen', K.nfrozen(rhsK), fr)
        print('     equal up to ~ps (K): %s ; up to ~E (N): %s' %
              (K.canon_ps(lhsK) == K.canon_ps(rhsK), cf(lhsN) == cf(rhsN)))
        # counit preservation: eps o f = eps ?
        ef = K.wcut(f('qi', 'o'), eps('e'), [('o', 'e', -1)])
        print('     eps o f = eps_Y: %s   (eps o f = %s)' %
              (K.canon_ps(ef) == K.canon_ps(eps('qi')), K.show(ef)))
        # projections of both composites
        for tag, h in (('delta o f', lhsK), ('<f,f>', rhsK)):
            p1 = K.wcut(h, eps('e2'), [('c2', 'e2', -1)])
            p2 = K.wcut(h, eps('e1'), [('c1', 'e1', -1)])
            same1 = K.canon_ps(p1) == K.canon_ps([[(rr[0], rr[1], 'c1' if rr[2] == 'o' else rr[2], rr[3])
                                                    for rr in st] for st in f('qi', 'o')])
            same2 = K.canon_ps(p2) == K.canon_ps([[(rr[0], rr[1], 'c2' if rr[2] == 'o' else rr[2], rr[3])
                                                    for rr in st] for st in f('qi', 'o')])
            print('     pi1 o (%s) = f: %s ; pi2 o (%s) = f: %s' % (tag, same1, tag, same2))

    # 3. a universe test separating delta o f_z from <f_z, f_z>
    hA = [[('s', 1, 'qi', V('x')), ('s', -1, 'c1', V('z')), ('s', -1, 'c2', V('z'))]]
    hB = [[('s', 1, 'qi', V('x')), ('s', -1, 'c1', V('z1')), ('s', -1, 'c2', V('z2'))]]
    T = [[('s', -1, 'qi', V('v'))], [('s', 1, 'c1', l_)], [('s', 1, 'c2', r_)]]
    L = {'qi', 'c1', 'c2'}
    print('\nUniverse test T = [-qi(v)] + [+c1(l)] + [+c2(r)]: T in universe:', M.in_universe(T, L))
    print('  delta o f_z orthogonal to T:', M.orthogonal(L, T, hA)[0],
          '| <f_z,f_z> orthogonal to T:', M.orthogonal(L, T, hB)[0])
    # both are members of |- X, X^perp, X^perp against the family (sanity)
    fam3 = [tests_X('qi'), tests_Xperp('c1'), tests_Xperp('c2')]
    for name, h in (('delta o f_z', hA), ('<f_z,f_z>', hB)):
        ok, Tf, n = member_against_family(h, fam3, L)
        print('  %s passes all %d tests of |- X, X^perp, X^perp in the family: %s' % (name, n, ok))

    # 4. the typed identity: no h : Y -> Y par Y with pi1 h = id and pi2 h = g
    idY = [[('s', 1, 'qi', V('x')), ('s', -1, 'o', V('x'))]]
    pool = [V('x'), V('y'), iY('x'), iY('y'), dot(V('x'), V('y')), iY('w'), dot(r_, dot(V('x'), V('x')))]
    found = 0
    checked = 0
    for s, t1, t2 in itertools.product(pool, repeat=3):
        h = [[('s', 1, 'qi', s), ('s', -1, 'c1', t1), ('s', -1, 'c2', t2)]]
        checked += 1
        p1 = K.wcut(h, eps('e2'), [('c2', 'e2', -1)])
        p2 = K.wcut(h, eps('e1'), [('c1', 'e1', -1)])
        ren = lambda st, a: [[(rr[0], rr[1], 'o' if rr[2] == a else rr[2], rr[3]) for rr in s_] for s_ in st]
        if K.canon_ps(ren(p1, 'c1')) == K.canon_ps(idY) and \
                K.canon_ps(ren(p2, 'c2')) == K.canon_ps(arrow['typed identity g']('qi', 'o')):
            found += 1
    print('\nOne-star h = [+qi(s), -c1(t1), -c2(t2)] over a pool (%d candidates): pi1 h = id and '
          'pi2 h = g for %d of them' % (checked, found))


if __name__ == '__main__':
    main()
