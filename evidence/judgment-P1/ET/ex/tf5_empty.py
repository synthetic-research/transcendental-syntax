"""TFa tf5: G7, the empty type, in the typed universe with nested sorts, under P_sh. Evidence only.

(E) The empty basis: at {l}, every candidate constellation of tf1 (sort 2) fails the blank star []
    or the empty test, so the biorthogonal of the empty set is empty; without blank stars, it fails
    the empty test, [+l(x)] or [-l(y)].
(Z1) Variables at every sort, uninhabited ones included (T_0 = Var_0):
     - 1+0: Bas = {inl *}; [+l(inr(z))] + [] (z : 0) is in Bas^perp and rejects the generic point w;
     - eta-ref fails: id_{1+0} and its one-alternative refinement [+i(inl(x)), -o(inl(x))], which is
       exhaustive over the closed values, are separated by [-i(inr(z))] + [+o(w')];
     - arrows 0 -> B: [+i(z), -o(c)] for closed c, and the empty constellation, pairwise separated.
(Z2) No variable at an uninhabited sort (T_0 = {}):
     - 1+0 satisfies G1 (Bas^perpperp = T_{1+0} within tf1's families);
     - no ray is typed at a 0-leaf, so R00's leaf coverage fails at a 0-entry: no admissible arrow
       into or out of 0, not even an identity;
     - the empty constellation, a vacuous member of |- 0^perp, B, is not stable under composition:
       h o empty is not ~c the empty constellation (the empty test separates them);
     - A + 0 is isomorphic to A: inl and its inverse compose to id_A and (~c) id_{A+0}.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vh  # noqa: E402
from tfsorts import (ONE, TWO, THREE, ZERO_T, Sum, Prod, terms, values, inst, ts, sname, point, test,  # noqa: E402
                     run, cs, ray, pad, STAR, inl, inr, pair, tvars, CONFIG, Cst)
from vh import Var, wired_cut, canon_ps  # noqa: E402

VB = 10


def arrow_tests(A, B, rng, n):
    """typed tests at {i, o}: sequent-shaped ones plus random typed constellations."""
    TA, TB = terms(A), terms(B)
    out = [[]]
    for a in TA:
        out.append(point(a, 'i'))
        out.append(point(a, 'i') + [[]])
        out.append(point(a, 'i') + [[ray(+1, 'o', Var('w', B))]] if TB else point(a, 'i'))
        for d in TB:
            out.append(point(a, 'i') + [[ray(+1, 'o', d)]])
            out.append(point(a, 'i') + [[ray(+1, 'o', d)], []])
    for _ in range(n):
        st = []
        for _ in range(rng.randint(1, 3)):
            rs = []
            for _ in range(rng.randint(0, 2)):
                site = rng.choice(['i', 'o'])
                pool = TA if site == 'i' else TB
                if pool:
                    rs.append(ray(rng.choice([+1, -1]), site, rng.choice(pool)))
            st.append(rs)
        out.append(st)
    return out


def part_E():
    print('== (E) the empty basis at {l} (sort 2) ==')
    from tf1_points import candidates
    TY = {'l': TWO}
    C = candidates(TWO, terms(TWO))
    blank_or_empty = sum(1 for _, _, M in C if run(M, [[]], TY, VB)[0] and run(M, [], TY, VB)[0])
    nb = [[], [[ray(+1, 'l', Var('x', TWO))]], [[ray(-1, 'l', Var('y', TWO))]]]
    no_blank = sum(1 for _, _, M in C if all(run(M, X, TY, VB)[0] for X in nb))
    print('  %d candidates; passing both [] and the empty test: %d; passing the empty test, [+l(x)] and '
          '[-l(y)]: %d' % (len(C), blank_or_empty, no_blank))


def part_Z1():
    print('== (Z1) variables at every sort (T_0 = Var_0) ==')
    CONFIG['empty_vars'] = True
    S10 = Sum(ONE, ZERO_T)
    TY = {'l': S10}
    print('  T_{1+0} = %s; closed values %s' % ([ts(t) for t in terms(S10)], [ts(c) for c in values(S10)]))
    z = Var('z', ZERO_T)
    X = [[ray(+1, 'l', inr(z))], []]
    w = Var('w', S10)
    print('  [+l(inr(z))] + []: passed by inl(*): %s; by w: %s; by inr(z): %s' %
          (run(point(inl(STAR)), X, TY, VB)[0], run(point(w), X, TY, VB)[0], run(point(inr(z)), X, TY, VB)[0]))
    TYa = {'i': S10, 'o': S10}
    idf = [[ray(+1, 'i', w), ray(-1, 'o', w)]]
    x = Var('x', ONE)
    ref = [[ray(+1, 'i', inl(x)), ray(-1, 'o', inl(x))]]
    T = [[ray(-1, 'i', inr(z))], [ray(+1, 'o', Var('w2', S10))]]
    print('  id_{1+0} vs its refinement against %s: %s vs %s' %
          (cs(T), run(idf, T, TYa, VB)[0], run(ref, T, TYa, VB)[0]))
    for B in [ONE, TWO]:
        TYb = {'i': ZERO_T, 'o': B}
        arrows = [('empty', [])] + [('const %s' % ts(c), [[ray(+1, 'i', z), ray(-1, 'o', c)]]) for c in values(B)]
        tests = [point(Var('z1', ZERO_T), 'i') + [[ray(+1, 'o', d)]] for d in values(B)] + \
                [point(Var('z1', ZERO_T), 'i') + [[ray(+1, 'o', Var('u', B))]], []]
        vec = {nm: tuple(run(f, T_, TYb, VB)[0] for T_ in tests) for nm, f in arrows}
        sep = sum(1 for (n1, v1), (n2, v2) in itertools.combinations(vec.items(), 2) if v1 != v2)
        print('  arrows 0 -> %s: %d candidates, pairwise separated pairs %d of %d; verdict vectors %s' %
              (sname(B), len(arrows), sep, len(arrows) * (len(arrows) - 1) // 2, vec))
    CONFIG['empty_vars'] = False


def part_Z2():
    print('== (Z2) no variable at an uninhabited sort (T_0 empty) ==')
    CONFIG['empty_vars'] = False
    S10 = Sum(ONE, ZERO_T)
    TY = {'l': S10}
    from tf1_points import families, candidates
    T, V, wf, mal, padv = families(S10)
    allT = [test(G, k) for G, k in wf] + [X for _, X in mal] + [X for _, X in padv]
    bas = [point(c) for c in V]
    perp = [X for X in allT if all(run(b, X, TY, VB)[0] for b in bas)]
    C = candidates(S10, T)
    mem = [(k, t) for k, t, M in C if all(run(M, X, TY, VB)[0] for X in perp)]
    print('  T_{1+0} = %s; Bas^perp: %d tests; members among %d candidates: %s' %
          (sorted(ts(t) for t in T), len(perp), len(C), [(k, ts(t)) for k, t in mem]))
    z0 = Var('z', ZERO_T)
    print('  is any ray typed at a 0-leaf? [-l(z:0)] typed: %s; [-l(*)] typed: %s' %
          (vh.typed([[ray(-1, 'l', z0)]], {'l': ZERO_T}), vh.typed([[ray(-1, 'l', STAR)]], {'l': ZERO_T})))
    # the empty constellation as an arrow 0 -> B, composed with h : B -> C
    rng = random.Random(13)
    for B, Cs, h in [(TWO, TWO, [[ray(+1, 'd', Var('y', TWO)), ray(-1, 'o', Var('y', TWO))]]),
                     (TWO, ONE, [[ray(+1, 'd', inl(Var('x', ONE))), ray(-1, 'o', STAR)],
                                 [ray(+1, 'd', inr(Var('x', ONE))), ray(-1, 'o', STAR)]])]:
        comp, ncorr, nall, frozen = wired_cut([], h, [('c', 'd', -1)], TY={'c': B})
        TYc = {'i': ZERO_T, 'o': Cs}
        print('  h : %s -> %s = %s;  h o empty = %s (%d correct diagrams, %d frozen rays)' %
              (sname(B), sname(Cs), cs(h), cs(comp), ncorr, frozen))
        fam = [[]] + [[[ray(+1, 'o', d)]] for d in terms(Cs)] + [[[ray(+1, 'o', d)], []] for d in terms(Cs)] + \
              [[[]], [[ray(-1, 'o', d)] for d in values(Cs)]]
        for pr in (True, False):
            ve = [vh.verdict([], X, TYc, VB=VB, pads_are_r00=pr) for X in fam]
            vc = [vh.verdict(comp, X, TYc, VB=VB, pads_are_r00=pr) for X in fam]
            sep = [cs(X) for X, a_, b_ in zip(fam, ve, vc) if a_ != b_]
            print('     pads %s: h o empty typed: %s; tests at {o} separating it from the empty constellation: '
                  '%d of %d, e.g. %s' % ('R00-sorted' if pr else 'exempt from sorting',
                                         vh.typed(comp, TYc, 'full', pr), len(sep), len(fam), sep[:2]))
    # A + 0 isomorphic to A
    for A in [TWO, Prod(ONE, TWO)]:
        A0 = Sum(A, ZERO_T)
        x = Var('x', A)
        inj = [[ray(+1, 'p0', x), ray(-1, 'q0', inl(x))]]
        out = [[ray(+1, 'p0', inl(x)), ray(-1, 'q0', x)]]
        from vharrows import compose
        c1, _, _, _ = compose(((A0,), (A,), out), ((A,), (A0,), inj))
        c2, _, _, _ = compose(((A,), (A0,), inj), ((A0,), (A,), out))
        idA = [[ray(+1, 'p0', x), ray(-1, 'q0', x)]]
        w = Var('w', A0)
        idA0 = [[ray(+1, 'p0', w), ray(-1, 'q0', w)]]
        TYA = {'p0': A, 'q0': A}
        TYA0 = {'p0': A0, 'q0': A0}
        tests = [[[ray(r[1], {'i': 'p0', 'o': 'q0'}[r[2]], r[3]) for r in st] for st in X]
                 for X in arrow_tests(A0, A0, rng, 400)]
        dif = sum(1 for X in tests if run(c2[2], X, TYA0, VB)[0] != run(idA0, X, TYA0, VB)[0])
        print('  A = %s: out o inl = %s, ~ps id_A: %s; inl o out = %s; differences from id_{A+0} on %d typed '
              'tests at {i, o}: %d' % (sname(A), cs(c1[2]), canon_ps(c1[2]) == canon_ps(idA), cs(c2[2]),
                                       len(tests), dif))


if __name__ == '__main__':
    t0 = time.time()
    part_E()
    part_Z1()
    part_Z2()
    print('time %.1f s' % (time.time() - t0))
