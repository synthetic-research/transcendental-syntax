"""TFa tf3: the ludics routes to G2, at the own location {l}, typed universe with nested sorts,
under P_sh. Evidence only; bounds printed.

(P) Locus Solum Thm 11's route for A + B: the superposition S^+ of a test S of A (its guards put
    under inl) with eps_B under inr when S has no blank star, or with nothing when S has one blank
    star. Checks: S^+ is in (inl G u inr H)^perp whenever S is in G^perp, and inl(s) passes S^+ iff
    s passes S. Also the naive superposition with unequal blank-star counts, which fails.
(X) Basaldella-Faggian Prop 5.1's route for A x B: the lifts S^up (q -> pair(q, y)) and ^up S
    (q -> pair(x, q)). (star): [-l(pair(s,u))] vs S^up has the verdict of [-l_A(s)] vs S, checked
    for every test of tf1's family (malformed and pad variants included), every pair(s, u) in
    T_{AxB} (correlated ones included), and for random tests with an extra R00 site q (beyond the
    interface).
(R) The correlated points and the rectangle condition: for behaviours G, H of 2, the members of
    pair(G, H)^perpperp among the correlated points are those whose instance set contains a
    rectangle [[g]] x [[h]] and lies in [[G]] x [[H]]. Example: G = H = {v}^perpperp (= Var_2):
    pair(v, v) passes every lifted test yet is rejected by the anti-diagonal test.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tfsorts import (ONE, TWO, THREE, Sum, Prod, terms, values, inst, ts, sname, point, test,  # noqa: E402
                     run, cs, ray, pad, STAR, inl, inr, pair, tvars, substitute, Cst, rename_apart)
from tf1_points import families  # noqa: E402
from vh import Var  # noqa: E402

VB = 10
L_, R_ = Cst('l'), Cst('r')


def wf_tests(s):
    T, V, wf, mal, padv = families(s)
    return [(G, k) for G, k in wf]


def all_tests(s):
    T, V, wf, mal, padv = families(s)
    return [test(G, k) for G, k in wf] + [X for _, X in mal] + [X for _, X in padv]


def behaviour(X_pts, s):
    """Theorem 2's formula: the members of X^perpperp among T_s (validated by tf1 (5))."""
    U = frozenset().union(*[inst(x) for x in X_pts]) if X_pts else frozenset()
    return [t for t in terms(s) if inst(t) <= U and any(inst(x) <= inst(t) for x in X_pts)]


def map_guards(X, f, site='l'):
    """Apply f to the guards (+ rays) at the given site only; other rays are left alone."""
    return [[(r[0], r[1], r[2], f(r[3])) if (r[0] == 'ray' and r[1] == +1 and r[2] == site) else r
             for r in st] for st in X]


def part_P():
    print('== (P) Locus Solum Thm 11 route: superposition at A + B ==')
    rng = random.Random(7)
    for A, B in [(TWO, ONE), (TWO, TWO), (THREE, Prod(ONE, ONE)), (Prod(ONE, ONE), TWO)]:
        S_ = Sum(A, B)
        TY = {'l': S_}
        TA = {'l': A}
        bad = n = 0
        naive_bad = 0
        for trial in range(25):
            XA = rng.sample(terms(A), rng.randint(1, 2))
            XB = rng.sample(terms(B), rng.randint(1, 2))
            G, H = behaviour(XA, A), behaviour(XB, B)
            pts = [inl(g) for g in G] + [inr(h) for h in H]
            for Q, k in wf_tests(A):
                if not Q or k > 1:
                    continue
                SA = test(Q, k)
                if not all(run(point(g), SA, TA, VB)[0] for g in G):
                    continue        # S not in G^perp
                n += 1
                plus = [[ray(+1, 'l', inl(q))] for q in Q]
                if k == 0:
                    plus += [[ray(+1, 'l', inr(Var('y', B)))]]
                else:
                    plus += [[]]
                ok_in = all(run(point(p), plus, TY, VB)[0] for p in pts)
                ok_res = all(run(point(inl(s)), plus, TY, VB)[0] == run(point(s), SA, TA, VB)[0]
                             for s in terms(A))
                if not (ok_in and ok_res):
                    bad += 1
                # naive: superpose with a B-test of the other blank count
                naive = [[ray(+1, 'l', inl(q))] for q in Q] + [[ray(+1, 'l', inr(Var('y', B)))]] + \
                        [[] for _ in range(k + 1)]
                if all(run(point(inl(s)), naive, TY, VB)[0] == run(point(s), SA, TA, VB)[0] for s in terms(A)):
                    naive_bad += 1
        print('  %s + %s: %d (behaviour pair, test of G^perp) cases; superposition fails: %d; the naive '
              'superposition with unequal blank counts restricts correctly in %d cases' %
              (sname(A), sname(B), n, bad, naive_bad))


def lift_left(X, B, tag):
    c = itertools.count()
    return map_guards(X, lambda q: pair(q, Var('y%d_%s' % (next(c), tag), B)))


def lift_right(X, A, tag):
    c = itertools.count()
    return map_guards(X, lambda q: pair(Var('y%d_%s' % (next(c), tag), A), q))


def extra_site_tests(s, rng, n):
    """random typed tests at {l, q}, q an R00 site: consumers at l carrying -q/+q rays, plus stars at q."""
    out = []
    pool_q = [L_, R_, Var('z'), Cst('m')]
    T = terms(s)
    for _ in range(n):
        st = []
        Q = []
        for g in rng.sample(T, rng.randint(1, min(3, len(T)))):
            if all(not __import__('vh').unifiable(g, h) for h in Q):
                Q.append(g)
        prof = rng.choice([[], [-1], [+1], [-1, -1]])
        for g in Q:
            st.append([ray(+1, 'l', g)] + [ray(sg, 'q', rng.choice(pool_q)) for sg in prof])
        for _ in range(rng.randint(0, 2)):
            st.append([ray(rng.choice([+1, -1]), 'q', rng.choice(pool_q))])
        if rng.random() < 0.3:
            st.append([])
        out.append(st)
    return out


def part_X():
    print('== (X) Basaldella-Faggian Prop 5.1 route: the lifts and (star) ==')
    rng = random.Random(8)
    for A, B in [(TWO, TWO), (THREE, ONE), (TWO, Prod(ONE, ONE)), (Prod(ONE, ONE), TWO)]:
        P_ = Prod(A, B)
        TY, TA, TB = {'l': P_}, {'l': A}, {'l': B}
        prs = [t for t in terms(P_) if t[0] == 'f']
        corr = [t for t in prs if set(tvars(t[2][0])) & set(tvars(t[2][1]))]
        badL = badR = n = 0
        ovf = 0
        for X in all_tests(A):
            XL = lift_left(X, B, 'a')
            for t in prs:
                s, u = t[2]
                r1, i1 = run(point(t), XL, TY, VB)
                r0, i0 = run(point(s), X, TA, VB)
                ovf += bool(i1.get('overflow')) + bool(i0.get('overflow'))
                n += 1
                badL += (r1 != r0)
        for X in all_tests(B):
            XR = lift_right(X, A, 'b')
            for t in prs:
                s, u = t[2]
                r1, i1 = run(point(t), XR, TY, VB)
                r0, i0 = run(point(u), X, TB, VB)
                ovf += bool(i1.get('overflow')) + bool(i0.get('overflow'))
                n += 1
                badR += (r1 != r0)
        # beyond the interface: tests with an extra R00 site q
        TYq, TAq = {'l': P_}, {'l': A}
        badQ = nq = 0
        for X in extra_site_tests(A, rng, 150):
            XL = lift_left(X, B, 'c')
            for t in rng.sample(prs, min(8, len(prs))):
                r1, i1 = run(point(t), XL, TYq, VB)
                r0, i0 = run(point(t[2][0]), X, TAq, VB)
                ovf += bool(i1.get('overflow')) + bool(i0.get('overflow'))
                nq += 1
                badQ += (r1 != r0)
        print('  %s x %s: %d pair points (%d correlated); (star) left/right mismatches %d/%d of %d; with an '
              'extra site q: %d of %d; overflow %d' % (sname(A), sname(B), len(prs), len(corr), badL, badR, n,
                                                      badQ, nq, ovf))


def part_R():
    print('== (R) correlated points and the rectangle condition, in pair(G, H)^perpperp over 2 x 2 ==')
    A = TWO
    P_ = Prod(A, A)
    TY, TA = {'l': P_}, {'l': A}
    T2 = terms(A)
    allP = all_tests(P_)
    prs = [t for t in terms(P_)]
    rng = random.Random(9)
    bad = 0
    cases = 0
    for trial in range(30):
        XA = rng.sample(T2, rng.randint(1, 2))
        XB = rng.sample(T2, rng.randint(1, 2))
        G, H = behaviour(XA, A), behaviour(XB, A)
        base = [pair(rename_apart(g, 'g'), rename_apart(h, 'h')) for g in G for h in H]
        perp = [X for X in allP if all(run(point(b), X, TY, VB)[0] for b in base)]
        mem = [t for t in prs if all(run(point(t), X, TY, VB)[0] for X in perp)]
        UG = frozenset().union(*[inst(g) for g in G])
        UH = frozenset().union(*[inst(h) for h in H])
        rect = frozenset((a, b) for a in UG for b in UH)
        pred = [t for t in prs if {(x[2][0], x[2][1]) for x in inst(t)} <= rect and
                any({(x[2][0], x[2][1]) for x in inst(pair(rename_apart(g, 'g'), rename_apart(h, 'h')))}
                    <= {(x[2][0], x[2][1]) for x in inst(t)} for g in G for h in H)]
        cases += 1
        if set(map(repr, mem)) != set(map(repr, pred)):
            bad += 1
    print('  30 random behaviour pairs (G, H) of 2: executor membership vs the rectangle formula, mismatches %d'
          % bad)
    v, w = Var('v', A), Var('w', A)
    G = behaviour([v], A)
    print('  G = H = {v}^perpperp = %s' % [ts(g) for g in G])
    base = [pair(v, w)]
    perp = [X for X in allP if all(run(point(b), X, TY, VB)[0] for b in base)]
    lifted = [lift_left(X, A, 'a') for X in all_tests(A) if all(run(point(g), X, TA, VB)[0] for g in G)] + \
             [lift_right(X, A, 'b') for X in all_tests(A) if all(run(point(g), X, TA, VB)[0] for g in G)]
    pvv = pair(v, v)
    print('  pair(v,v): passes all %d lifted tests of G^perp and H^perp: %s; rejected by %d tests of '
          'pair(G,H)^perp, e.g. %s' % (len(lifted), all(run(point(pvv), X, TY, VB)[0] for X in lifted),
                                     sum(1 for X in perp if not run(point(pvv), X, TY, VB)[0]),
                                     [cs(X) for X in perp if not run(point(pvv), X, TY, VB)[0]][:2]))
    a, b = inl(STAR), inr(STAR)
    sep1 = [[ray(+1, 'l', pair(a, b))]]
    sep2 = sep1 + [[]]
    for nm, X in [('[+l(pair(a,b))]', sep1), ('[+l(pair(a,b))] + []', sep2)]:
        print('  separating test %-24s pair(v,w): %s  pair(v,v): %s' %
              (nm, run(point(pair(v, w)), X, TY, VB)[0], run(point(pvv), X, TY, VB)[0]))
    x, y = Var('x', ONE), Var('y', ONE)
    TY1 = {'l': Prod(ONE, ONE)}
    same = all(run(point(pair(x, x)), X, TY1, VB)[0] == run(point(pair(x, y)), X, TY1, VB)[0]
               for X in all_tests(Prod(ONE, ONE)))
    print('  singleton sort: pair(x,x) and pair(x,y) with x, y : 1 get identical verdicts on all of '
          'tf1\'s tests at 1x1: %s' % same)


if __name__ == '__main__':
    t0 = time.time()
    part_P()
    part_X()
    part_R()
    print('time %.1f s' % (time.time() - t0))
