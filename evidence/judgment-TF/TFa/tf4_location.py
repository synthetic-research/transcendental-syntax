"""TFa tf4: G0, the location calibrations, for generated types. Evidence only; bounds printed.

(U) VH's untyped test, generalised: in the untyped universe (typing off; typed duality and H3_c
    kept), [+l(t[x := l])] + [] is in Bas^perp and rejects t, for every non-closed t in T_tau.
    In the typed universe the same test is not typed, so it is in no X^perp (X nonempty).
(N) SB's non-exhaustive-basis test [+l(c)] + []: in (Bas - {c})^perp, and it rejects exactly the
    points whose instance set contains c.
(Q) SB's extra-site test, generalised: at L' = {l, q} with q an R00 site, for t with >= 2 closed
    instances c1 != c2, T_t = sum_c [+l(c), -q(r_c)] + [+q(l)], with r_c1 = l and r_c = r otherwise,
    is typed, in U_c, passed by every closed point, and failed by t. Points with one closed instance
    get the same verdicts as that instance on random tests at L'.
(T) Control: a case-typed extra site q (sort 2 or 1). Random typed tests at {l, q}; within the
    family, Bas^perp is computed, and every typed point is checked against it.
"""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vh  # noqa: E402
from tfsorts import (ONE, TWO, THREE, Sum, Prod, terms, values, inst, ts, sname, point, test,  # noqa: E402
                     run, cs, ray, pad, STAR, inl, inr, pair, tvars, substitute, Cst, CONFIG)
from vh import Var, verdict  # noqa: E402

VB = 10
L_, R_, M_ = Cst('l'), Cst('r'), Cst('m')
SORTS = [TWO, THREE, Prod(ONE, ONE), Prod(TWO, ONE), Sum(ONE, Prod(ONE, ONE)), Prod(TWO, TWO)]


def part_U():
    print('== (U) VH\'s untyped test, generalised ==')
    for s in SORTS:
        TY = {'l': s}
        V = values(s)
        bad = 0
        n = 0
        typed_any = 0
        for t in terms(s):
            vs = sorted(tvars(t))
            if not vs:
                continue
            n += 1
            junk = substitute(t, {vs[0]: L_})
            X = [[ray(+1, 'l', junk)], []]
            in_bas = all(verdict(point(c), X, TY, typing='none') for c in V)
            rej = not verdict(point(t), X, TY, typing='none')
            if not (in_bas and rej):
                bad += 1
            typed_any += any(verdict(point(c), X, TY) for c in V)
        print('  %-8s %d non-closed points: junk test in Bas^perp (untyped) and rejecting the point: failures %d;'
              ' typed universe: passed by some closed point in %d cases' % (sname(s), n, bad, typed_any))


def part_N():
    print('== (N) SB\'s non-exhaustive-basis test [+l(c)] + [] ==')
    for s in SORTS:
        TY = {'l': s}
        V = values(s)
        bad = 0
        for c in V:
            X = [[ray(+1, 'l', c)], []]
            ok_in = all(run(point(d), X, TY, VB)[0] for d in V if d != c)
            for t in terms(s):
                if run(point(t), X, TY, VB)[0] != (c not in inst(t)):
                    bad += 1
            bad += not ok_in
        print('  %-8s |V|=%d: failures %d' % (sname(s), len(V), bad))


def sb_test(s, c1):
    st = []
    for c in values(s):
        st.append([ray(+1, 'l', c), ray(-1, 'q', L_ if c == c1 else R_)])
    st.append([ray(+1, 'q', L_)])
    return st


def rand_q_tests(s, rng, n, qsort=None):
    """random tests at {l, q}: consumer stars at l (pairwise non-unifiable guards) with the same q-profile,
    plus stars at q; q is an R00 site (qsort None) or case-typed of sort qsort."""
    out = []
    T = terms(s)
    if qsort is None:
        pool = [L_, R_, M_, Var('z')]
    else:
        pool = list(terms(qsort))
    for _ in range(n):
        Q = []
        for g in rng.sample(T, rng.randint(1, min(4, len(T)))):
            if all(not vh.unifiable(g, h) for h in Q):
                Q.append(g)
        prof = rng.choice([[-1], [+1], [-1, +1], []])
        st = [[ray(+1, 'l', g)] + [ray(sg, 'q', rng.choice(pool)) for sg in prof] for g in Q]
        for _ in range(rng.randint(0, 2)):
            st.append([ray(rng.choice([+1, -1]), 'q', rng.choice(pool))])
        if rng.random() < 0.2:
            st.append([])
        out.append(st)
    return out


def part_Q():
    print('== (Q) SB\'s extra-site test, generalised, at L\' = {l, q} (q an R00 site) ==')
    rng = random.Random(11)
    for s in SORTS:
        TY = {'l': s}
        V = values(s)
        bad = n = 0
        multi = [t for t in terms(s) if len(inst(t)) >= 2]
        single = [t for t in terms(s) if len(inst(t)) == 1]
        for t in multi:
            c1 = sorted(inst(t), key=repr)[0]
            X = sb_test(s, c1)
            ok = all(run(point(c), X, TY, VB)[0] for c in V)
            r, info = run(point(t), X, TY, VB)
            n += 1
            if not ok or r:
                bad += 1
        fam = rand_q_tests(s, rng, 300)
        bas = [X for X in fam if all(run(point(c), X, TY, VB)[0] for c in V)]
        diff = 0
        for t in single:
            (c,) = inst(t)
            diff += sum(1 for X in fam if run(point(t), X, TY, VB)[0] != run(point(c), X, TY, VB)[0])
        mem = [t for t in terms(s) if all(run(point(t), X, TY, VB)[0] for X in bas + [sb_test(s, sorted(inst(u), key=repr)[0]) for u in multi])]
        print('  %-8s %d points with >= 2 instances: SB-type test fails to reject or is not passed by Bas: %d;'
              ' %d single-instance points differ from their instance on %d of 300 random L\'-tests;'
              ' single-star members at L\' (random family + SB tests): %s' %
              (sname(s), n, bad, len(single), diff, [ts(t) for t in mem]))
    print('  e.g. at 2:  T = %s' % cs(sb_test(TWO, inl(STAR))))


def part_T():
    print('== (T) control: a case-typed extra site q ==')
    rng = random.Random(12)
    for s, qs in [(TWO, TWO), (TWO, ONE), (THREE, TWO), (Prod(TWO, TWO), TWO)]:
        TY = {'l': s, 'q': qs}
        V = values(s)
        fam = rand_q_tests(s, rng, 400, qsort=qs)
        fam.append([[ray(+1, 'l', c), ray(-1, 'q', d)] for c, d in zip(V, itertools.cycle(values(qs)))] +
                   [[ray(+1, 'q', values(qs)[0])]])
        over = 0
        bas = []
        for X in fam:
            rs = [run(point(c), X, TY, VB) for c in V]
            over += sum(1 for r in rs if r[1].get('overflow'))
            if all(r[0] for r in rs):
                bas.append(X)
        rej = {}
        for t in terms(s):
            for X in bas:
                r, info = run(point(t), X, TY, VB)
                over += bool(info.get('overflow'))
                if not r:
                    rej.setdefault(ts(t), cs(X))
        print('  %-8s q:%s  %d random tests, %d in Bas^perp; typed points rejected by one of them: %d %s; overflow %d'
              % (sname(s), sname(qs), len(fam), len(bas), len(rej), list(rej.items())[:2], over))


def part_C():
    """A cyclic test with case-typed extra sites q, q' (sort 2): the split at l carries -q and -q'
    rays, and C = [+q(x), +q'(x)] closes a cycle. Covers of the cycle replicate the point; a closed
    point forces every copy of the split to the same alternative, which C forbids, while the copies
    of the generic point may alternate. Hand: closed points get 0 + 1 (blank) = 1 class; the generic
    point gets infinitely many (every even cover is correct, with distinct shadows)."""
    print('== (C) a cyclic test with case-typed extra sites q, q\' (sort 2) ==')
    a, b = inl(STAR), inr(STAR)
    TY = {'l': TWO, 'q': TWO, 'qq': TWO}
    x = Var('x', TWO)
    T = [[ray(+1, 'l', a), ray(-1, 'q', a), ray(-1, 'qq', b)],
         [ray(+1, 'l', b), ray(-1, 'q', b), ray(-1, 'qq', a)],
         [ray(+1, 'q', x), ray(+1, 'qq', x)], []]
    print('  T = %s' % cs(T))
    for VBx in (6, 8, 10, 12):
        row = []
        for nm, t in [('a', a), ('b', b), ('v', Var('v', TWO)), ('inl(x)', inl(Var('y', ONE)))]:
            r, info = run(point(t), T, TY, VBx)
            row.append('%s: pass=%s diagrams=%d classes=%d overflow=%s' %
                       (nm, r, info.get('n_diagrams', -1), info.get('n_classes', -1), info.get('overflow')))
        print('  VB=%2d  %s' % (VBx, ' | '.join(row)))


if __name__ == '__main__':
    t0 = time.time()
    part_U()
    part_N()
    part_Q()
    part_T()
    part_C()
    print('time %.1f s' % (time.time() - t0))
