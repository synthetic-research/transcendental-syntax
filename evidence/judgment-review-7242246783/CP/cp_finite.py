"""CP, closed-point criterion: finite generated types, on VH's executor (vh.py) with TFa's nested
sorts (tfsorts.py), both copied unchanged. Evidence only.

For each type tau at L = {l : tau}:
  (1) Lemma B / Theorem 1: verdicts, shadow-class counts and diagram counts of every point against
      every test (G, k) of a family (closed-guard tests for every subset of V, k <= 2, plus random
      antichains of non-ground guards), against the instance-set predictions
        classes = [G empty or t meets G] + k,  diagrams = (1 if G empty else #guards met) + k.
  (2) the pass/fail preorder is equality of instance sets (discrete);
  (3) the class-count order is instance containment, and its minimal points are the closed ones;
  (4) multiplicity: a point has exactly one correct saturated diagram against every exhaustive
      split iff it is closed (up to =c); the unrefined ('exact') count agrees;
  (5) isolation: p is not in (P - [p])^perp-perp iff |inst p| = 1; every generating set contains
      the closed classes (all subsets of classes enumerated); and the classes of points with one
      instance generate;
  (6) the copy law at points: delta o p (executed) =c <p, p> iff |inst p| = 1;
  (7) the closure principle at points under plain execution: the full ground split of id applied
      to p gives |inst p| stars, so it is a point iff |inst p| = 1.
"""
import itertools
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import vh  # noqa: E402
import tfsorts as T  # noqa: E402
from tfsorts import (ONE, TWO, THREE, Prod, Sum, terms, inst, values, point, test,  # noqa: E402
                     ray, pair, ts, cs, rename_apart, pairwise_nonunifiable)

random.seed(20261130)
FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print('  MISMATCH:', msg)


def run(M, Tst, TY, counting='shadow', VB=10):
    res, info = vh.verdict(M, Tst, TY, VB=VB, counting=counting, detail=True)
    return res, info


def meets(t, G):
    it = inst(t)
    return [g for g in G if it & inst(g)]


def antichains(gs, maxsize, n, rng):
    out = []
    tries = 0
    while len(out) < n and tries < 50 * n:
        tries += 1
        k = rng.randint(1, maxsize)
        G = rng.sample(gs, min(k, len(gs)))
        if pairwise_nonunifiable(G):
            out.append(G)
    return out


def study(tau, name, n_random=40, enumerate_subsets=True):
    print('=' * 78)
    print('type', name, '=', tau)
    t0 = time.time()
    TY = {'l': tau}
    V = list(values(tau))
    P = terms(tau)
    print('  closed values:', len(V), '  terms (points) up to renaming:', len(P))
    # tests: closed-guard tests for every subset U of V, k = 0, 1, 2
    tests = []
    for r in range(len(V) + 1):
        for U in itertools.combinations(V, r):
            for k in (0, 1, 2):
                tests.append((list(U), k, 'closed'))
    # random antichains of arbitrary guards (non-ground included)
    rng = random.Random(len(V) * 7919 + len(P))
    for G in antichains(P, 3, n_random, rng):
        for k in (0, 1):
            tests.append((G, k, 'random'))
    print('  tests:', len(tests))
    rows = {}        # point index -> tuple of verdicts
    crow = {}        # point index -> tuple of class counts
    drow = {}        # point index -> tuple of diagram counts
    n_pairs = 0
    for pi, t in enumerate(P):
        vr, cr, dr = [], [], []
        for (G, k, kind) in tests:
            res, info = run(point(t), test(G, k), TY)
            n_pairs += 1
            check(not info.get('why'), 'universe refused %s vs %s' % (ts(t), cs(test(G, k))))
            check(not info.get('overflow'), 'overflow %s' % ts(t))
            m = meets(t, G)
            pred_cls = (1 if (not G or m) else 0) + k
            pred_dia = (1 if not G else len(m)) + k
            pred_pass = (pred_cls == 1)
            check(res == pred_pass, 'verdict %s vs %s' % (ts(t), cs(test(G, k))))
            check(info['n_classes'] == pred_cls,
                  'classes %s vs %s: %s != %s' % (ts(t), cs(test(G, k)), info['n_classes'], pred_cls))
            check(info['n_diagrams'] == pred_dia,
                  'diagrams %s vs %s: %s != %s' % (ts(t), cs(test(G, k)), info['n_diagrams'], pred_dia))
            vr.append(res)
            cr.append(info['n_classes'])
            dr.append(info['n_diagrams'])
        rows[pi], crow[pi], drow[pi] = tuple(vr), tuple(cr), tuple(dr)
    print('  (1) point-test pairs run:', n_pairs, ' mismatches so far:', len(FAIL))

    I = {pi: inst(t) for pi, t in enumerate(P)}
    closed = {pi for pi in I if len(I[pi]) == 1}
    # (2) pass/fail preorder
    bad = 0
    for a in I:
        for b in I:
            pre = all((not x) or y for x, y in zip(rows[a], rows[b]))
            if pre != (I[a] == I[b]):
                bad += 1
    check(bad == 0, 'pass/fail preorder is not instance-set equality (%d pairs)' % bad)
    print('  (2) pass/fail preorder = equality of instance sets on all', len(I) ** 2, 'pairs:',
          'yes' if bad == 0 else 'NO')
    # (3) class-count order
    bad = 0
    for a in I:
        for b in I:
            le = all(x <= y for x, y in zip(crow[a], crow[b]))
            if le != (I[a] <= I[b]):
                bad += 1
    check(bad == 0, 'count order is not instance containment (%d pairs)' % bad)
    minimal = {a for a in I if not any(I[b] < I[a] for b in I)}
    check(minimal == closed, 'minimal points are not the closed ones')
    print('  (3) count order = instance containment:', 'yes' if bad == 0 else 'NO',
          '; minimal points = points with one instance:', minimal == closed,
          '(%d of %d points)' % (len(closed), len(P)))
    # (4) multiplicity against exhaustive splits (tests passed by every point)
    cop = [j for j in range(len(tests)) if all(rows[a][j] for a in I)]
    exh = [j for j in cop if tests[j][0]]       # non-empty co-points
    mult_ok = {a for a in I if all(drow[a][j] == 1 for j in exh)}
    check(mult_ok == closed, 'multiplicity criterion differs from closedness')
    glob_ok = set()
    for a in I:
        ok = True
        for j in exh:
            G, k, _ = tests[j]
            res, info = run(point(P[a]), test(G, k), TY, counting='exact')
            ok = ok and res
        if ok:
            glob_ok.add(a)
    check(glob_ok == closed, 'unrefined (exact) pole on co-points differs from closedness')
    print('  (4) co-points in the family:', len(cop), '(non-empty:', len(exh), ');',
          'one diagram against every exhaustive split iff closed:', mult_ok == closed,
          '; unrefined count passes every exhaustive split iff closed:', glob_ok == closed)
    # (5) isolation and least generating set, from the executor's verdict matrix
    cls = {}
    for a in I:
        cls.setdefault(rows[a], []).append(a)
    reps = [v[0] for v in cls.values()]
    allpts = set(I)

    def perp(X):
        return [j for j in range(len(tests)) if all(rows[x][j] for x in X)]

    def biperp(X):
        Tj = perp(X)
        return {a for a in allpts if all(rows[a][j] for j in Tj)}

    iso = set()
    for a in I:
        rest = [b for b in I if rows[b] != rows[a]]
        if a not in biperp(rest):
            iso.add(a)
    check(iso == closed, 'isolated points differ from closed points')
    bas = [a for a in reps if a in closed]
    gen_bas = biperp([b for b in I if b in closed]) == allpts
    check(gen_bas, 'closed points do not generate')
    print('  (5) classes of points:', len(reps), '; isolated = closed:', iso == closed,
          '; closed points generate the type:', gen_bas)
    if enumerate_subsets:
        n_gen = 0
        n_bad = 0
        for r in range(len(reps) + 1):
            for X in itertools.combinations(reps, r):
                members = [b for a in X for b in cls[rows[a]]]
                if X and biperp(members) == allpts:
                    n_gen += 1
                    if not set(bas) <= set(X):
                        n_bad += 1
        check(n_bad == 0, 'a generating set misses a closed class')
        print('      all %d subsets of classes enumerated: %d generate, and every one contains '
              'the %d closed classes: %s' % (2 ** len(reps), n_gen, len(bas), n_bad == 0))
    # (6) copy law at points
    TY2 = {'l': tau, 'i': tau, 'o': Prod(tau, tau)}
    x = ('v', 'x', tau)
    delta = [[ray(+1, 'i', x), ray(-1, 'o', pair(x, x))]]
    V2 = list(values(Prod(tau, tau)))
    probes = [([c], k) for c in V2 for k in (0, 1)] + [([], 0)]
    cl_ok = set()
    for a in I:
        t = P[a]
        comp, ncor, _, frozen = vh.wired_cut(point(t), delta, [('l', 'i', -1)], TY=TY2)
        check(ncor == 1 and frozen == 0 and len(comp) == 1, 'delta o p not one star for %s' % ts(t))
        dp = [[ray(-1, 'o', r[3]) for r in comp[0]]]
        pp = [[ray(-1, 'o', pair(t, rename_apart(t, 'second')))]]
        same = True
        for G, k in probes:
            r1 = vh.verdict(dp, test(G, k, site='o'), {'o': Prod(tau, tau)})
            r2 = vh.verdict(pp, test(G, k, site='o'), {'o': Prod(tau, tau)})
            same = same and (r1 == r2)
        if same:
            cl_ok.add(a)
    check(cl_ok == closed, 'copy law at points differs from closedness')
    print('  (6) copy law delta o p =c <p,p> (%d probes each) iff closed:' % len(probes),
          cl_ok == closed)
    # (7) closure principle at points, plain execution, full ground split of id
    eta = [[ray(+1, 'i', c), ray(-1, 'o', c)] for c in V]
    TY3 = {'l': tau, 'i': tau, 'o': tau}
    cp_ok = set()
    for a in I:
        comp, ncor, _, _ = vh.wired_cut(point(P[a]), eta, [('l', 'i', -1)], TY=TY3)
        check(len(comp) == len(I[a]), 'eta o p has %d stars, |inst| = %d' % (len(comp), len(I[a])))
        res = vh.verdict(comp, [], {'o': tau})
        if res:
            cp_ok.add(a)
    check(cp_ok == closed, 'closure-principle points differ from closedness')
    print('  (7) plain Ex of the ground split of id at p passes the empty test iff closed:',
          cp_ok == closed)
    print('  time %.1fs' % (time.time() - t0))


if __name__ == '__main__':
    study(ONE, '1')
    study(TWO, '2')
    study(THREE, '3')
    study(Prod(ONE, TWO), '1x2')
    study(Sum(TWO, TWO), '2+2', n_random=30)
    study(Prod(TWO, TWO), '2x2', n_random=30)
    print('=' * 78)
    print('TOTAL MISMATCHES:', len(FAIL))
    print('all checks passed' if not FAIL else 'SOME CHECKS FAILED')
