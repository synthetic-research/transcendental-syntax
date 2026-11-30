"""CP, closed-point criterion in P1b's labelled bundles (U_c^nd), at finite generated types.
Built on VH's executor (vh.py) and TFa's nested sorts (tfsorts.py), copied unchanged, with a label
layer written here from GC's definitions (GC report R6): a labelled bundle is one skeleton vertex
and one shadow vertex; unlabelled stars keep R_c's inferred splits; the pole is P_sh. Bundles here
hold point stars [-l(t)] only. Evidence only.

  (a) class counts of a bundle point S against (G, k) are [U(S) meets G or G empty] + k, and the
      diagram counts are the number of (element, guard) pairs that meet, plus k;
  (b) equality of verdict rows is equality of U(S) (GC's R9), so the ground bundle {a, b} is the
      generic point of 2: groundness is not closedness;
  (c) isolation: the classes with one closed instance are isolated; every other class lies in the
      biorthogonal of its singletons; at 2 and 3 every subset of classes is enumerated;
  (d) multiplicity is not invariant: a two-element bundle with U = {a} has two diagrams against
      ({a}, 0), while the point a has one;
  (e) the copy law: Ex_sl(delta o S) =~ S (x) S iff |U(S)| = 1;
  (f) the closure principle under Ex_sl: the ground split of id applied to S is a bundle point
      with the verdicts of S, closed or not.
"""
import itertools
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import vh  # noqa: E402
import tfsorts as T  # noqa: E402
from tfsorts import (TWO, THREE, Prod, terms, inst, values, ray, pair, test, ts,  # noqa: E402
                     rename_apart)

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print('  MISMATCH:', msg)


def bverdict(M, Tst, TY, labels, VB=10):
    """P_sh with labelled bundles. labels: star index in M + Tst -> label."""
    X = list(M) + list(Tst)
    side = [0] * len(M) + [1] * len(Tst)
    if not vh.typed(X, TY):
        return False, {'why': 'untyped'}
    P = vh.partners(X, TY, 'Dc')
    alt, ok = vh.splits(X, side, TY)
    if not ok:
        return False, {'why': 'split shape'}

    def skel(i, p):
        if i in labels:
            return ('L', labels[i], X[i][p][2], X[i][p][1])
        return vh.skel(alt, X, i, p)
    sk = {}
    for (i, p), ps in P.items():
        if len({j for (j, q) in ps}) != len(ps):
            return False, {'why': 'H3c'}
        key = skel(i, p)
        for (j, q) in ps:
            sk.setdefault(key, set()).add(skel(j, q))
    if not all(len(v) <= 1 for v in sk.values()):
        return False, {'why': 'H3c'}
    ds, ov = vh.diagrams(X, P, VB)
    pt = vh.ports_shadow(X)
    vh.NRAYS = {i: len(st) for i, st in enumerate(X)}

    def vlab(i):
        if i in labels:
            return ('L', labels[i])
        if i in alt:
            return ('S',) + alt[i]
        return ('X', i)
    keys = {vh.canon(v, l, vlab, lambda i, p: pt[i][p])[0] for (v, l) in ds}
    info = {'n_diagrams': len(ds), 'n_classes': len(keys), 'overflow': ov}
    return (not ov) and len(keys) == 1, info


def bpoint(ts_, site='l'):
    """A labelled bundle of point stars; returns (stars, labels for indices 0..m-1)."""
    stars = [[ray(-1, site, rename_apart(t, ('b', n)))] for n, t in enumerate(ts_)]
    return stars, {n: 'p' for n in range(len(stars))} if len(stars) > 1 else {}


def U(ts_):
    out = frozenset()
    for t in ts_:
        out |= inst(t)
    return out


def study(tau, name, max_bundle=2, enumerate_subsets=False):
    print('=' * 78)
    print('type', name)
    t0 = time.time()
    TY = {'l': tau}
    V = list(values(tau))
    Pt = terms(tau)
    bundles = [[t] for t in Pt] + [list(c) for c in itertools.combinations(Pt, 2)]
    if max_bundle >= 3:
        bundles += [list(c) for c in itertools.combinations(Pt, 3)]
    # include a duplicated closed point and the ground bundle of all closed values
    bundles.append([V[0], V[0]])
    bundles.append(list(V))
    tests = [(list(Ux), k) for r in range(len(V) + 1) for Ux in itertools.combinations(V, r)
             for k in (0, 1, 2)]
    tests += [([g], k) for g in Pt for k in (0, 1)]
    print('  bundle points:', len(bundles), ' tests:', len(tests))
    rows = []
    for S in bundles:
        stars, lab = bpoint(S)
        row = []
        US = U(S)
        for (G, k) in tests:
            res, info = bverdict(stars, test(G, k), TY, lab)
            check('why' not in info and not info['overflow'], 'refused %s' % [ts(t) for t in S])
            UG = U(G) if G else frozenset()
            pc = (1 if (not G or (US & UG)) else 0) + k
            pdg = (len(S) if not G else sum(1 for t in S for g in G if inst(t) & inst(g))) + k
            check(info.get('n_classes') == pc, 'classes %s vs %s' % ([ts(t) for t in S], G))
            check(info.get('n_diagrams') == pdg, 'diagrams %s vs %s' % ([ts(t) for t in S], G))
            check(res == (pc == 1), 'verdict')
            row.append(res)
        rows.append(tuple(row))
    print('  (a) bundle-test pairs:', len(bundles) * len(tests), ' mismatches:', len(FAIL))
    # (b) rows vs unions
    bad = 0
    for i in range(len(bundles)):
        for j in range(len(bundles)):
            if (rows[i] == rows[j]) != (U(bundles[i]) == U(bundles[j])):
                bad += 1
    check(bad == 0, 'rows vs unions')
    gen = [i for i, S in enumerate(bundles) if len(S) == 1 and U(S) == frozenset(V)][0]
    grd = len(bundles) - 1
    print('  (b) equal verdict rows iff equal unions:', bad == 0,
          '; ground bundle of all closed values has the generic point\'s row:',
          rows[grd] == rows[gen])
    # classes
    cls = {}
    for i in range(len(bundles)):
        cls.setdefault(rows[i], []).append(i)
    creps = list(cls.values())
    single = {r for r, idx in cls.items() if len(U(bundles[idx[0]])) == 1}
    print('  classes of bundle points:', len(cls), ' (2^%d - 1 = %d)' % (len(V), 2 ** len(V) - 1))
    allc = set(cls)

    def perp(Rs):
        return [j for j in range(len(tests)) if all(r[j] for r in Rs)]

    def biperp(Rs):
        Tj = perp(Rs)
        return {r for r in allc if all(r[j] for j in Tj)}
    iso = {r for r in allc if r not in biperp([s for s in allc if s != r])}
    check(iso == single, 'isolated classes differ from singletons')
    dense = True
    for r in allc:
        if r in single:
            continue
        Ur = U(bundles[cls[r][0]])
        sing = [s for s in single if U(bundles[cls[s][0]]) <= Ur]
        dense = dense and (r in biperp(sing))
    check(dense, 'a non-closed class is not in the closure of its singletons')
    print('  (c) isolated classes = one-instance classes:', iso == single,
          '; every other class is in the biorthogonal of its singletons:', dense)
    if enumerate_subsets:
        reps = list(allc)
        n_gen = n_bad = 0
        for r in range(1, len(reps) + 1):
            for X in itertools.combinations(reps, r):
                if biperp(list(X)) == allc:
                    n_gen += 1
                    if not single <= set(X):
                        n_bad += 1
        check(n_bad == 0, 'generating set misses a singleton')
        print('      all subsets of the %d classes: %d generate, all contain the %d singletons: %s'
              % (len(reps), n_gen, len(single), n_bad == 0))
    # (d) multiplicity is representation-dependent
    a = V[0]
    for S in ([a], [a, a]):
        stars, lab = bpoint(S)
        res, info = bverdict(stars, test([a], 0), TY, lab)
        print('  (d) bundle %-28s against ({%s}, 0): %d diagram(s), %d class(es), pass %s'
              % ([ts(t) for t in S], ts(a), info['n_diagrams'], info['n_classes'], res))
    # (e) copy law under Ex_sl, and (f) closure principle under Ex_sl
    TT2 = Prod(tau, tau)
    TY2 = {'l': tau, 'i': tau, 'o': TT2}
    x = ('v', 'x', tau)
    delta = [[ray(+1, 'i', x), ray(-1, 'o', pair(x, x))]]
    V2 = list(values(TT2))
    probes = [([c], k) for c in V2 for k in (0, 1)] + [([], 0)]
    eta = [[ray(+1, 'i', c), ray(-1, 'o', c)] for c in V]
    TY3 = {'l': tau, 'i': tau, 'o': tau}
    ok_e = ok_f = True
    reps = [idx[0] for idx in cls.values()]
    for i in reps:
        S = bundles[i]
        outs = []
        for t in S:
            comp, ncor, _, _ = vh.wired_cut([[ray(-1, 'l', t)]], delta, [('l', 'i', -1)], TY=TY2)
            outs += [r[3] for st in comp for r in st]
        dS = [[ray(-1, 'o', u)] for u in outs]
        dlab = {n: 'd' for n in range(len(dS))} if len(dS) > 1 else {}
        pp = [pair(rename_apart(t1, 'L%d' % m), rename_apart(t2, 'R%d' % n))
              for m, t1 in enumerate(S) for n, t2 in enumerate(S)]
        pS = [[ray(-1, 'o', u)] for u in pp]
        plab = {n: 'q' for n in range(len(pS))} if len(pS) > 1 else {}
        same = all(bverdict(dS, test(G, k, site='o'), {'o': TT2}, dlab)[0] ==
                   bverdict(pS, test(G, k, site='o'), {'o': TT2}, plab)[0] for (G, k) in probes)
        ok_e = ok_e and (same == (len(U(S)) == 1))
        outs = []
        for t in S:
            comp, ncor, _, _ = vh.wired_cut([[ray(-1, 'l', t)]], eta, [('l', 'i', -1)], TY=TY3)
            outs += [r[3] for st in comp for r in st]
        eS = [[ray(-1, 'l', u)] for u in outs]
        elab = {n: 'e' for n in range(len(eS))} if len(eS) > 1 else {}
        r_e = tuple(bverdict(eS, test(G, k), TY, elab)[0] for (G, k) in tests)
        ok_f = ok_f and (r_e == rows[i])
    check(ok_e, 'copy law under Ex_sl')
    check(ok_f, 'closure principle under Ex_sl')
    print('  (e) copy law, Ex_sl(delta o S) =~ S (x) S (%d probes) iff |U(S)| = 1:' % len(probes),
          ok_e)
    print('  (f) Ex_sl of the ground split of id at S has the verdicts of S, for every class:', ok_f)
    print('  time %.1fs' % (time.time() - t0))


if __name__ == '__main__':
    study(TWO, '2', max_bundle=3, enumerate_subsets=True)
    study(THREE, '3', max_bundle=2, enumerate_subsets=True)
    study(Prod(TWO, TWO), '2x2', max_bundle=2)
    print('=' * 78)
    print('TOTAL MISMATCHES:', len(FAIL))
    print('all checks passed' if not FAIL else 'SOME CHECKS FAILED')
