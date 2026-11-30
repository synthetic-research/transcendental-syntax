"""CP, closed-point criterion at N (bounded), on VH's executor (vh.py) with TFa's nested sorts
(tfsorts.py), both copied unchanged; N is vh's legacy sort, nested inside generated sorts through
tfsorts.in_T. One monkeypatch: tfsorts.inhabited returns True for sorts containing N (all are
inhabited), since tfsorts.values cannot enumerate N. Evidence only, with the bounds printed.

  (1) Lemma B / Theorem 1 at N: verdicts, class counts and diagram counts of the points
      s^n(0) (n <= 8) and s^n(y) (n <= 3) against tests (G, k), G an antichain of guards
      s^m(0) (m <= 5), s^m(y) (m <= 4), |G| <= 3, k <= 2, and every complement split;
  (2)-(3) the pass/fail preorder is equality of instance sets; the class-count order is
      instance containment; its minimal points are the numerals;
  (4) multiplicity: one diagram against every exhaustive split D_m (m <= 4) iff a numeral;
  (5) isolation: the complement test (V - {n}, 0) is passed by every point except n; every test of
      the family passed by all numerals of [[s^n y]] (up to 8) is passed by s^n(y);
  (6) copy law at N: delta_N o t (executed) =c pair(t, t') against closed probes at N x N;
  (7) closure principle under plain execution: the split D_4 presentation of id_N applied to t;
  (8) is-even (entry-star form) against [-i(t)] + eps, trace shadows, partner condition off:
      one class at numerals, growing counts and overflow at v, s(y), s^2(y);
  (9) f_t, RE's Phi' generalised: one acyclic internal link; two trace-shadow classes at the
      non-closed point t = s^n(y), one class at every numeral; it computes const a; and RE's Phi'.
"""
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import vh  # noqa: E402
import tfsorts as T  # noqa: E402
from tfsorts import TWO, Prod, ray, pair, inl, inr, STAR, test, point, cs  # noqa: E402

_orig_inhabited = T.inhabited


def inhabited(s):
    if isinstance(s, str) and 'N' in s:
        return True
    return _orig_inhabited(s)


T.inhabited = inhabited

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print('  MISMATCH:', msg)


N = 'N'
Y = ('v', 'y', N)
Z0 = vh.ZERO


def num(n):
    return vh.num(n)


def part(n, var=Y):
    return vh.num(n, base=var)


def show(t):
    return T.ts(t)


def is_closed(t):
    return not vh.tvars(t)


def depth(t):
    d = 0
    while t[0] == 'f' and t[1] == 's':
        d += 1
        t = t[2][0]
    return d


def inst_le(t, u):
    """[[t]] subset of [[u]] at N, for t, u of the forms s^n(0), s^n(y)."""
    dt, du = depth(t), depth(u)
    if is_closed(t):
        return (dt == du) if is_closed(u) else (dt >= du)
    return (not is_closed(u)) and dt >= du


def meets(t, G):
    return [g for g in G if vh.unifiable(t, g)]


A_ = inl(STAR)
B_ = inr(STAR)


def diagrams_from(X, P, roots, VB):
    """vh.diagrams, with the search started only from the stars in roots (an anchored search).
    Exact for unions in which every saturated diagram contains a root: RJ's (R1)-(R2) setting."""
    vh.NRAYS = {i: len(st) for i, st in enumerate(X)}
    exact = (lambda i: i, lambda i, p: p)
    frontier = {}
    for i in roots:
        d = ((i,), {})
        frontier[vh.canon(d[0], d[1], *exact)[0]] = d
    found, overflow, seen = {}, False, set(frontier)
    while frontier:
        nxt = {}
        for key, (verts, links) in frontier.items():
            if vh.mgu(vh.equations(X, verts, links)) is None:
                continue
            opens = [(v, p) for v in range(len(verts)) for p in range(len(X[verts[v]]))
                     if (v, p) not in links and P[(verts[v], p)]]
            if not opens:
                found[key] = (verts, links)
                continue
            _, order = vh.canon(verts, links, *exact)
            pos = {v: k for k, v in enumerate(order)}
            v, p = min(opens, key=lambda vp: (pos[vp[0]], vp[1]))
            i = verts[v]
            for (j, q) in P[(i, p)]:
                for w in range(len(verts)):
                    if verts[w] == j and (w, q) not in links and (w, q) != (v, p):
                        nl = dict(links)
                        nl[(v, p)] = (w, q)
                        nl[(w, q)] = (v, p)
                        k2 = vh.canon(verts, nl, *exact)[0]
                        if k2 not in seen:
                            seen.add(k2)
                            nxt[k2] = (verts, nl)
                if len(verts) >= VB:
                    overflow = True
                    continue
                nv = verts + (j,)
                w = len(verts)
                nl = dict(links)
                nl[(v, p)] = (w, q)
                nl[(w, q)] = (v, p)
                k2 = vh.canon(nv, nl, *exact)[0]
                if k2 not in seen:
                    seen.add(k2)
                    nxt[k2] = (nv, nl)
        frontier = nxt
    out = [d for d in found.values() if vh.mgu(vh.equations(X, *d)) is not None]
    return out, overflow


def anchored(M, Tst, TY, VB, root):
    """Trace-shadow class count of M + Tst, partner condition off, search anchored at Tst[root]."""
    X = list(M) + list(Tst)
    side = [0] * len(M) + [1] * len(Tst)
    assert vh.typed(X, TY)
    P = vh.partners(X, TY, 'Dc')
    ds, ov = diagrams_from(X, P, [len(M) + root], VB)
    alt, _ = vh.splits(X, side, TY)
    pt = vh.ports_shadow(X)
    vh.NRAYS = {i: len(st) for i, st in enumerate(X)}
    keys = {vh.canon(v, l, lambda i: ('S',) + alt[i] if i in alt else ('X', i),
                     lambda i, p: pt[i][p])[0] for (v, l) in ds}
    return len(ds), len(keys), ov


def main():
    t0 = time.time()
    TY = {'l': N}
    pts = [num(n) for n in range(9)] + [part(n) for n in range(4)]
    guards = [num(m) for m in range(6)] + [part(m, ('v', 'g', N)) for m in range(5)]
    # antichains of size <= 3
    G_list = [[]]
    for i, g1 in enumerate(guards):
        G_list.append([g1])
        for j in range(i + 1, len(guards)):
            g2 = guards[j]
            if vh.unifiable(g1, g2):
                continue
            G_list.append([g1, g2])
            for k in range(j + 1, len(guards)):
                g3 = guards[k]
                if vh.unifiable(g1, g3) or vh.unifiable(g2, g3):
                    continue
                G_list.append([g1, g2, g3])

    def compl(n):
        return [num(j) for j in range(n)] + [part(n + 1, ('v', 'g', N))]

    def split(m):
        return [num(j) for j in range(m)] + [part(m, ('v', 'g', N))]
    for n in range(5):
        G_list.append(compl(n))
    for m in range(5):
        G_list.append(split(m))
    tests = [(G, k) for G in G_list for k in (0, 1, 2)]
    print('(1) points:', len(pts), ' tests:', len(tests))
    V, C, D = {}, {}, {}
    for pi, t in enumerate(pts):
        for ti, (G, k) in enumerate(tests):
            res, info = vh.verdict(point(t), test(G, k), TY, VB=10, detail=True)
            check(not info.get('why') and not info.get('overflow'), 'refused/overflow %s' % show(t))
            m = meets(t, G)
            pc = (1 if (not G or m) else 0) + k
            pd = (1 if not G else len(m)) + k
            check(res == (pc == 1), 'verdict %s vs %s' % (show(t), cs(test(G, k))))
            check(info['n_classes'] == pc, 'classes %s vs %s' % (show(t), cs(test(G, k))))
            check(info['n_diagrams'] == pd, 'diagrams %s vs %s' % (show(t), cs(test(G, k))))
            V[pi, ti], C[pi, ti], D[pi, ti] = res, info['n_classes'], info['n_diagrams']
    print('    pairs run:', len(pts) * len(tests), ' mismatches:', len(FAIL))
    P = range(len(pts))
    TT = range(len(tests))
    # (2)-(3)
    # the family's guards reach depth 5, so it resolves the numerals 0..5 and s^0..s^3(y);
    # the numerals 6..8 are used only in (5)
    R = [a for a in P if not (is_closed(pts[a]) and depth(pts[a]) > 5)]
    bad2 = bad3 = 0
    for a in R:
        for b in R:
            pre = all((not V[a, j]) or V[b, j] for j in TT)
            if pre != (inst_le(pts[a], pts[b]) and inst_le(pts[b], pts[a])):
                bad2 += 1
            le = all(C[a, j] <= C[b, j] for j in TT)
            if le != inst_le(pts[a], pts[b]):
                bad3 += 1
    check(bad2 == 0 and bad3 == 0, 'orders')
    cmin = [show(pts[a]) for a in R
            if not any(all(C[b, j] <= C[a, j] for j in TT) and
                       not all(C[a, j] <= C[b, j] for j in TT) for b in R)]
    print('(2) pass/fail preorder = instance-set equality (on the %d resolved points):' % len(R),
          bad2 == 0)
    print('(3) count order = instance containment:', bad3 == 0,
          '; minimal for the executed count order:', cmin)
    # (4) multiplicity against exhaustive splits D_m
    ok4 = True
    for a in P:
        one = all(D[a, tests.index((split(m), 0))] == 1 for m in range(5))
        ok4 = ok4 and (one == is_closed(pts[a]))
    check(ok4, 'multiplicity')
    print('(4) one diagram against every D_m (m <= 4) iff numeral:', ok4)
    # (5) isolation witnesses and non-isolation within the family
    ok5 = True
    for n in range(5):
        j = tests.index((compl(n), 0))
        for a in P:
            want = not (is_closed(pts[a]) and depth(pts[a]) == n)
            ok5 = ok5 and (V[a, j] == want)
    for n in range(4):
        a = pts.index(part(n))
        X = [pts.index(num(m)) for m in range(n, 9)]
        for j in TT:
            if all(V[x, j] for x in X):
                ok5 = ok5 and V[a, j]
    check(ok5, 'isolation')
    print('(5) complement tests isolate each numeral n <= 4, and each s^n(y) passes every test '
          'passed by its numerals up to 8:', ok5)
    # (6) copy law at N
    NN = Prod(N, N)
    TY2 = {'l': N, 'i': N, 'o': NN}
    x = ('v', 'x', N)
    delta = [[ray(+1, 'i', x), ray(-1, 'o', pair(x, x))]]
    probes = [([pair(num(c), num(d))], k) for c in range(6) for d in range(6) for k in (0, 1)]
    ok6 = True
    for t in pts:
        comp, ncor, _, frozen = vh.wired_cut(point(t), delta, [('l', 'i', -1)], TY=TY2)
        check(ncor == 1 and len(comp) == 1 and frozen == 0, 'delta o t one star')
        dp = [[ray(-1, 'o', comp[0][0][3])]]
        pp = [[ray(-1, 'o', pair(t, T.rename_apart(t, 'second')))]]
        same = all(vh.verdict(dp, test(G, k, site='o'), {'o': NN}) ==
                   vh.verdict(pp, test(G, k, site='o'), {'o': NN}) for (G, k) in probes)
        ok6 = ok6 and (same == is_closed(t))
    check(ok6, 'copy law at N')
    print('(6) copy law at N (%d closed probes at N x N) holds iff numeral:' % len(probes), ok6)
    # (7) closure principle, plain execution, id_N presented as the split D_4
    eta = [[ray(+1, 'i', g), ray(-1, 'o', g)] for g in split(4)]
    TY3 = {'l': N, 'i': N, 'o': N}
    ok7 = True
    for t in pts:
        comp, ncor, _, _ = vh.wired_cut(point(t), eta, [('l', 'i', -1)], TY=TY3)
        res = vh.verdict(comp, [], {'o': N})
        ok7 = ok7 and (res == is_closed(t))
        if not is_closed(t):
            print('    D_4-presentation of id applied to %s: %d stars' % (show(t), len(comp)))
    check(ok7, 'closure principle')
    print('(7) plain Ex of a split presentation of id_N at t is a point iff t is a numeral:', ok7)
    # (8) is-even, entry-star form, at {i : N, o : 2; k : N}
    TYr = {'i': N, 'o': TWO, 'k': N}
    xe, ye = ('v', 'x', N), ('v', 'ye', N)
    is_even = [[ray(+1, 'i', xe), ray(-1, 'k', xe)],
               [ray(+1, 'k', Z0), ray(-1, 'o', A_)],
               [ray(+1, 'k', num(1)), ray(-1, 'o', B_)],
               [ray(+1, 'k', vh.num(2, base=ye)), ray(-1, 'k', ye)]]
    eps = [[ray(+1, 'o', ('v', 'w', TWO))]]
    ok8 = True
    for c in range(9):
        nd, ncl, ov = anchored(is_even, [[ray(-1, 'i', num(c))]] + eps, TYr, 14, 0)
        ok8 = ok8 and ncl == 1 and nd == 1 and not ov
    print('(8) is-even against [-i(c)] + eps, c <= 8, anchored search: one diagram and one '
          'class each, no overflow:', ok8)
    for t in [Y, part(1), part(2)]:
        counts = []
        for VB in (6, 8, 10, 12, 14):
            nd, ncl, ov = anchored(is_even, [[ray(-1, 'i', t)]] + eps, TYr, VB, 0)
            counts.append((VB, ncl, ov))
            ok8 = ok8 and (ncl >= 2 or ov)
        print('    is-even at %-7s (VB, classes, overflow): %s' % (show(t), counts))
    # unanchored, for comparison: overflow already at closed inputs (backward chains)
    res, info = vh.verdict(is_even, [[ray(-1, 'i', num(2))]] + eps, TYr, VB=12,
                           partner='none', detail=True)
    print('    unanchored vh.verdict at c = 2: classes %d, overflow %s (point-free backward '
          'chains, never saturated)' % (info['n_classes'], info['overflow']))
    check(ok8, 'is-even')
    # (9) f_t: RE's Phi' generalised, and Phi' itself
    ok9 = True
    for n in range(3):
        t = part(n)
        f = ([[ray(+1, 'i', num(n)), ray(-1, 'k', Z0)]] +
             [[ray(+1, 'i', num(j)), ray(-1, 'o', A_)] for j in range(n)] +
             [[ray(+1, 'i', part(n + 1, ('v', 'u', N))), ray(-1, 'o', A_)],
              [ray(+1, 'k', Z0), ray(-1, 'o', A_)]])
        res, info = vh.verdict(f, [[ray(-1, 'i', t)]] + eps, TYr, VB=12, partner='none',
                               detail=True)
        ok9 = ok9 and (not res) and info['n_classes'] == 2 and not info['overflow']
        line = ['f_%s at %s: %d classes, %d diagrams' % (show(t), show(t), info['n_classes'],
                                                          info['n_diagrams'])]
        for c in range(n + 4):
            for d, dv in (('a', A_), ('b', B_)):
                r1 = vh.verdict(f, [[ray(-1, 'i', num(c))], [ray(+1, 'o', dv)]], TYr, VB=12,
                                partner='none')
                ok9 = ok9 and (r1 == (d == 'a'))
            res2, info2 = vh.verdict(f, [[ray(-1, 'i', num(c))]] + eps, TYr, VB=12,
                                     partner='none', detail=True)
            ok9 = ok9 and res2 and info2['n_classes'] == 1
        print('    ' + line[0] + '; one class at every numeral c <= %d; closed probes: const a'
              % (n + 3))
    phi = [[ray(+1, 'i', Z0), ray(-1, 'o', A_)],
           [ray(+1, 'i', num(1)), ray(-1, 'k', Z0)],
           [ray(+1, 'i', vh.num(2, base=('v', 'u', N))), ray(-1, 'o', B_)],
           [ray(+1, 'k', Z0), ray(-1, 'o', B_)]]
    res, info = vh.verdict(phi, [[ray(-1, 'i', Y)]] + eps, TYr, VB=12, partner='none',
                           detail=True)
    ok9 = ok9 and (not res) and info['n_classes'] == 2
    print("    RE's Phi' against [-i(v)] + eps: %d classes (RE: 2)" % info['n_classes'])
    check(ok9, 'f_t')
    print('(9) f_t fails the sequent test at its non-closed point and passes at numerals:', ok9)
    print('time %.1fs' % (time.time() - t0))
    print('TOTAL MISMATCHES:', len(FAIL))
    print('all checks passed' if not FAIL else 'SOME CHECKS FAILED')


if __name__ == '__main__':
    main()
