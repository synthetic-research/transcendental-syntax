"""IF c1: Theorem 1 (instance-set semantics) at L = {l} for the infinite sorts N, N x N, N + N and
L2 (lists over 2), on executors A (vh + tfsorts) and B (vta), with C (vtb, cover counter) on N.
Prediction: ifsem.predict (closed values matched in a window; no unification).
Also: every point fails every malformed test (a - ray at l, two + rays in one star, a mixed star,
unifiable guards, an ill-typed payload).
Bounds: VB = 10 (A, B); K = 3 (C). Families printed below. Overflow is counted separately."""
import itertools
import os
import sys
import time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'exec'))
import nx      # noqa: E402
import ifsem   # noqa: E402
from nx import num, var, point, test, nil, cons, A_, B_  # noqa: E402

T0 = time.time()
N, NN, NpN, L2, TWO = 'N', ('x', 'N', 'N'), ('+', 'N', 'N'), 'L2', ('+', '1', '1')


def P(a, b):
    return ('P', a, b)


def fam_N():
    pts = [num(n) for n in range(6)] + [num(n, var('v', N)) for n in range(4)]
    pool = [num(n) for n in range(6)] + [num(n, var('y', N)) for n in range(5)]
    return pts, pool, 3, (0, 1, 2), 14


def fam_NN():
    x, y = var('x', N), var('y', N)
    pts = [P(num(i), num(j)) for i in range(3) for j in range(3)]
    pts += [P(num(i), num(j, y)) for i in range(2) for j in range(2)]
    pts += [P(num(i, x), num(j)) for i in range(2) for j in range(2)]
    pts += [P(num(i, x), num(j, y)) for i in range(2) for j in range(2)]
    pts += [P(num(i, x), num(j, x)) for i in range(3) for j in range(3)]
    pts += [var('w', NN)]
    a, b = var('a', N), var('b', N)
    pool = [P(num(i), num(j)) for i in range(3) for j in range(3)]
    pool += [P(num(i), num(j, b)) for i in range(2) for j in range(3)]
    pool += [P(num(i, a), num(j)) for i in range(3) for j in range(2)]
    pool += [P(num(i, a), num(j, b)) for i in range(2) for j in range(2)]
    pool += [P(num(i, a), num(j, a)) for i in range(3) for j in range(3)]
    pool += [var('g', NN)]
    return pts, pool, 2, (0, 1), 14


def fam_NpN():
    v = var('v', N)
    pts = [('L', num(n)) for n in range(3)] + [('R', num(n)) for n in range(3)]
    pts += [('L', num(n, v)) for n in range(2)] + [('R', num(n, v)) for n in range(2)]
    pts += [var('w', NpN)]
    y = var('y', N)
    pool = [('L', num(n)) for n in range(3)] + [('R', num(n)) for n in range(3)]
    pool += [('L', num(n, y)) for n in range(3)] + [('R', num(n, y)) for n in range(3)]
    pool += [var('g', NpN)]
    return pts, pool, 3, (0, 1), 12


def fam_L2():
    x, w = var('x', TWO), var('w', L2)
    pts = [nil(), cons(A_, nil()), cons(x, nil()), cons(A_, w), cons(x, w), w,
           cons(x, cons(x, nil())), cons(x, cons(x, w)), cons(A_, cons(B_, nil())),
           cons(B_, cons(x, w))]
    c, u = var('c', TWO), var('u', L2)
    pool = [nil(), cons(A_, nil()), cons(B_, nil()), cons(c, nil()), cons(A_, u), cons(B_, u),
            cons(c, u), u, cons(c, cons(c, nil())), cons(c, cons(c, u)),
            cons(A_, cons(B_, u)), cons(B_, cons(A_, nil()))]
    return pts, pool, 2, (0, 1), 12


def tests_of(pool, gmax, ks, so, W):
    Gs = [()]
    for m in range(1, gmax + 1):
        for G in itertools.combinations(pool, m):
            if all(ifsem.nonunif_sem(g, h, so, W) for g, h in itertools.combinations(G, 2)):
                Gs.append(G)
    return [(G, k) for G in Gs for k in ks]


def malformed(pool, so):
    out = []
    smp = pool[:3] + pool[-3:]
    for g, h in itertools.product(smp, repeat=2):
        out.append(('two + rays in a star', [[(+1, 'l', g), (+1, 'l', h)]]))
        out.append(('- ray', [[(-1, 'l', g)]]))
        out.append(('- ray + consumer', [[(-1, 'l', g)], [(+1, 'l', h)]]))
        out.append(('mixed star', [[(+1, 'l', g), (-1, 'l', h)]]))
        if g != h and not ifsem.nonunif_sem(g, h, so, 14):
            out.append(('unifiable guards', [[(+1, 'l', g)], [(+1, 'l', h)]]))
    bad = ('ill-typed', [[(+1, 'l', ('U',) if so != '1' else num(0))]])
    out.append(bad)
    return out


EXECS = [('A', nx.verdictA), ('B', nx.verdictB)]
for name, fam in [('N', fam_N), ('N x N', fam_NN), ('N + N', fam_NpN), ('L2', fam_L2)]:
    pts, pool, gmax, ks, W = fam()
    so = {'N': N, 'N x N': NN, 'N + N': NpN, 'L2': L2}[name]
    dmax = max(ifsem.depth(t) for t in pts + pool)
    TS = tests_of(pool, gmax, ks, so, W)
    TY = {'l': so}
    stats = {e: [0, 0, 0] for e, _ in EXECS}     # pairs, mismatches, overflow
    ex = []
    for t in pts:
        for (G, k) in TS:
            pred = ifsem.predict(t, G, k, so, W)
            for e, fn in EXECS:
                v, info = fn(point(t), test(G, k), TY)
                stats[e][0] += 1
                if v == 'overflow':
                    stats[e][2] += 1
                if (v == 'pass') != pred:
                    stats[e][1] += 1
                    if len(ex) < 6:
                        ex.append((e, nx.show(t), [nx.show(g) for g in G], k, v, pred))
    mal = malformed(pool, so)
    malpass = {e: 0 for e, _ in EXECS}
    for t in pts:
        for why, T in mal:
            for e, fn in EXECS:
                if fn(point(t), T, TY)[0] == 'pass':
                    malpass[e] += 1
    print('== %s: %d points, %d well-formed tests (<= %d guards, k in %s), %d malformed; '
          'max depth %d, window %d' % (name, len(pts), len(TS), gmax, ks, len(mal), dmax, W))
    for e, _ in EXECS:
        print('   executor %s: %d pairs, %d mismatches, %d overflow; malformed passed: %d'
              % (e, stats[e][0], stats[e][1], stats[e][2], malpass[e]))
    for x in ex:
        print('   mismatch:', x)

# executor C on N (cover counter)
pts, pool, gmax, ks, W = fam_N()
TS = tests_of(pool, gmax, ks, N, W)
mm = 0
for t in pts:
    for (G, k) in TS:
        v, _ = nx.verdictC(point(t), test(G, k), {'l': N})
        mm += (v == 'pass') != ifsem.predict(t, G, k, N, W)
print('== N on executor C (cover, K = 3): %d pairs, %d mismatches' % (len(pts) * len(TS), mm))
print('elapsed %.0f s' % (time.time() - T0))
