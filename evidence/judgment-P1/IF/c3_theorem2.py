"""IF c3: Theorem 2's formula X^perpperp = {t : [[x]] <= [[t]] <= U_X for some x in X} on random FINITE
sets X of points, for N, N + N, L2 and N x N, on executors A (vh + tfsorts) and B (vta). For finite X
the formula holds for every sort (hand: the needed transversals can be taken as finite sets of
closed points, one per member). Test families: every finite set of <= 3 closed guards from a
window, each with k = 0 and k = 1, the empty test, and single pattern guards (k = 0, 1). Since the
family is a subfamily, a computed X^perpperp can only be larger than the true one. The formula is
evaluated semantically (ifsem: closed values matched in a window). Bounds printed."""
import itertools
import os
import random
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


def family(closed, patterns, gmax=3):
    F = [((), 0)]
    for m in range(1, gmax + 1):
        for G in itertools.combinations(closed, m):
            F += [(G, 0), (G, 1)]
    for g in patterns:
        F += [((g,), 0), ((g,), 1)]
    return F


def setup(name):
    if name == 'N':
        v, y = var('v', N), var('y', N)
        cands = [num(n) for n in range(4)] + [num(n, v) for n in range(3)]
        closed = [num(n) for n in range(5)]
        pats = [num(n, y) for n in range(4)]
        return N, cands, family(closed, pats), 12
    if name == 'N + N':
        v, y = var('v', N), var('y', N)
        cands = [('L', num(n)) for n in range(2)] + [('R', num(n)) for n in range(2)]
        cands += [('L', v), ('R', v), ('L', num(1, v)), var('w', NpN)]
        closed = [('L', num(n)) for n in range(3)] + [('R', num(n)) for n in range(3)]
        pats = [('L', num(n, y)) for n in range(3)] + [('R', num(n, y)) for n in range(3)]
        pats += [var('g', NpN)]
        return NpN, cands, family(closed, pats), 10
    if name == 'L2':
        xx, w = var('x', TWO), var('w', L2)
        cands = [nil(), cons(A_, nil()), cons(B_, nil()), cons(xx, nil()), cons(A_, w),
                 cons(xx, w), w, cons(xx, cons(xx, nil())), cons(A_, cons(B_, nil()))]
        closed = [nil(), cons(A_, nil()), cons(B_, nil())] + [
            cons(a, cons(b, nil())) for a in (A_, B_) for b in (A_, B_)]
        c, u = var('c', TWO), var('u', L2)
        pats = [cons(A_, u), cons(B_, u), cons(c, u), u, cons(c, cons(c, u)),
                cons(A_, cons(A_, u))]
        return L2, cands, family(closed, pats), 10
    # N x N
    x, y = var('x', N), var('y', N)
    cands = [P(num(i), num(j)) for i in range(2) for j in range(2)]
    cands += [P(num(i), num(j, y)) for i in range(2) for j in range(2)]
    cands += [P(num(i, x), num(j)) for i in range(2) for j in range(2)]
    cands += [P(num(i, x), num(j, y)) for i in range(2) for j in range(2)]
    cands += [P(num(i, x), num(j, x)) for i in range(2) for j in range(2)]
    cands += [var('w', NN)]
    closed = [P(num(i), num(j)) for i in range(4) for j in range(4)]
    a, b = var('a', N), var('b', N)
    pats = [P(num(i, a), num(j, a)) for i in range(2) for j in range(2)]
    pats += [P(num(i, a), num(j, b)) for i in range(2) for j in range(2)]
    return NN, cands, family(closed, pats), 10


def biorth(X, F, cands, TY, fn):
    perp = [(G, k) for (G, k) in F if all(fn(point(t), test(G, k), TY)[0] == 'pass' for t in X)]
    return [c for c in cands if all(fn(point(c), test(G, k), TY)[0] == 'pass' for (G, k) in perp)]


def formula(X, cands, so, W):
    ins = [ifsem.inst(x, so, W) for x in X]
    U = frozenset().union(*ins)
    out = []
    for t in cands:
        it = ifsem.inst(t, so, W)
        if it <= U and any(i <= it for i in ins):
            out.append(t)
    return out


rng = random.Random(5)
for name in ['N', 'N + N', 'L2', 'N x N']:
    so, cands, F, W = setup(name)
    TY = {'l': so}
    trials = 12 if name == 'N x N' else 20
    Xs = [rng.sample(cands, rng.randint(1, 3)) for _ in range(trials)]
    for e, fn in [('A', nx.verdictA), ('B', nx.verdictB)]:
        bad = 0
        for X in Xs:
            got = biorth(X, F, cands, TY, fn)
            exp = formula(X, cands, so, W)
            if sorted(map(repr, got)) != sorted(map(repr, exp)):
                bad += 1
                if bad <= 3:
                    print('   mismatch %s X=%s got=%s formula=%s' % (
                        e, [nx.show(t) for t in X], [nx.show(t) for t in got],
                        [nx.show(t) for t in exp]))
        print('== %s, executor %s: %d random finite X (1-3 members from %d candidates), family of %d '
              'tests: %d mismatches' % (name, e, len(Xs), len(cands), len(F), bad))
print('elapsed %.0f s' % (time.time() - T0))
