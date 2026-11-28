"""k5: families over N (gate K4) and recursion's entry conditions (gate K5).  Evidence only.

(1) Fibre sizes of display maps E -> N in M_c^N: for random presentations, computed exactly from
    the presentation (a star with output s^j(x) contributes to the fibre over n >= j the instances
    with x = n - j: 1 if x is the only variable, infinitely many otherwise; a constant output
    contributes to one fibre).  Prediction: eventually constant.
(2) Folds of algebras alpha : 1 + X -> X with alpha in PM (computed semantically): parity (X = 2),
    doubling (X = N), halving and the triangular root (X = N x N), floor(log2(n+1)) (X = N x N).
    Each is tested against the tail law of finitely patterned maps on [0, 400]; the fibre sizes of
    the triangular root and of floor(log2(n+1)) are listed.
(3) SC's R8: no arrow h : N -> 2 of M_c^N satisfies h(0) = a, h(n+1) = not h(n): all split
    presentations of depth <= 8 checked on [0, 20]; and for a sample of h, the executed composites
    h o [z, s] and [a, not] o (1 + h) are separated by a graph probe (E1 and E2).
(4) H's is-even through an internal site k, transcribed into R_c+ (B = 1+1): in the regime it is
    outside the universe (H3_c: uneven split), on both executors; with every partner condition
    switched off (E1), its class count against the generic test grows with the vertex bound, and
    against each closed input it has one class, with overflow (H; VH 5b).
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools
import random
import time
from iklib_vik import *  # noqa: F401,F403
import iklib_vik as L

T0 = time.time()
rng = random.Random(2026)
N = NAT
x = var('x', N)
INF = float('inf')

# (1) ----------------------------------------------------------------------------------------


def numview(t):
    k, u = 0, t
    while u[0] == 'f' and u[1] == 's':
        k, u = k + 1, u[2][0]
    return k, u


def fibre_sizes(f, nmax):
    sizes = [0] * (nmax + 1)
    for g, t in f:
        vs = tvars(g)
        k, base = numview(t)
        if base == Z:
            if k <= nmax:
                sizes[k] += 1 if not vs else INF
        else:
            others = [n for n in vs if n != base[1]]
            for n in range(k, nmax + 1):
                sizes[n] += 1 if not others else INF
    return sizes


bad = 0
for _ in range(400):
    A = rng.choice([N, PROD(N, TWO), SUM(N, N), PROD(N, N), SUM(ONE, N), THREE])
    f = random_arrow(A, N, rng, steps=rng.randint(1, 4), nat_depth=2, out_depth=2)
    fs = fibre_sizes(f, 40)
    if len(set(fs[20:])) != 1:
        bad += 1
        print('  NOT EVENTUALLY CONSTANT', sname(A), arrow_str(f), fs)
print('(1) 400 random display maps into N (domains N, Nx2, N+N, NxN, 1+N, 3): fibre sizes not '
      'constant on [20, 40]: %d' % bad)

# (2) ----------------------------------------------------------------------------------------


def fold(z, step, n, X):
    """the fold of the algebra [z, step] : 1 + X -> X at 0..n; step is a PM presentation X -> X
    (checked: determinate, pairwise non-unifiable guards, exhaustive on a window), evaluated by
    matching (fun)."""
    assert determinate(step) and disjoint(step) and exhaustive_window(step, X, 3), arrow_str(step)
    v = z
    out = [v]
    for _ in range(n):
        v = fun(step, v)
        out.append(v)
    return out


def nat(t):
    k, u = numview(t)
    assert u == Z
    return k


def tail_law(seq, maxk=150):
    """exists k <= maxk: seq[k:] constant, or seq[k:][i] = k + i + d (a shift)."""
    for k in range(maxk):
        t = seq[k:]
        if len(set(t)) == 1:
            return True
        if len({t[i] - (k + i) for i in range(len(t))}) == 1:
            return True
    return False


M = 300
xx, yy, cc, dd, rr = (var(n, N) for n in ('x', 'y', 'c', 'd', 'r'))
NN, N3 = PROD(N, N), PROD(N, PROD(N, N))
ALG = [
    ('parity (X = 2)', TWO, A_, [(A_, B_), (B_, A_)], lambda v: 0 if v == A_ else 1),
    ('doubling (X = N)', N, Z, [(xx, S(xx, 2))], nat),
    ('halving (X = N x N)', NN, PAIR(Z, Z), [(PAIR(xx, yy), PAIR(yy, S(xx)))],
     lambda v: nat(v[2][0])),
    ('triangular root (X = N x N)', NN, PAIR(Z, Z),
     [(PAIR(S(cc), rr), PAIR(cc, rr)), (PAIR(Z, rr), PAIR(S(rr), S(rr)))], lambda v: nat(v[2][1])),
    ('floor log2(n+1) (X = N x (N x N))', N3, PAIR(Z, PAIR(Z, num(2))),
     [(PAIR(rr, PAIR(S(cc), dd)), PAIR(rr, PAIR(cc, S(dd, 2)))),
      (PAIR(rr, PAIR(Z, S(dd))), PAIR(S(rr), PAIR(dd, num(2)))),
      (PAIR(rr, PAIR(Z, Z)), PAIR(rr, PAIR(Z, Z)))], lambda v: nat(v[2][0])),
]
print('(2) folds of PM algebras [z, step] : 1 + X -> X, tail law of finitely patterned maps on [0, %d]:'
      % M)
from collections import Counter
for nm, X, z, step, read in ALG:
    seq = [read(v) for v in fold(z, step, M, X)]
    print('    %-36s step %s' % (nm, arrow_str(step)))
    print('    %-36s finitely patterned: %s; values at 0..15: %s' % ('', tail_law(seq), seq[:16]))
    if 'root' in nm or 'log2' in nm:
        fc = Counter(seq)
        print('    %-36s fibre sizes over 0..7: %s' % ('', [fc[k] for k in range(8)]))

# (3) ----------------------------------------------------------------------------------------
sols = 0
cnt = 0
for k in range(9):
    for head in itertools.product([A_, B_], repeat=k):
        for tail in [A_, B_]:
            h = [(num(i), head[i]) for i in range(k)] + [(S(x, k), tail)]
            cnt += 1
            ok = fun(h, Z) == A_ and all(fun(h, num(n + 1)) != fun(h, num(n)) for n in range(20))
            sols += ok
print('(3a) presentations h : N -> 2 of depth <= 8: %d; satisfying h(0) = a and h(n+1) = not h(n) on '
      '[0, 20]: %d' % (cnt, sols))
ONEN = SUM(ONE, N)
w1 = var('w', ONE)
zs = [(INL(w1), Z), (INR(x), S(x))]
a_not = [(INL(var('u', ONE)), A_), (INR(A_), B_), (INR(B_), A_)]
sepd = 0
tot = 0
for _ in range(20):
    k = rng.randint(0, 4)
    h = [(num(i), rng.choice([A_, B_])) for i in range(k)] + [(S(x, k), rng.choice([A_, B_]))]
    one_h = [(INL(var('u', ONE)), INL(STAR))] + [(INR(g), INR(t)) for g, t in h]
    left, _ = compose1(arrow(zs), arrow(h), N)
    right, _ = compose1(arrow(one_h), arrow(a_not), SUM(ONE, TWO))
    lp, rp = present(left), present(right)
    dif = [c for c in values(ONEN, 12) if fun(lp, c) != fun(rp, c)]
    tot += 1
    c = dif[0]
    T = point(c) + consumers([fun(lp, c)])
    r1 = both(left, T, {'i': ONEN, 'o': TWO})[2]
    r2 = both(right, T, {'i': ONEN, 'o': TWO})[2]
    sepd += (r1 == 'pass' and r2 == 'fail')
print('(3b) random h: h o [z,s] and [a,not] o (1+h), executed (E1), separated by a graph probe on '
      'E1 and E2: %d of %d' % (sepd, tot))

# (4) ----------------------------------------------------------------------------------------
y = var('y', N)
iseven = [[ray(+1, 'p', Z), ray(-1, 'o', A_)], [ray(+1, 'p', num(1)), ray(-1, 'o', B_)],
          [ray(+1, 'p', S(y, 2)), ray(-1, 'k', y)],
          [ray(+1, 'k', Z), ray(-1, 'o', A_)], [ray(+1, 'k', num(1)), ray(-1, 'o', B_)],
          [ray(+1, 'k', S(y, 2)), ray(-1, 'k', y)]]
TYe = {'p': N, 'k': N, 'o': TWO}
gen = [[ray(-1, 'p', var('v', N))], [ray(+1, 'o', var('ww', TWO))]]
r1 = vh.verdict(iseven, gen, TYe, 8, detail=True)
r2 = vtb.verdict(const2(iseven), const2(gen), TY2(TYe), method='cover', K=3, detail=True)
print('(4) is-even in R_c+ against the generic test: E1 %s (why: %s); E2 %s (why: %s)' % (
    r1[0], r1[1].get('why'), r2[0], r2[1].get('why')))
for n in range(4):
    T = [[ray(-1, 'p', num(n))], [ray(+1, 'o', var('ww', TWO))]]
    a = vh.verdict(iseven, T, TYe, 8, detail=True)
    b = vtb.verdict(const2(iseven), const2(T), TY2(TYe), method='cover', K=3, detail=True)
    print('    closed input %d: E1 %s (%s), E2 %s (%s)' % (n, a[0], a[1].get('why'), b[0], b[1].get('why')))
print('    with every partner condition off (E1, partner=none), classes up to alternatives:')
for VBx in (6, 8, 10, 12):
    res, info = vh.verdict(iseven, gen, TYe, VBx, partner='none', detail=True)
    print('      generic test, VB %2d: %d classes (%d correct saturated diagrams), overflow %s' % (
        VBx, info['n_classes'], info['n_diagrams'], info['overflow']))
for n in range(5):
    T = [[ray(-1, 'p', num(n))], [ray(+1, 'o', var('ww', TWO))]]
    res, info = vh.verdict(iseven, T, TYe, 2 * n + 6, partner='none', detail=True)
    print('      closed input %d, VB %d: %d classes, overflow %s' % (n, 2 * n + 6, info['n_classes'],
                                                                   info['overflow']))
# finite truncations of the infinite parity split are not exhaustive, hence not members
for M_ in (4, 8):
    h = [(num(i), A_ if i % 2 == 0 else B_) for i in range(M_)]
    T = point(num(M_))
    print('    parity truncated to [0, %d) against [-i(%d)]: %s' % (M_, M_, both(arrow(h), T, {'i': N, 'o': TWO})))
print('time %.1fs' % (time.time() - T0))
