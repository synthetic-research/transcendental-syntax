"""k2: gate K2, the adequacy target.  Evidence for Lemma L (linearisation) and for two
non-isomorphisms of the target category PM.  No executor is needed: these are statements about
pattern families and functions (the hand proofs are in the report).

(1) Lemma L at N x N, exhaustively for small families: every family of <= 4 pairwise non-unifiable
    patterns from the pool P (each coordinate 0, 1, x, s(x), y, s(y); 36 patterns) that contains a
    pattern with a repeated N variable is checked for coverage of the window [0, 9]^2.  Prediction:
    none covers.  Control: families of linear patterns that cover the window exist.
(2) Lemma L at N x (N x N), randomly: greedy maximal disjoint families grown from a non-linear
    pattern never cover the window [0, 7]^3; grown from a linear pattern they sometimes do.
(3) N + N is not isomorphic to N in PM, illustrated: no presentation N -> N + N (split depth <= 3,
    tails inl/inr(s^j x), j <= 2, or constants) is injective with image containing the window, and no
    presentation N + N -> N (per-summand split depth <= 2, shifts <= 3) is injective on the window.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools
import random
import time
from iklib import *  # noqa: F401,F403

T0 = time.time()
N = NAT
x, y, u = var('x', N), var('y', N), var('u', N)
ENT = [Z, num(1), x, S(x), y, S(y)]
POOL = [PAIR(a, b) for a in ENT for b in ENT]


def nonlinear(p):
    oc = occs(p)
    return len(oc) != len({n for n, _ in oc})


def covers(F, W, dims=2):
    vals = values(PROD(N, N), W - 1) if dims == 2 else values(PROD(N, PROD(N, N)), W - 1)
    return all(any(match(p, c) is not None for p in F) for c in vals)


def disjoint_fam(F):
    return all(not unifiable(a, b) for a, b in itertools.combinations(F, 2))


nl = [p for p in POOL if nonlinear(p)]
lin = [p for p in POOL if not nonlinear(p)]
n_fam = n_cov_nl = 0
for r in range(0, 4):
    for rest in itertools.combinations(POOL, r):
        for p in nl:
            if p in rest:
                continue
            F = (p,) + rest
            if not disjoint_fam(F):
                continue
            n_fam += 1
            if covers(F, 10):
                n_cov_nl += 1
                print('  NON-LINEAR FAMILY COVERS', [ts(q) for q in F])
n_lin = n_cov_lin = 0
for r in range(1, 5):
    for F in itertools.combinations(lin, r):
        if not disjoint_fam(F):
            continue
        n_lin += 1
        n_cov_lin += covers(F, 10)
print('(1) N x N: %d disjoint families (<= 4 patterns) containing a repeated-variable pattern '
      '(%d such patterns in the pool), covering [0,9]^2: %d.  Control: %d disjoint linear families, '
      '%d of them cover.' % (n_fam, len(nl), n_cov_nl, n_lin, n_cov_lin))

# (2) ---------------------------------------------------------------------------------------
rng = random.Random(5)
E3 = [Z, num(1), x, S(x), y, S(y), u, S(u)]
POOL3 = [PAIR(a, PAIR(b, c)) for a in E3 for b in E3 for c in E3]
nl3 = [p for p in POOL3 if nonlinear(p)]
lin3 = [p for p in POOL3 if not nonlinear(p)]
res = {'nonlinear seed': [0, 0], 'linear seed': [0, 0]}
for trial in range(400):
    seed_nl = trial % 2 == 0
    p = rng.choice(nl3 if seed_nl else lin3)
    F = [p]
    order = POOL3[:]
    rng.shuffle(order)
    for q in order:
        if all(not unifiable(q, r) for r in F):
            F.append(q)
    key = 'nonlinear seed' if seed_nl else 'linear seed'
    res[key][0] += 1
    if covers(F, 8, dims=3):
        res[key][1] += 1
        if seed_nl:
            print('  NON-LINEAR GREEDY FAMILY COVERS', [ts(q) for q in F])
print('(2) N x (N x N), greedy maximal disjoint families from the pool (each coordinate 0, 1, x, s(x), '
      'y, s(y), u, s(u)); [trials, covering [0,7]^3]: %s' % res)

# (3) ---------------------------------------------------------------------------------------
W = 12
tails = [lambda t, j=j: INL(S(t, j)) for j in range(3)] + [lambda t, j=j: INR(S(t, j)) for j in range(3)]
cvals = values(SUM(N, N), 3)
cnt = bij = 0
for k in range(4):
    for head in itertools.product(cvals, repeat=k):
        for tl in tails + [lambda t, c=c: c for c in cvals[:4]]:
            f = [(num(i), head[i]) for i in range(k)] + [(S(x, k), tl(x))]
            img = [repr(fun(f, num(n))) for n in range(4 * W)]
            cnt += 1
            if len(set(img)) == len(img) and all(repr(v) in set(img) for v in values(SUM(N, N), W)):
                bij += 1
print('(3a) presentations N -> N+N (head <= 3 values from numerals <= 3, tail inl/inr(s^j x) or a '
      'constant): %d; injective on [0,%d) with image containing the window of N+N up to %d: %d'
      % (cnt, 4 * W, W, bij))
cnt = inj = 0
for k1 in range(3):
    for k2 in range(3):
        for j1 in range(4):
            for j2 in range(4):
                for h1 in itertools.product(range(4), repeat=k1):
                    for h2 in itertools.product(range(4), repeat=k2):
                        f = [(INL(num(i)), num(h1[i])) for i in range(k1)] + \
                            [(INL(S(x, k1)), S(x, j1))] + \
                            [(INR(num(i)), num(h2[i])) for i in range(k2)] + \
                            [(INR(S(x, k2)), S(x, j2))]
                        img = [repr(fun(f, c)) for c in values(SUM(N, N), W)]
                        cnt += 1
                        inj += len(set(img)) == len(img)
print('(3b) presentations N+N -> N with shifted tails on both summands: %d; injective on the window '
      '(numerals <= %d): %d' % (cnt, W, inj))
print('time %.1fs' % (time.time() - T0))
