"""IF c2: Kleene iteration for N = mu X. 1 + X at L = {l}, phi(X) = ({z} u s(X))^perpperp, on
executors A (vh + tfsorts) and B (vta). Bounded: biorthogonals are taken within a finite test family
F and a finite candidate pool C (bounds printed). Since F is a subfamily of all tests,
X^perp_F is contained in X^perp, so a computed X^perpperp_F can only be LARGER than the true one;
agreement with the hand prediction is evidence, a surplus would be a bound artefact.
Checks:
 (a) phi^n(empty) = {0, ..., n-1} for n <= 5;
 (b) Bas^perpperp (Bas = numerals 0..6, as deep as every guard) = every point of C, no non-point;
 (c) the chain from {v}: Y_n = phi^n({v}) = {0..n-1} u {v, s v, ..., s^n v} (within C), n <= 3;
 (d) the formula phi(W) = {z} u s(W^perpperp) u (v iff U_W = N) on random finite W;
 (e) a sparse operator psi(X) = ({z} u s(s(X)))^perpperp: psi^n(empty) = {0, 2, ..., 2n-2} and
     no partial point enters (the union of its chain is closed: no tail in the support)."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'exec'))
import nx      # noqa: E402
import ifsem   # noqa: E402
from nx import num, var, point, test  # noqa: E402

T0 = time.time()
N = 'N'
TY = {'l': N}
W_ = 16
v = var('v', N)
y = var('y', N)
# Version 2 (version 1, with at most 3 guards per test, kept as out/c2_kleene_v1_3guards.*, showed
# bound artefacts: separating closed 3 from phi^3({v}) needs the 4-guard test {0,1,2,4}).
# F now contains EVERY realisable guard set of depth <= 6: the finite non-empty S of [0, 7), and
# S u {s^m(y)} with S a subset of [0, m), m <= 6. With members of depth <= 4 and candidate points of
# depth <= 5, every separation that Theorem 2 needs lies in F (hand check in the report).
F = [((), 0)]
for m in range(0, 7):
    for r in range(0, m + 1):
        for S in itertools.combinations(range(m), r):
            G = tuple(num(i) for i in S) + (num(m, y),)
            F += [(G, 0), (G, 1)]
for r in range(1, 8):
    for S in itertools.combinations(range(7), r):
        G = tuple(num(i) for i in S)
        F += [(G, 0), (G, 1)]
PTS = [num(n) for n in range(6)] + [num(n, v) for n in range(5)]
NONPTS = [('two points', [[(-1, 'l', num(0))], [(-1, 'l', num(1))]]),
          ('point + blank', [[(-1, 'l', v)], []]),
          ('blank alone', [[]]), ('empty constellation', []),
          ('two-ray star', [[(-1, 'l', num(0)), (-1, 'l', num(1))]]),
          ('consumer', [[(+1, 'l', var('w', N))]])]
CAND = [(nx.show(t), point(t)) for t in PTS] + NONPTS
print('== bounds: VB = 10; F: %d tests (every realisable guard set of depth <= 6, k <= 1, plus the '
      'empty test); C: %d points (s^<=5(0), s^<=4(v)) and %d non-points' % (len(F), len(PTS), len(NONPTS)))


def biorth(X, fn):
    """X: list of constellations. Returns (names of candidates in X^perpperp within F, |X^perp_F|,
    overflow count)."""
    ovf = 0
    perp = []
    for (G, k) in F:
        ok = True
        for M in X:
            r, _ = fn(M, test(G, k), TY)
            ovf += r == 'overflow'
            if r != 'pass':
                ok = False
                break
        if ok:
            perp.append((G, k))
    mem = []
    for name, c in CAND:
        if all(fn(c, test(G, k), TY)[0] == 'pass' for (G, k) in perp):
            mem.append(name)
    return mem, len(perp), ovf


def s_(t):
    return ('S', t)


def pts_of(names):
    m = {nx.show(t): t for t in PTS}
    return [m[n] for n in names if n in m]


for e, fn in [('A', nx.verdictA), ('B', nx.verdictB)]:
    print('---- executor %s' % e)
    # (a)
    X = []
    for n in range(6):
        mem, np_, ov = biorth([point(t) for t in X], fn) if X else ([], len(F), 0)
        exp = [nx.show(num(i)) for i in range(n)]
        print('(a) phi^%d(empty) = %s  [expected %s] %s  perp=%d ovf=%d' % (
            n, mem, exp, 'OK' if sorted(mem) == sorted(exp) else 'MISMATCH', np_, ov))
        X = [num(0)] + [s_(t) for t in pts_of(mem)]
    # (b)
    mem, np_, ov = biorth([point(num(n)) for n in range(7)], fn)
    allpts = [nx.show(t) for t in PTS]
    print('(b) Bas(0..6)^perpperp = %d candidates; all points and no non-point: %s  perp=%d ovf=%d'
          % (len(mem), sorted(mem) == sorted(allpts), np_, ov))
    # (c)
    Y = [v]
    for n in range(4):
        mem, np_, ov = biorth([point(t) for t in Y], fn)
        exp = [nx.show(num(i)) for i in range(n)] + [nx.show(num(i, v)) for i in range(n + 1)]
        print('(c) phi^%d({v}) = %s  %s  perp=%d ovf=%d' % (
            n, mem, 'OK' if sorted(mem) == sorted(exp) else 'MISMATCH (expected %s)' % exp, np_, ov))
        Y = [num(0)] + [s_(t) for t in pts_of(mem)]
    # (d)
    rng = random.Random(11)
    bad = 0
    small = [t for t in PTS if ifsem.depth(t) <= 3]
    for _ in range(25):
        Wset = rng.sample(small, rng.randint(1, 3))
        lhs, _, _ = biorth([point(num(0))] + [point(s_(t)) for t in Wset], fn)
        wbb, _, _ = biorth([point(t) for t in Wset], fn)
        U = frozenset().union(*[ifsem.inst(t, N, W_) for t in Wset])
        exhaustive = U == frozenset(ifsem.values(N, W_))
        rhs = {nx.show(num(0))} | {nx.show(s_(t)) for t in pts_of(wbb)} | (
            {nx.show(v)} if exhaustive else set())
        lhs_in = {x for x in lhs if x in {nx.show(t) for t in PTS}}
        rhs_in = {x for x in rhs if x in {nx.show(t) for t in PTS}}
        if lhs_in != rhs_in or len(lhs_in) != len(lhs):
            bad += 1
            print('   (d) mismatch W=%s lhs=%s rhs=%s' % ([nx.show(t) for t in Wset], lhs, rhs))
    print('(d) phi formula on 25 random finite W (within C): %d mismatches' % bad)
    # (e)
    X = []
    for n in range(4):
        mem, np_, ov = biorth([point(t) for t in X], fn) if X else ([], len(F), 0)
        exp = [nx.show(num(2 * i)) for i in range(n) if 2 * i < 6]
        print('(e) psi^%d(empty) = %s  %s' % (n, mem, 'OK' if sorted(mem) == sorted(exp) else
                                               'MISMATCH (expected %s)' % exp))
        X = [num(0)] + [s_(s_(t)) for t in pts_of(mem)]
print('elapsed %.0f s' % (time.time() - T0))
