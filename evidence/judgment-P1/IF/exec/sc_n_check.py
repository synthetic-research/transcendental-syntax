"""SC n_check: TFa's Theorem 1 and its consequences for the infinite sort N, at L = {l}, in the
typed universe, under P_sh, on VH's executor (vh.py copied unchanged; sha256 1ff310dea0aa...).
Evidence only; bounds printed.  Standard library only.

N's terms: s^n(0) (instances {n}) and s^n(v) with v : N (instances {m >= n}).
Families (bounded):
  P  = points [-l(t)], t in {s^n(0): n <= 5} u {s^n(v): n <= 3};
  F  = well-formed tests (G, k): G a set of <= 3 pairwise non-unifiable guards from
       {s^n(0): n <= 5} u {s^n(y): n <= 4}, k in {0, 1, 2} blank stars; plus G empty;
  M  = malformed tests (a - ray at l, two + rays in a star, mixed star, unifiable guards);
  C  = candidates: the points P and non-point constellations (two stars, point + blank,
       blank alone, the empty constellation, a two-ray star).
Checks:
  (1) Theorem 1 for N: verdict(point, test) equals the instance-set prediction on P x F;
      every point fails every malformed test.
  (2) Bas^perp within F (Bas approximated by the numerals 0..7, deeper than every guard),
      then Bas^perpperp within C: expected = all points (generic and partial included), and
      no non-point candidate.
  (3) Kleene chain from the empty set: X_n = {0, ..., s^(n-1)(0)}; X_n^perpperp within C is
      X_n itself (no partial point) for n = 1..4.
  (4) Kleene chain from {v}: {0, s(v)}^perpperp within C = {0, s(v), v}; and
      {0, s(0), s^2(v), s(v)}^perpperp within C = {0, s(0), s^2(v), s(v), v}.
  (5) Theorem 2's formula on random finite sets X of 1-3 points:
      X^perpperp = {t : exists x in X, [[x]] subset [[t]] subset U[[x]]}.
Overflow (a partial diagram needing more than VB vertices) is counted separately; the
executor treats it as failure.  No conclusion below rests on an overflowed pair unless stated.
"""
import itertools
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vh  # noqa: E402
from vh import Var, ZERO, suc, num, ray, unifiable, verdict  # noqa: E402

VB = 10
TY = {'l': 'N'}
T0 = time.time()


def sv(n, name):
    return num(n, Var(name, 'N'))


def inst(t):
    """Instance set of an N-term: ('fin', n) = {n} or ('up', n) = {m >= n}."""
    k = 0
    while t[0] == 'f' and t[1] == 's':
        k += 1
        t = t[2][0]
    return ('fin', k) if t == ZERO else ('up', k)


def meets(a, b):
    if a[0] == 'fin' and b[0] == 'fin':
        return a[1] == b[1]
    if a[0] == 'fin':
        return a[1] >= b[1]
    if b[0] == 'fin':
        return b[1] >= a[1]
    return True


def subset(a, b):
    if a[0] == 'fin':
        return b[1] == a[1] if b[0] == 'fin' else a[1] >= b[1]
    return b[0] == 'up' and a[1] >= b[1]


def covered(a, sets):
    """[[a]] subset of the union of the instance sets in `sets` (all finite or final)."""
    if a[0] == 'fin':
        return any(meets(a, s) for s in sets)
    ups = [s[1] for s in sets if s[0] == 'up']
    if not ups:
        return False
    m = min(ups)
    fins = {s[1] for s in sets if s[0] == 'fin'}
    return all(k in fins for k in range(a[1], m)) if m > a[1] else True


def tstr(t):
    return vh.tstr(t)


points = [num(n) for n in range(6)] + [sv(n, 'v') for n in range(4)]
P = [[[ray(-1, 'l', t)]] for t in points]

pool = [num(n) for n in range(6)] + [sv(n, 'y') for n in range(5)]
G_sets = []
for k in range(1, 4):
    for G in itertools.combinations(pool, k):
        if all(not unifiable(g, h) for g, h in itertools.combinations(G, 2)):
            G_sets.append(G)
F = [((), k) for k in range(3)] + [(G, k) for G in G_sets for k in range(3)]


def test(G, k):
    return [[ray(+1, 'l', g)] for g in G] + [[] for _ in range(k)]


def predict(t, G, k):
    a = inst(t)
    if not G:
        return k == 0
    m = any(meets(a, inst(g)) for g in G)
    return (k == 0 and m) or (k == 1 and not m)


mal = []
samp = [num(0), num(2), sv(0, 'y'), sv(1, 'y'), sv(3, 'y')]
for g, h in itertools.product(samp, repeat=2):
    mal.append([[ray(+1, 'l', g), ray(+1, 'l', h)]])
    mal.append([[ray(-1, 'l', g)]])
    mal.append([[ray(-1, 'l', g)], [ray(+1, 'l', h)]])
    mal.append([[ray(+1, 'l', g), ray(-1, 'l', h)]])
    if g != h and unifiable(g, h):
        mal.append([[ray(+1, 'l', g)], [ray(+1, 'l', h)]])

print('== bounds: VB = %d; |P| = %d points; |F| = %d well-formed tests; |M| = %d malformed'
      % (VB, len(P), len(F), len(mal)))

# (1) Theorem 1 for N
mism, ovf, npairs = [], 0, 0
cache = {}
for pi, Pt in enumerate(P):
    for fi, (G, k) in enumerate(F):
        res, info = verdict(Pt, test(G, k), TY, VB, detail=True)
        cache[(pi, fi)] = res
        npairs += 1
        if info.get('overflow'):
            ovf += 1
        if res != predict(points[pi], G, k):
            mism.append((tstr(points[pi]), [tstr(g) for g in G], k, res, info))
mal_pass = []
for Pt, t in zip(P, points):
    for T in mal:
        if verdict(Pt, T, TY, VB):
            mal_pass.append((tstr(t), vh.cstr(T)))
print('(1) Theorem 1 for N: %d point-test pairs, %d mismatches, %d overflowed; '
      'malformed tests passed by some point: %d' % (npairs, len(mism), ovf, len(mal_pass)))
for m in mism[:10]:
    print('    mismatch:', m)

# candidates
others = [
    ('two points', [[ray(-1, 'l', num(0))], [ray(-1, 'l', num(1))]]),
    ('point + blank', [[ray(-1, 'l', Var('v', 'N'))], []]),
    ('blank alone', [[]]),
    ('empty constellation', []),
    ('two-ray star', [[ray(-1, 'l', num(0)), ray(-1, 'l', num(1))]]),
    ('consumer', [[ray(+1, 'l', Var('w', 'N'))]]),
]
C = [(tstr(t), Pt) for t, Pt in zip(points, P)] + others


def orth_tests(X):
    """X: list of member constellations. Returns the tests of F passed by every member."""
    out = []
    for (G, k) in F:
        T = test(G, k)
        if all(verdict(M, T, TY, VB) for M in X):
            out.append((G, k))
    return out


def biorth(X):
    tests = orth_tests(X)
    mem = []
    for name, cand in C:
        if all(verdict(cand, test(G, k), TY, VB) for (G, k) in tests):
            mem.append(name)
    return mem, len(tests)


def pt(t):
    return [[ray(-1, 'l', t)]]


# (2) Bas_N^perpperp
bas = [pt(num(n)) for n in range(8)]
mem, nt = biorth(bas)
print('(2) Bas^perp within F: %d tests; Bas^perpperp within C: %s' % (nt, mem))

# (3) Kleene chain from the empty set
for n in range(1, 5):
    Xn = [pt(num(i)) for i in range(n)]
    mem, nt = biorth(Xn)
    print('(3) X_%d = {0..%d}: X^perp has %d tests; X^perpperp within C = %s' % (n, n - 1, nt, mem))

# (4) Kleene chain from {v}
for X, label in [([pt(num(0)), pt(sv(1, 'v'))], '{0, s(v)}'),
                 ([pt(num(0)), pt(num(1)), pt(sv(2, 'v')), pt(sv(1, 'v'))],
                  '{0, s(0), s^2(v), s(v)}'),
                 ([pt(Var('v', 'N'))], '{v}')]:
    mem, nt = biorth(X)
    print('(4) %s: X^perp has %d tests; X^perpperp within C = %s' % (label, nt, mem))

# (5) Theorem 2's formula on random finite X
rng = random.Random(7)
bad, done = [], 0
for _ in range(60):
    Xt = rng.sample(points, rng.randint(1, 3))
    mem, _ = biorth([pt(t) for t in Xt])
    sets = [inst(x) for x in Xt]
    pred = [tstr(t) for t in points
            if any(subset(inst(x), inst(t)) for x in Xt) and covered(inst(t), sets)]
    got = [m for m in mem if m in {tstr(t) for t in points}]
    nonpt = [m for m in mem if m not in {tstr(t) for t in points}]
    done += 1
    if sorted(got) != sorted(pred) or nonpt:
        bad.append(([tstr(x) for x in Xt], got, pred, nonpt))
print('(5) Theorem 2 for N on %d random finite X: %d mismatches' % (done, len(bad)))
for b in bad[:10]:
    print('    mismatch:', b)
print('elapsed %.0f s' % (time.time() - T0))
