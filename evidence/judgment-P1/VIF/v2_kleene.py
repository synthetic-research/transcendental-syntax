"""VIF v2: formation at N on my executor, against the exact Theorem 2_N formula (symbolic).
Biorthogonals are taken inside a finite test family F and a finite candidate pool C:
  F = the empty test, and every (G, k), k in {0, 1}, with G a realisable guard set of depth <= D:
      the finite non-empty S of [0, D], and S u {s^m(y)} with S a subset of [0, m), m <= D.
  C = numerals 0..D, s^j(v) for j <= D-1, and 8 non-point candidates.
Since F is a subfamily of all tests, X^perp_F contains... no: X^perp_F is a SUBSET of X^perp, so the
computed X^perpperp_F is a SUPERSET of the true X^perpperp; agreement with the formula on C is
evidence, a surplus would be a bound artefact. With D >= depth(candidate) + 1 every separation used
in the proof of Theorem 2_N ((N minus [[t]], 0) and ({c}, 1)) lies in F, so on C the computed result
is exact (hand check: the complements are [0, m) or [0, m) u {s^(m+1) y}, depth <= m + 1).
Checks: (a) phi^n(empty), n <= 6; (b) Bas^perpperp; (c) phi^n({v}), n <= 5; (d) the phi formula
on 40 random finite W; (e) psi = ({z} u s^2(X))^perpperp from empty; (f) Theorem 2_N on 60 random
finite X; (g) structured INFINITE X (evens, odds u {s^3 y}, cofinite, {s^(2k) y}), using a
truncation of X that is exact against F (members deeper than D + 1 meet the same guards of F as a
member of depth D + 1 of the same shape)."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vif  # noqa: E402
from vif import num, V, point, test, verdict, instN, meetsN, subsetN, show, S  # noqa: E402

T0 = time.time()
D = 7
TY = {'l': 'N'}
y, v = V('y', 'N'), V('v', 'N')
F = [((), 0)]
for m in range(D + 1):
    for r in range(m + 1):
        for Sset in itertools.combinations(range(m), r):
            G = tuple(num(i) for i in Sset) + (num(m, y),)
            F += [(G, 0), (G, 1)]
for r in range(1, D + 2):
    for Sset in itertools.combinations(range(D + 1), r):
        G = tuple(num(i) for i in Sset)
        F += [(G, 0), (G, 1)]
PTS = [num(n) for n in range(D)] + [num(j, v) for j in range(D)]  # depth <= D - 1: every separation in F
NONPTS = [('two points', [[(-1, 'l', num(0))], [(-1, 'l', num(1))]]),
          ('point + blank', [[(-1, 'l', v)], []]),
          ('blank alone', [[]]), ('empty constellation', []),
          ('two - rays', [[(-1, 'l', num(0)), (-1, 'l', num(1))]]),
          ('consumer', [[(+1, 'l', V('w', 'N'))]]),
          ('- and + in one star', [[(-1, 'l', v), (+1, 'l', num(0))]]),
          ('point + consumer', [[(-1, 'l', v)], [(+1, 'l', num(3))]])]
print('bounds: D = %d, VB = 10; |F| = %d tests; C: %d points and %d non-points' % (
    D, len(F), len(PTS), len(NONPTS)))
CACHE = {}


def ver(M, Tk):
    key = (repr(M), Tk)
    if key not in CACHE:
        CACHE[key] = verdict(M, test(*Tk), TY, VB=10)
    return CACHE[key]


OVF = [0]


def perp(X):
    out = []
    for Tk in F:
        ok = True
        for t in X:
            r = ver(point(t), Tk)
            OVF[0] += r == 'overflow'
            if r != 'pass':
                ok = False
                break
        if ok:
            out.append(Tk)
    return out


def biorth(X):
    P = perp(X)
    mem_pts = [t for t in PTS if all(ver(point(t), Tk) == 'pass' for Tk in P)]
    mem_np = [n for n, c in NONPTS if all(ver(c, Tk) == 'pass' for Tk in P)]
    return mem_pts, mem_np, len(P)


def formula(X, cands):
    """Theorem 2_N: t in X^perpperp iff some [[x]] <= [[t]] <= U_X."""
    out = []
    for t in cands:
        it = instN(t)
        if not any(subsetN(instN(x), it) for x in X):
            continue
        # [[t]] <= U_X, U_X a union of points and up-sets
        ups = [n for (k, n) in map(instN, X) if k == 'up']
        pts_ = {n for (k, n) in map(instN, X) if k == 'pt'}
        lo = min(ups) if ups else None
        if it[0] == 'pt':
            ok = it[1] in pts_ or (lo is not None and it[1] >= lo)
        else:
            ok = lo is not None and all(n in pts_ for n in range(it[1], lo)) if lo is not None else False
            if lo is not None and it[1] >= lo:
                ok = True
        if ok:
            out.append(t)
    return out


def names(ts):
    return sorted(show(t) for t in ts)


bad = 0
# (a)
X = []
for n in range(7):
    if n == 0:
        mem, np_, k = [], [], len(F)
    else:
        mem, np_, k = biorth(X)
    exp = [num(i) for i in range(n)]
    ok = names(mem) == names(exp) and not np_
    bad += not ok
    print('(a) phi^%d(empty) = %s  non-points %s  |perp| = %d  %s' % (n, names(mem), np_, k,
                                                                       'OK' if ok else 'MISMATCH'))
    X = [num(0)] + [S(t) for t in mem]
# (b)
mem, np_, k = biorth([num(n) for n in range(D + 2)])
ok = names(mem) == names(PTS) and not np_
bad += not ok
print('(b) Bas(0..%d)^perpperp: %d of %d points, non-points %s, |perp| = %d  %s' % (
    D + 1, len(mem), len(PTS), np_, k, 'OK' if ok else 'MISMATCH'))
# (c)
X = [v]
for n in range(6):
    mem, np_, k = biorth(X)
    exp = [num(i) for i in range(n)] + [num(i, v) for i in range(n + 1)]
    ok = names(mem) == names(exp) and not np_
    bad += not ok
    print('(c) phi^%d({v}) = %s  |perp| = %d  %s' % (n, names(mem), k, 'OK' if ok else 'MISMATCH'))
    X = [num(0)] + [S(t) for t in mem]
# (d)
rng = random.Random(7)
small = [t for t in PTS if (instN(t)[1] <= 3)]
dbad = 0
for _ in range(40):
    W = rng.sample(small, rng.randint(1, 3))
    lhs, np1, _ = biorth([num(0)] + [S(t) for t in W])
    wbb = formula(W, PTS)
    exhaustive = any(instN(t) == ('up', 0) for t in W) or (
        any(instN(t)[0] == 'up' for t in W) and
        all(any(meetsN(('pt', n), instN(t)) for t in W) for n in range(D + 2)))
    rhs = [num(0)] + [S(t) for t in wbb] + ([v] if exhaustive else [])
    rhs = [t for t in rhs if any(t == p for p in PTS)]
    if names(lhs) != names(rhs) or np1:
        dbad += 1
        print('   (d) mismatch W = %s: lhs %s rhs %s' % (names(W), names(lhs), names(rhs)))
bad += dbad
print('(d) phi formula ({z} u s(W))^perpperp = {z} u s(W^perpperp) u (v iff U_W = N): 40 random W, '
      '%d mismatches' % dbad)
# (e)
X = []
for n in range(4):
    mem, np_, _ = biorth(X) if X else ([], [], 0)
    exp = [num(2 * i) for i in range(n)]
    ok = names(mem) == names(exp)
    bad += not ok
    print('(e) psi^%d(empty) = %s  %s' % (n, names(mem), 'OK' if ok else 'MISMATCH'))
    X = [num(0)] + [S(S(t)) for t in mem]
# (f)
fbad = 0
for _ in range(60):
    X = rng.sample(PTS[:5] + PTS[D + 1:D + 5], rng.randint(1, 3))
    mem, np_, _ = biorth(X)
    if names(mem) != names(formula(X, PTS)) or np_:
        fbad += 1
        print('   (f) mismatch X = %s: got %s formula %s' % (names(X), names(mem), names(formula(X, PTS))))
bad += fbad
print('(f) Theorem 2_N on 60 random finite X: %d mismatches' % fbad)
# (g) infinite X, truncated exactly against F: a member deeper than D + 1 meets the same guards of F
# as the member of depth D + 1 of the same kind (closed / up-set), so adding the truncation point
# D + 1 (and D + 2 for parity sets) represents the tail.
def evens():
    return [num(n) for n in range(0, D + 3, 2)]


def odds_s3y():
    return [num(n) for n in range(1, D + 3, 2)] + [num(3, y)]


def cofinite():  # N minus {2, 5}
    return [num(n) for n in range(D + 3) if n not in (2, 5)]


def s2ky():  # {s^(2k)(y)}: U = N
    return [num(2 * k, y) for k in range(0, (D + 3) // 2 + 1)]


def formula_inf(closed_in, up_starts_min, inU, cands):
    """Theorem 2_N for an infinite X given symbolically: closed_in(c): c is a closed member;
    infinitely many closed members, or up_starts_min(n): some up-set member s^k(y) with k >= n;
    inU(k): k in U_X (checked on k < 3D, enough here since every U below is periodic or cofinite
    from 6 on)."""
    out = []
    for t in cands:
        kind, n = instN(t)
        if kind == 'pt':
            if closed_in(n) and inU(n):
                out.append(t)
        else:
            some_inside = any(closed_in(c) for c in range(n, 3 * D)) or up_starts_min(n)
            if some_inside and all(inU(k) for k in range(n, 3 * D)):
                out.append(t)
    return out


gbad = 0
SPECS = [('evens', evens, lambda c: c % 2 == 0, lambda n: False, lambda k: k % 2 == 0),
         ('odds u {s^3 y}', odds_s3y, lambda c: c % 2 == 1, lambda n: n <= 3,
          lambda k: k % 2 == 1 or k >= 3),
         ('N minus {2,5}', cofinite, lambda c: c not in (2, 5), lambda n: False,
          lambda k: k not in (2, 5)),
         ('{s^(2k) y : k}', s2ky, lambda c: False, lambda n: True, lambda k: True)]
for name, Xf, cin, ups, inU in SPECS:
    X = Xf()
    mem, np_, k = biorth(X)
    pred = formula_inf(cin, ups, inU, PTS)
    ok = names(mem) == names(pred) and not np_
    gbad += not ok
    print('(g) %-16s X^perpperp on C = %s  %s' % (name, names(mem),
                                                  'agrees with the formula' if ok else
                                                  'MISMATCH, formula %s' % names(pred)))
bad += gbad
print('total mismatches: %d; overflow verdicts while computing perps: %d; distinct verdicts %d; '
      'elapsed %.0f s' % (bad, OVF[0], len(CACHE), time.time() - T0))
