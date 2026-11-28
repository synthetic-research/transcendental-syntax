"""VIF v3: N x N on my executor and by an exact cover computation.
(a) SC's compactness: X_M = off-diagonal points < M plus pair(x, y); the test (Y_M, 0) with Y_M the
    off-diagonal points < M lies in X_M^perp and rejects pair(v, v).
(b) The escape criterion of IF section 1.8(b), tested on infinite families X (each with pair(x, y)
    added, so U = N^2), for the correlated point t = pair(s^i x, s^j x):
      criterion: t in X^perpperp iff some [[x]] lies in D(i, j), or for all finite R, C, Delta
      (delta not in Delta) infinitely many members miss W(R, C, Delta).
    Exact computation on truncations X_M: the least number of D-avoiding sets, each a maximal row
    tail R_r, a maximal column tail C_s, a full diagonal Delta_d (d != delta), or a single point
    outside D, that meet every member of X_M (an exact branch-and-bound set cover over the sets
    that meet some member). By the criterion's proof this minimum is bounded in M iff t is NOT in
    X^perpperp. For each non-member family one explicit realisable test is also run on my executor.
(c) G1 at N x N inside a test family: every point, correlated ones included, is in Bas^perpperp."""
import itertools
import os
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vif  # noqa: E402
from vif import num, V, point, test, verdict, pair, show  # noqa: E402

T0 = time.time()
NN = ('x', 'N', 'N')
TY = {'l': NN}
x, y, v = V('x', 'N'), V('y', 'N'), V('v', 'N')
P = lambda i, j: pair(num(i), num(j))  # noqa: E731
GEN = pair(x, y)
bad = 0

print('(a) compactness (SC):')
for M in range(2, 6):
    XM = [P(p, q) for p in range(M) for q in range(M) if p != q] + [GEN]
    YM = [P(p, q) for p in range(M) for q in range(M) if p != q]
    allpass = all(verdict(point(m), test(YM), TY) == 'pass' for m in XM)
    tv = verdict(point(pair(v, v)), test(YM), TY)
    ok = allpass and tv == 'fail'
    bad += not ok
    print('   M = %d: |Y_M| = %2d; every member of X_M passes (Y_M, 0): %s; pair(v, v): %s' % (
        M, len(YM), allpass, tv))


# ---- exact minimum cover of the members of X_M by D-avoiding sets -----------------------------
def min_cover(members, i, j, K=8, PMAX=40):
    """members: list of predicates on (p, q) restricted to the box [0, PMAX)^2 -- each a finite
    set of box points (the member's instance set intersected with the box; a member that is
    infinite is represented by its box part, enough because every candidate set below is
    determined by the box once PMAX exceeds every parameter by the margin used)."""
    delta = j - i
    inD = lambda p, q: q - p == delta and p >= i  # noqa: E731
    cands = []
    for r in range(PMAX):
        lo = r + delta + 1 if r >= i else 0
        cands.append(('R%d' % r, frozenset((r, q) for q in range(max(lo, 0), PMAX))))
    for s in range(PMAX):
        lo = s - delta + 1 if s >= j else 0
        cands.append(('C%d' % s, frozenset((p, s) for p in range(max(lo, 0), PMAX))))
    for d in range(-PMAX + 1, PMAX):
        if d != delta:
            cands.append(('Dg%d' % d, frozenset((p, p + d) for p in range(PMAX) if 0 <= p + d < PMAX)))
    mem = [frozenset(m) for m in members]
    if any(all(inD(p, q) for (p, q) in m) for m in mem):
        return 'a member lies in D', None
    pts_needed = set()
    for m in mem:
        for (p, q) in m:
            if not inD(p, q):
                pts_needed.add((p, q))
    cands += [('pt%s' % (pq,), frozenset([pq])) for pq in pts_needed]
    cands = [(n, s) for (n, s) in cands if any(s & m for m in mem)]
    best = [None]

    def rec(rem, chosen):
        if best[0] is not None and len(chosen) >= len(best[0]):
            return
        if not rem:
            best[0] = list(chosen)
            return
        if len(chosen) >= K:
            return
        m = min(rem, key=lambda m: sum(1 for (n, s) in cands if s & m))
        for (n, s) in cands:
            if s & m:
                rec([r for r in rem if not (s & r)], chosen + [n])
    rec(mem, [])
    return (len(best[0]) if best[0] else '>%d' % K), best[0]


BOX = 40


def box(pred):
    return {(p, q) for p in range(BOX) for q in range(BOX) if pred(p, q)}


# members as predicates on N^2 (exact), each with the box in which its meeting with W_Q is decided
FAMILIES = [
    ('SC: off-diagonal points', 0, 0, 'member',
     lambda M: [(lambda a, b, p=p, q=q: (a, b) == (p, q)) for p in range(M) for q in range(M) if p != q]),
    ('rows {p} x up(p+1)', 0, 0, 'non-member (Delta_1)',
     lambda M: [(lambda a, b, p=p: a == p and b >= p + 1) for p in range(M)]),
    ('rows {p} x up(2p+1)', 0, 0, 'member',
     lambda M: [(lambda a, b, p=p: a == p and b >= 2 * p + 1) for p in range(M)]),
    ('points (p, p+1)', 0, 0, 'non-member (Delta_1)',
     lambda M: [(lambda a, b, p=p: (a, b) == (p, p + 1)) for p in range(M)]),
    ('points (p, 2p+1)', 0, 0, 'member',
     lambda M: [(lambda a, b, p=p: (a, b) == (p, 2 * p + 1)) for p in range(M)]),
    ('(even, odd) points: TFa (x)', 1, 1, 'member',
     lambda M: [(lambda a, b, e=e, o=o: (a, b) == (e, o)) for e in range(0, M, 2) for o in range(1, M, 2)]),
    ('quadrants up(p) x up(p+3)', 0, 0, 'non-member (one diagonal)',
     lambda M: [(lambda a, b, p=p: a >= p and b >= p + 3) for p in range(M)]),
    ('points (p, p+1) and (p+1, p)', 0, 0, 'non-member (Delta_1, Delta_-1)',
     lambda M: [(lambda a, b, p=p: (a, b) in ((p, p + 1), (p + 1, p))) for p in range(M)]),
    ('columns up(2q+1) x {q}', 0, 0, 'member',
     lambda M: [(lambda a, b, q=q: b == q and a >= 2 * q + 1) for q in range(M)]),
    ('diagonal rays D(p, 2p+1)', 0, 0, 'member',
     lambda M: [(lambda a, b, p=p: b - a == p + 1 and a >= p) for p in range(M)]),
]


def misses_WQ(member, i, j, Q, R):
    """member misses W_Q = all R_r (r <= Q), C_s (s <= Q), Delta_d (|d| <= Q, d != delta), decided
    on the box [0, R)^2 (R is chosen beyond every parameter of the member and of W_Q)."""
    delta = j - i
    for a in range(R):
        for b in range(R):
            if not member(a, b):
                continue
            if a <= Q and (b >= a + delta + 1 if a >= i else True):
                return False
            if b <= Q and (a >= b - delta + 1 if b >= j else True):
                return False
            if abs(b - a) <= Q and b - a != delta:
                return False
    return True


print('(b) the escape criterion, exactly: for each parameter bound Q, the number of members of the')
print('    truncation X_M that miss W_Q (unbounded in M for every Q  <=>  t in X^perpperp):')
for name, i, j, exp, fam in FAMILIES:
    cells = []
    for Q in (1, 3, 6):
        cnt = []
        for M in (6, 12, 24):
            mem = fam(M)
            Rb = 2 * M + 2 * Q + 8
            cnt.append(sum(misses_WQ(m, i, j, Q, Rb) for m in mem))
        cells.append('Q=%d:%s' % (Q, '/'.join(map(str, cnt))))
    print('   %-30s t = pair(s^%d x, s^%d x), criterion %-30s misses at M = 6/12/24: %s' % (
        name, i, j, exp, '  '.join(cells)))

# explicit separating tests on my executor for the non-member families
print('    executor checks of the separating tests (members up to depth 7, pair(x, y) included):')
sep = [
    ('rows {p} x up(p+1)', [pair(num(p), num(p + 1, y)) for p in range(7)], [pair(x, num(1, x))]),
    ('points (p, p+1)', [P(p, p + 1) for p in range(7)], [pair(x, num(1, x))]),
    ('quadrants up(p) x up(p+3)', [pair(num(p, x), num(p + 3, y)) for p in range(7)],
     [pair(x, num(1, x))]),
    ('points (p, p+1) and (p+1, p)', [P(p, p + 1) for p in range(7)] + [P(p + 1, p) for p in range(7)],
     [pair(x, num(1, x)), pair(num(1, x), x)]),
]
for name, mems, G in sep:
    mp = all(verdict(point(m), test(G), TY) == 'pass' for m in mems + [GEN])
    tv = verdict(point(pair(v, v)), test(G), TY)
    ok = mp and tv == 'fail'
    bad += not ok
    print('     %-30s guards %s: members pass %s, pair(v, v) %s' % (name, [show(g) for g in G], mp, tv))

print('(c) G1 at N x N inside a family: Bas = closed points in [0, 5]^2')
pool = [P(i, j) for i in range(3) for j in range(3)] + [pair(num(i), num(j, y)) for i in range(2) for j in range(2)]
pool += [pair(num(i, x), num(j)) for i in range(2) for j in range(2)]
pool += [pair(num(i, x), num(j, y)) for i in range(2) for j in range(2)]
pool += [pair(num(i, x), num(j, x)) for i in range(2) for j in range(2)] + [V('g', NN)]
Gs = [()] + [G for m in (1, 2, 3) for G in itertools.combinations(pool, m)
              if all(not vif.unifiable(a, b) for a, b in itertools.combinations(G, 2))]
fam = [(G, k) for G in Gs for k in (0, 1)]
bas = [P(i, j) for i in range(6) for j in range(6)]
perp = [Tk for Tk in fam if all(verdict(point(b), test(*Tk), TY) == 'pass' for b in bas)]
cands = [P(1, 2), pair(v, v), pair(num(1, v), v), pair(v, num(2, v)), pair(x, y), V('w', NN),
         pair(num(1), v), pair(num(2, v), num(1))]
mem = [show(c) for c in cands if all(verdict(point(c), test(*Tk), TY) == 'pass' for Tk in perp)]
print('   family %d tests, Bas^perp in it: %d tests (all exhaustive or empty: %s); members among %d '
      'candidates: %s' % (len(fam), len(perp),
                          all(k == 0 for (G, k) in perp), len(cands), mem))
bad += len(mem) != len(cands)

print('(d) Theorem 2 for random FINITE X at N x N (correlated members and candidates included)')
import random  # noqa: E402
rng = random.Random(44)
WIN = 12
VALS = vif.values(NN, WIN)


def I(t):
    return frozenset(c for c in VALS if vif.match(t, c, {}))


POOL = [P(i, j) for i in range(3) for j in range(3)] + [pair(num(i), num(j, y)) for i in range(2) for j in range(3)]
POOL += [pair(num(i, x), num(j)) for i in range(3) for j in range(2)]
POOL += [pair(num(i, x), num(j, y)) for i in range(3) for j in range(3)]
POOL += [pair(num(i, x), num(j, x)) for i in range(3) for j in range(3)] + [V('w', NN)]
dbad = checked = 0
for _ in range(25):
    X = [vif.rename(t, 'X%d' % k) for k, t in enumerate(rng.sample(POOL, rng.randint(1, 3)))]
    U = frozenset().union(*[I(m) for m in X])
    perpX = [Tk for Tk in fam if all(verdict(point(m), test(*Tk), TY) == 'pass' for m in X)]
    for t in POOL:
        it = I(t)
        pred = it <= U and any(I(m) <= it for m in X)
        checked += 1
        if pred:
            ok = all(verdict(point(t), test(*Tk), TY) == 'pass' for Tk in perpX)
        else:
            if not it <= U:
                c = min(it - U, key=lambda c: repr(c))
                T = test([c], 1)
            else:
                Y = []
                for m in X:
                    if not any(c in I(m) for c in Y):
                        Y.append(min(I(m) - it, key=lambda c: repr(c)))
                T = test(Y)
            ok = verdict(point(t), T, TY) != 'pass' and all(verdict(point(m), T, TY) == 'pass' for m in X)
        if not ok:
            dbad += 1
            print('   MISMATCH X=%s t=%s pred=%s' % ([show(m) for m in X], show(t), pred))
bad += dbad
print('   25 random X (1-3 members from %d pool terms), %d candidate checks: %d mismatches' % (
    len(POOL), checked, dbad))
print('total mismatches %d; elapsed %.0f s' % (bad, time.time() - T0))
