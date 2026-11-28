"""VIF v4: IF's cyclic tests T_m at L' = {l : N, q : 2, q2 : 2}, and what else changes at L'.
(a) T_m against closed n <= 8 and s^j(v), j <= 6, m <= 4 (VB = 8 and 10); far pairs; controls.
(b) My variant C(c1, c2) = [+l(c1), -q(a), -q2(b)] + [+l(c2), -q(b), -q2(a)] + [+q(x), +q2(x)] + []
    with two CLOSED guards, at N, N x N and 2 x N: closed points pass, a point meeting both guards
    fails (P1), a point meeting at most one passes.
(c) Consequences at L' (among single-ray points): T_0 lies in ({z} u s(X))^perp for every set X of
    points (z and every s(t) pass T_0) and v fails T_0, so v is in no phi(X); the chain from {v} is
    not increasing; T_N is not phi-closed.
(d) Co-points at L': T_m passes every numeral; v separates T_m from eps; [] separates T_m from the
    empty test; s^m'(v) separates T_m from T_m' (m < m').
(e) eta-ref at L': eps, D_1 = {0, s y} and D_2 = {0, 1, s^2 y} against 1500 random typed
    member-side observers at L' (one to three stars, rays at l, q, q2, cycles allowed): any
    separation would refute the location-free reading of VH's eta-ref.
(f) Lemma C at L': [-l(v), -q(a)] passes the empty test and eps."""
import itertools
import os
import random
import sys
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import vif  # noqa: E402
from vif import num, V, point, test, verdict, A, B, TWO, pair, show  # noqa: E402

T0 = time.time()
TY = {'l': 'N', 'q': TWO, 'q2': TWO}
y, v, x = V('y', 'N'), V('v', 'N'), V('x', TWO)


def Tm(m, blank=True, cyclic=True):
    t = [[(+1, 'l', num(m)), (-1, 'q', A), (-1, 'q2', B)],
         [(+1, 'l', num(m + 1, y)), (-1, 'q', B), (-1, 'q2', A)]]
    t += [[(+1, 'q', x), (+1, 'q2', x)]] if cyclic else [[(+1, 'q', x)], [(+1, 'q2', V('x2', TWO))]]
    return t + ([[]] if blank else [])


bad = undec = 0
print('(a) T_m, m <= 4: closed n <= 8, s^j(v) j <= 6, VB = 8 and 10')
for m in range(5):
    row = []
    for t in [num(n) for n in range(9)] + [num(j, v) for j in range(7)]:
        k, n = vif.instN(t)
        exp = 'pass' if (k == 'pt' or n > m) else 'fail'
        got8, got10 = verdict(point(t), Tm(m), TY, VB=8), verdict(point(t), Tm(m), TY, VB=10)
        for g in (got8, got10):
            undec += g == 'overflow'
            if g != 'overflow' and (g == 'pass') != (exp == 'pass'):
                bad += 1
        row.append('%s:%s' % (show(t), got10))
    print('   T_%d: %s' % (m, ' '.join(row)))
far = 0
for m in (7, 15, 30):
    for t in [num(n) for n in (0, 6, 7, 8, 31, 60)] + [num(j, v) for j in (0, 6, 7, 8, 15, 16, 30, 31)]:
        k, n = vif.instN(t)
        exp = 'pass' if (k == 'pt' or n > m) else 'fail'
        g = verdict(point(t), Tm(m), TY, VB=8)
        undec += g == 'overflow'
        far += 1
        if g != 'overflow' and (g == 'pass') != (exp == 'pass'):
            bad += 1
            print('   far MISMATCH T_%d %s %s' % (m, show(t), g))
print('   far pairs (m in 7, 15, 30; n up to 60; j up to 31): %d checked' % far)
print('   controls on T_1:')
for t in [num(0), num(1), num(3), v, num(1, v), num(2, v)]:
    print('     %-6s without blank: %-5s  tree variant: %s' % (
        show(t), verdict(point(t), Tm(1, blank=False), TY), verdict(point(t), Tm(1, cyclic=False), TY)))
print('(a) mismatches %d, undecided (overflow) %d' % (bad, undec))

print('(b) two closed guards C(c1, c2) at three sorts')


def C2(c1, c2, site_sort):
    return [[(+1, 'l', c1), (-1, 'q', A), (-1, 'q2', B)], [(+1, 'l', c2), (-1, 'q', B), (-1, 'q2', A)],
            [(+1, 'q', x), (+1, 'q2', x)], []]


bbad = 0
for so, c1, c2, pts in [
        ('N', num(2), num(5), [num(2), num(5), num(4), v, num(3, v), num(5, v), num(2, v)]),
        (('x', 'N', 'N'), pair(num(1), num(1)), pair(num(2), num(3)),
         [pair(num(1), num(1)), pair(num(2), num(3)), pair(V('p', 'N'), V('p', 'N')),
          pair(V('p', 'N'), V('r', 'N')), pair(num(1, V('p', 'N')), num(1, V('p', 'N'))),
          pair(V('p', 'N'), num(2, V('p', 'N'))), pair(num(1, V('p', 'N')), num(2, V('p', 'N')))]),
        (('x', TWO, 'N'), pair(A, num(0)), pair(B, num(0)),
         [pair(A, num(0)), pair(V('c', TWO), num(0)), pair(V('c', TWO), num(1)), pair(A, V('p', 'N'))])]:
    TYs = {'l': so, 'q': TWO, 'q2': TWO}
    out = []
    for t in pts:
        W = 10
        it = vif.inst(t, so, W)
        both = c1 in it and c2 in it
        exp = 'inf' if both else 'pass'
        got = verdict(point(t), C2(c1, c2, so), TYs, VB=8)
        bbad += got != exp
        out.append('%s:%s%s' % (show(t), got, '' if got == exp else '(!)'))
    print('   %-22s guards %s, %s: %s' % (str(so), show(c1), show(c2), ' '.join(out)))
bad += bbad
print('(b) mismatches %d' % bbad)

print('(c) phi at L\': T_0 in ({z} u s(X))^perp for every X of points; v fails T_0')
sample = [num(n) for n in range(6)] + [num(j, v) for j in range(6)]
gens_pass = all(verdict(point(t), Tm(0), TY) == 'pass' for t in [num(0)] + [vif.S(t) for t in sample])
print('   z and s(t) for 12 sample points t (closed 0..5, s^j(v) j <= 5) pass T_0: %s; '
      'v against T_0: %s' % (gens_pass, verdict(point(v), Tm(0), TY)))
print('   so v is in no phi(X) at L\', the chain from {v} is not increasing ({v} not in phi({v})), '
      'and T_N is not phi-closed (among points)')

print('(d) co-points at L\'')
allnum = all(verdict(point(num(n)), Tm(m), TY) == 'pass' for n in range(10) for m in range(4))
print('   every numeral 0..9 passes T_0..T_3: %s' % allnum)
print('   v: eps %s, T_2 %s;  observer []: empty test %s, T_2 %s;  s^3(v): T_2 %s, T_3 %s' % (
    verdict(point(v), test([y]), TY), verdict(point(v), Tm(2), TY),
    verdict([[]], [], TY), verdict([[]], Tm(2), TY),
    verdict(point(num(3, v)), Tm(2), TY), verdict(point(num(3, v)), Tm(3), TY)))

print('(e) eta-ref at L\': eps vs D_1 vs D_2 against random member-side observers')
rng = random.Random(32)
eps = test([y])
D1 = test([num(0), num(1, y)])
D2 = test([num(0), num(1), num(2, y)])
Nterms = [num(0), num(1), num(2), V('n', 'N'), num(1, V('n', 'N')), num(2, V('n', 'N'))]
Tterms = [A, B, V('c', TWO), V('d', TWO)]


def rstar():
    st = []
    for _ in range(rng.randint(1, 3)):
        site = rng.choice(['l', 'q', 'q', 'q2', 'q2'])
        sg = -1 if site == 'l' else rng.choice([-1, +1])
        st.append((sg, site, rng.choice(Nterms) if site == 'l' else rng.choice(Tterms)))
    return st


sep = tested = passes = ovf = 0
ex = []
for _ in range(1500):
    O = [rstar() for _ in range(rng.randint(1, 3))]
    r = [verdict(O, T, TY, VB=8) for T in (eps, D1, D2)]
    if 'untyped' in r:
        continue
    tested += 1
    if 'overflow' in r:
        ovf += 1
        continue
    if 'pass' in r:
        passes += 1
    if len({rr == 'pass' for rr in r}) > 1:
        sep += 1
        if len(ex) < 5:
            ex.append((vif.show(O[0][0][2]) if O[0] else '', O, r))
print('   %d typed observers, %d pass at least one, %d separating, %d with an overflow (skipped)' % (
    tested, passes, sep, ovf))
for e in ex:
    print('   SEPARATION', e)
bad += sep

print('(f) Lemma C at L\': [-l(v), -q(a)] against the empty test: %s, against eps: %s' % (
    verdict([[(-1, 'l', v), (-1, 'q', A)]], [], TY), verdict([[(-1, 'l', v), (-1, 'q', A)]], eps, TY)))
print('total mismatches %d; elapsed %.0f s' % (bad, time.time() - T0))
